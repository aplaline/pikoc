/* The event loop's system interface (spec §10.1): a monotonic clock and waiting for events.
 * The loop itself (timers, microtasks, promises) is pikoc code in the core library; it calls
 * `pikoc_loop_wait` when nothing is ready. Each thread waits on its own kqueue / epoll instance /
 * I/O completion port (Windows); other threads wake it through that. */
#define _POSIX_C_SOURCE 200809L
#include "pikoc_rt.h"

#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#if defined(__APPLE__)
#include <sys/event.h>
#include <unistd.h>
#elif defined(__linux__)
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <unistd.h>
#elif defined(_WIN32)
#include <windows.h>
#endif

int64_t pikoc_clock_ms(void) {
#if defined(_WIN32)
    return (int64_t)GetTickCount64();
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
#endif
}

#if defined(__APPLE__) || defined(__linux__) || defined(_WIN32)
/* What else this thread has to release when it ends (the I/O queue, once there is one: naming
 * its function here would link all of the I/O into every program). */
static _Thread_local void (*at_thread_end)(void);

void pikoc_loop_at_thread_end(void (*f)(void)) { at_thread_end = f; }
#else
void pikoc_loop_at_thread_end(void (*f)(void)) { (void)f; }
#endif

#if defined(__APPLE__) || defined(__linux__)
/* Per thread: the poller its event loop waits on, and how other threads wake it. Whoever may
 * wake it (its parent, its workers, its I/O jobs) holds a reference, so that its descriptors
 * aren't closed, and their numbers used for something else, before the last of them is done. */
typedef struct {
    _Atomic int refs;
    int poller;
#if defined(__linux__)
    int efd;
#endif
} Waker;
static _Thread_local Waker *waker;

static Waker *get_waker(void) {
    if (!waker) {
        waker = calloc(1, sizeof *waker);
        if (!waker) abort();
        waker->refs = 1;
#if defined(__APPLE__)
        waker->poller = kqueue();
        struct kevent ev;
        EV_SET(&ev, 1, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
        if (waker->poller < 0 || kevent(waker->poller, &ev, 1, NULL, 0, NULL) < 0) {
            fflush(stdout);
            perror("fatal: event loop");
            abort();
        }
#else
        waker->poller = epoll_create1(0);
        waker->efd = eventfd(0, EFD_NONBLOCK);
        struct epoll_event ev = {.events = EPOLLIN, .data.fd = waker->efd};
        if (waker->poller < 0 || waker->efd < 0 ||
            epoll_ctl(waker->poller, EPOLL_CTL_ADD, waker->efd, &ev) < 0) {
            fflush(stdout);
            perror("fatal: event loop");
            abort();
        }
#endif
    }
    return waker;
}

static int get_poller(void) { return get_waker()->poller; }

void *pikoc_loop_waker(void) { return get_waker(); }

void *pikoc_loop_waker_retain(void *w) {
    if (w) atomic_fetch_add(&((Waker *)w)->refs, 1);
    return w;
}

void pikoc_loop_waker_release(void *w) {
    Waker *k = w;
    if (!k || atomic_fetch_sub(&k->refs, 1) != 1) return;
    close(k->poller);
#if defined(__linux__)
    close(k->efd);
#endif
    free(k);
}

/* The thread ends: its own reference goes. */
void pikoc_loop_thread_end(void) {
    if (at_thread_end) at_thread_end();
    at_thread_end = NULL;
    Waker *k = waker;
    waker = NULL;
    pikoc_loop_waker_release(k);
}

/* Wakes the thread whose loop waits on `w` (from any thread). */
void pikoc_loop_wake(void *w) {
    Waker *k = w;
    if (!k) return;
#if defined(__APPLE__)
    struct kevent ev;
    EV_SET(&ev, 1, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
    (void)kevent(k->poller, &ev, 1, NULL, 0, NULL);
#else
    uint64_t one = 1;
    (void)!write(k->efd, &one, sizeof one);
#endif
}
#elif defined(_WIN32)
/* Per thread: an I/O completion port; waking posts a completion packet to it. (Counted as the
 * other systems' wakers.) */
typedef struct {
    _Atomic int refs;
    HANDLE port;
} Waker;
static _Thread_local Waker *waker;

static Waker *get_waker(void) {
    if (!waker) {
        waker = calloc(1, sizeof *waker);
        if (!waker) abort();
        waker->refs = 1;
        waker->port = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, 1);
        if (!waker->port) {
            fflush(stdout);
            fprintf(stderr, "fatal: event loop: CreateIoCompletionPort failed (%lu)\n",
                    (unsigned long)GetLastError());
            abort();
        }
    }
    return waker;
}

void *pikoc_loop_waker(void) { return get_waker(); }

void *pikoc_loop_waker_retain(void *w) {
    if (w) atomic_fetch_add(&((Waker *)w)->refs, 1);
    return w;
}

void pikoc_loop_waker_release(void *w) {
    Waker *k = w;
    if (!k || atomic_fetch_sub(&k->refs, 1) != 1) return;
    CloseHandle(k->port);
    free(k);
}

void pikoc_loop_thread_end(void) {
    if (at_thread_end) at_thread_end();
    at_thread_end = NULL;
    Waker *k = waker;
    waker = NULL;
    pikoc_loop_waker_release(k);
}

void pikoc_loop_wake(void *w) {
    if (w) (void)PostQueuedCompletionStatus(((Waker *)w)->port, 0, 0, NULL);
}
#else
void *pikoc_loop_waker(void) { return NULL; }
void pikoc_loop_wake(void *w) { (void)w; }
void *pikoc_loop_waker_retain(void *w) { return w; }
void pikoc_loop_waker_release(void *w) { (void)w; }
void pikoc_loop_thread_end(void) {}
#endif

/* `ms` < 0: until woken. */
#if defined(__wasi__)
void pikoc_wasi_poll(int64_t ms); /* pikoc_io.c: waits for sockets too */
#endif

void pikoc_loop_wait(int64_t ms) {
#if defined(__wasi__)
    pikoc_wasi_poll(ms);
    return;
#endif
    if (ms == 0) return;
    /* (The system refuses a wait it finds too long, which would spin; the loop waits again.) */
    if (ms > 1000000000) ms = 1000000000;
#if defined(__APPLE__)
    struct kevent ev;
    struct timespec timeout = {(time_t)(ms / 1000), (long)(ms % 1000) * 1000000};
    (void)kevent(get_poller(), NULL, 0, &ev, 1, ms < 0 ? NULL : &timeout);
#elif defined(__linux__)
    struct epoll_event ev;
    if (epoll_wait(get_poller(), &ev, 1, ms < 0 ? -1 : ms > 0x7fffffff ? 0x7fffffff : (int)ms) > 0) {
        uint64_t n;
        (void)!read(get_waker()->efd, &n, sizeof n);
    }
#elif defined(_WIN32)
    DWORD n;
    ULONG_PTR key;
    OVERLAPPED *ov;
    DWORD timeout = ms < 0 ? INFINITE : ms >= INFINITE ? INFINITE - 1 : (DWORD)ms;
    (void)GetQueuedCompletionStatus(get_waker()->port, &n, &key, &ov, timeout);
#else
    struct timespec t = {(time_t)(ms / 1000), (long)(ms % 1000) * 1000000};
    if (ms > 0) nanosleep(&t, NULL);
#endif
    pikoc_worker_check();
}
