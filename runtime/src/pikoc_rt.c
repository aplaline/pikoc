/* The pikoc runtime, v0: printing, number formatting, panics and `main`. */
#define _GNU_SOURCE
#include "pikoc_rt.h"

#include <inttypes.h>
#include <setjmp.h>
/* Panic traces need `backtrace` (glibc, macOS; musl has none). `__GLIBC__` comes with
 * pikoc_rt.h's <stdint.h>. */
#if defined(__APPLE__) || defined(__GLIBC__)
#define PIKOC_BACKTRACE 1
#include <dlfcn.h>
#include <execinfo.h>
#if !defined(__APPLE__)
#include <link.h>
#endif
#endif
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(_WIN32)
#include <fcntl.h>
#include <io.h>
#include <process.h>
#elif !defined(__wasi__)
#include <unistd.h>
#endif

/* ---------------------------------------------------------------- memory: see pikoc_gc.c */

int32_t pikoc_instance_of(const void *obj, const void *info) {
    if (!obj) return 0;
    const void *c = *(const void *const *)obj;
    while (c) {
        if (c == info) return 1;
        c = *(const void *const *)c;
    }
    return 0;
}

/* `c³ - x`, exact enough to tell which of neighbouring `c`s is nearest the cube root. */
static double cube_residual(double c, double x) {
    double c2 = c * c;
    return fma(c2, c, -x) + fma(c, c, -c2) * c;
}

/* glibc's `cbrt` can be ulps off (`cbrt(27)` is 3.0000000000000004); Rust's, which the
 * interpreter uses, and JavaScript's are correctly rounded. `c³ - x` grows with `c`, so step
 * towards the root while the residual shrinks. */
static double cbrt_rounded(double x) {
    double y = cbrt(x);
    if (!(fabs(x) > 0x1p-900 && fabs(x) < 0x1p900)) return y; /* 0, NaN, ∞, extremes */
    double err = cube_residual(y, x);
    double dir = err > 0 ? -INFINITY : INFINITY;
    for (int i = 0; i < 8; i++) {
        double c = nextafter(y, dir), e = cube_residual(c, x);
        if (!(fabs(e) < fabs(err))) break;
        y = c, err = e;
    }
    return y;
}

/* `Math`'s floating-point functions by number (the interpreter's `math_op` has the same
 * table). */
double pikoc_math(int64_t op, double x, double y) {
    switch (op) {
    case 0: return sqrt(x);
    case 1: return sin(x);
    case 2: return cos(x);
    case 3: return tan(x);
    case 4: return asin(x);
    case 5: return acos(x);
    case 6: return atan(x);
    case 7: return atan2(x, y);
    case 8: return exp(x);
    case 9: return log(x);
    case 10: return log2(x);
    case 11: return log10(x);
    case 12: return pow(x, y);
    case 13: return floor(x);
    case 14: return ceil(x);
    case 15: return trunc(x);
    case 16: return cbrt_rounded(x);
    case 17: return hypot(x, y);
    case 18: return sinh(x);
    case 19: return cosh(x);
    case 20: return tanh(x);
    case 21: return asinh(x);
    case 22: return acosh(x);
    case 23: return atanh(x);
    case 24: return expm1(x);
    case 25: return log1p(x);
    case 26: return fmod(x, y);
    case 27: return (double)(float)x;
    /* The bits of a double, in two 32-bit halves held exactly as doubles (std/js, P8.8):
     * 28 the double with high half x and low half y, 29 x's high half, 30 x's low half. */
    case 28: {
        uint64_t bits = ((uint64_t)(uint32_t)x << 32) | (uint64_t)(uint32_t)y;
        double d;
        memcpy(&d, &bits, sizeof d);
        return d;
    }
    case 29:
    case 30: {
        uint64_t bits;
        memcpy(&bits, &x, sizeof bits);
        return (double)(uint32_t)(op == 29 ? bits >> 32 : bits);
    }
    default: return NAN;
    }
}

double pikoc_parse_f64(const PikocStr *s) {
    char small[128];
    int64_t n = s->byte_len;
    if (n <= 0) return NAN;
    /* (Any length is a number: 400 digits, or that many after the point.) */
    char *buf = n < (int64_t)sizeof small ? small : malloc((size_t)n + 1);
    if (!buf) abort();
    memcpy(buf, s->data, (size_t)n);
    buf[n] = 0;
    char *end;
    double v = strtod(buf, &end);
    bool whole = end == buf + n;
    if (buf != small) free(buf);
    return whole ? v : NAN;
}

/* Where the program's code last called into library code (decision 322): library code's panics
 * report it (generated code stores it before such calls). */
_Thread_local const char *pikoc_site_file;
_Thread_local int64_t pikoc_site_file_len;
_Thread_local int32_t pikoc_site_line, pikoc_site_col;

static _Thread_local const void **showing;
static _Thread_local int64_t showing_len, showing_cap;

int32_t pikoc_show_enter(const void *obj) {
    for (int64_t i = 0; i < showing_len; i++)
        if (showing[i] == obj) return 0;
    if (showing_len == showing_cap) {
        showing_cap = showing_cap ? showing_cap * 2 : 16;
        showing = realloc(showing, (size_t)showing_cap * sizeof *showing);
        if (!showing) abort();
    }
    showing[showing_len++] = obj;
    return 1;
}

void pikoc_show_leave(const void *obj) {
    for (int64_t i = showing_len - 1; i >= 0; i--) {
        if (showing[i] == obj) {
            memmove(&showing[i], &showing[i + 1], (size_t)(showing_len - i - 1) * sizeof *showing);
            showing_len--;
            return;
        }
    }
}

uint64_t pikoc_hash_u64(uint64_t x) {
    uint64_t z = x + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

uint64_t pikoc_hash_str(const PikocStr *s) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int64_t i = 0; i < s->byte_len; i++) {
        h ^= (uint8_t)s->data[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

uint64_t pikoc_hash_combine(uint64_t a, uint64_t b) {
    return a ^ (b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2));
}

/* ---------------------------------------------------------------- arrays */

static const struct {
    int64_t size;
    int32_t nrefs, reserved;
    uint32_t refs[1];
} array_header_layout = {sizeof(PikocArray), 1, 0, {offsetof(PikocArray, data)}};

static const struct {
    int64_t size;
    int32_t nrefs, reserved;
    uint32_t refs[1];
} pointer_layout = {sizeof(void *), 1, 0, {0}};

static char *array_storage(const PikocArray *a, int64_t cap, int64_t elem_size,
                           const PikocLayout *elem) {
    return pikoc_gc_alloc_near(a, cap * elem_size, elem);
}

PikocArray *pikoc_array_new(int64_t elem_size, int64_t len, const PikocLayout *elem) {
    PikocArray *a = pikoc_gc_alloc((int64_t)sizeof(PikocArray), (const PikocLayout *)&array_header_layout);
    int64_t cap = len < 4 ? 4 : len;
    a->len = len;
    a->cap = cap;
    a->elem = elem;
    a->data = array_storage(a, cap, elem_size, elem);
    return a;
}

void *pikoc_array_push(PikocArray *a, int64_t elem_size) {
    if (a->len == a->cap) {
        int64_t cap = a->cap * 2;
        char *data = array_storage(a, cap, elem_size, a->elem);
        memcpy(data, a->data, (size_t)(a->len * elem_size));
        a->data = data;
        a->cap = cap;
        pikoc_gc_write(&a->data, (const PikocLayout *)&pointer_layout);
    }
    return a->data + (a->len++) * elem_size;
}

PikocArray *pikoc_array_slice(const PikocArray *a, int64_t elem_size, int64_t start, int64_t end) {
    PikocArray *r = pikoc_array_new(elem_size, end - start, a->elem);
    memcpy(r->data, a->data + start * elem_size, (size_t)((end - start) * elem_size));
    return r;
}

int32_t pikoc_array_pop(PikocArray *a) {
    if (a->len == 0) return 0;
    a->len--;
    return 1;
}

/* ---------------------------------------------------------------- strings */

static int64_t count_chars(const char *bytes, int64_t len) {
    int64_t n = 0;
    for (int64_t i = 0; i < len; i++) {
        /* Count every byte that isn't a continuation byte (10xxxxxx). */
        if (((unsigned char)bytes[i] & 0xC0) != 0x80) n++;
    }
    return n;
}

static PikocStr *str_alloc(int64_t byte_len) {
    PikocStr *s = pikoc_alloc((int64_t)sizeof(PikocStr) + byte_len);
    s->byte_len = byte_len;
    s->cache_char = 0;
    s->cache_byte = 0;
    return s;
}

PikocStr *pikoc_str_new(const char *bytes, int64_t byte_len) {
    PikocStr *s = str_alloc(byte_len);
    memcpy(s->data, bytes, (size_t)byte_len);
    s->char_len = count_chars(bytes, byte_len);
    return s;
}

/* `extern "C"` calls (spec §12.1): a string argument as a temporary NUL-terminated copy,
 * freed after the call; and `string.fromC(p)`. */
char *pikoc_cstr_new(const PikocStr *s) {
    size_t n = s ? (size_t)s->byte_len : 0;
    char *c = malloc(n + 1);
    if (!c) abort();
    if (n) memcpy(c, s->data, n);
    c[n] = 0;
    return c;
}

void pikoc_cstr_free(char *c) { free(c); }

PikocStr *pikoc_str_from_c(const char *p) { return pikoc_str_new(p ? p : "", p ? (int64_t)strlen(p) : 0); }
/* A string an exported function returns to C (#76): a `malloc`ed copy the caller frees. */
char *pikoc_str_dup(const char *s) {
    size_t n = strlen(s ? s : "");
    char *out = malloc(n + 1);
    if (!out) abort();
    memcpy(out, s ? s : "", n + 1);
    return out;
}

PikocStr *pikoc_str_concat(const PikocStr *a, const PikocStr *b) {
    PikocStr *s = str_alloc(a->byte_len + b->byte_len);
    memcpy(s->data, a->data, (size_t)a->byte_len);
    memcpy(s->data + a->byte_len, b->data, (size_t)b->byte_len);
    s->char_len = a->char_len + b->char_len;
    return s;
}

int32_t pikoc_str_eq(const PikocStr *a, const PikocStr *b) {
    if (a == b) return 1;
    if (!a || !b) return 0; /* `string?` equality: null equals only null */
    return a->byte_len == b->byte_len && memcmp(a->data, b->data, (size_t)a->byte_len) == 0;
}

int32_t pikoc_str_cmp(const PikocStr *a, const PikocStr *b) {
    int64_t n = a->byte_len < b->byte_len ? a->byte_len : b->byte_len;
    int c = memcmp(a->data, b->data, (size_t)n);
    if (c != 0) return c < 0 ? -1 : 1;
    return a->byte_len < b->byte_len ? -1 : a->byte_len > b->byte_len;
}

static int utf8_encode(uint32_t c, char *out);
int pikoc_format_f64(double v, char *buf);
int pikoc_format_f32(float v, char *buf);

PikocStr *pikoc_str_from_i64(int64_t v) {
    char buf[24];
    int n = snprintf(buf, sizeof buf, "%" PRId64, v);
    return pikoc_str_new(buf, n);
}

PikocStr *pikoc_str_from_u64(uint64_t v) {
    char buf[24];
    int n = snprintf(buf, sizeof buf, "%" PRIu64, v);
    return pikoc_str_new(buf, n);
}

PikocStr *pikoc_str_from_f64(double v) {
    char buf[40];
    return pikoc_str_new(buf, pikoc_format_f64(v, buf));
}

PikocStr *pikoc_str_from_f32(float v) {
    char buf[40];
    return pikoc_str_new(buf, pikoc_format_f32(v, buf));
}

PikocStr *pikoc_str_from_bool(int32_t v) { return v ? pikoc_str_new("true", 4) : pikoc_str_new("false", 5); }

PikocStr *pikoc_str_from_char(uint32_t c) {
    char buf[4];
    return pikoc_str_new(buf, utf8_encode(c, buf));
}

/* Length in bytes of the UTF-8 sequence starting with `lead`. */
static int utf8_len(unsigned char lead) {
    if (lead < 0x80) return 1;
    if (lead < 0xE0) return 2;
    if (lead < 0xF0) return 3;
    return 4;
}

static uint32_t utf8_decode(const unsigned char *p) {
    switch (utf8_len(p[0])) {
    case 1: return p[0];
    case 2: return ((uint32_t)(p[0] & 0x1F) << 6) | (p[1] & 0x3F);
    case 3: return ((uint32_t)(p[0] & 0x0F) << 12) | ((uint32_t)(p[1] & 0x3F) << 6) | (p[2] & 0x3F);
    default:
        return ((uint32_t)(p[0] & 0x07) << 18) | ((uint32_t)(p[1] & 0x3F) << 12) |
               ((uint32_t)(p[2] & 0x3F) << 6) | (p[3] & 0x3F);
    }
}

/* The byte offset of character `i` (0 <= i <= char_len) of a string that isn't ASCII: walked
 * from the nearest of its start, its end and the last character looked up in it, forwards or
 * back, so stepping through it (`s[i]`, `slice`, also backwards and back and forth, as
 * `indexOf` does) costs the distance moved, not `i` (#73). The last position is kept in the
 * string, except in literals (`cache_char` -1): constants shared by every thread. */
static int64_t str_byte_of(PikocStr *s, int64_t i) {
    int64_t c = 0, b = 0, d = i;
    if (s->char_len - i < d) {
        c = s->char_len;
        b = s->byte_len;
        d = s->char_len - i;
    }
    if (s->cache_char >= 0 && (s->cache_char > i ? s->cache_char - i : i - s->cache_char) < d) {
        c = s->cache_char;
        b = s->cache_byte;
    }
    while (c < i) {
        b += utf8_len((unsigned char)s->data[b]);
        c++;
    }
    while (c > i) {
        do b--;
        while (((unsigned char)s->data[b] & 0xC0) == 0x80);
        c--;
    }
    if (s->cache_char >= 0) {
        s->cache_char = c;
        s->cache_byte = b;
    }
    return b;
}

uint32_t pikoc_str_char_at(PikocStr *s, int64_t i, const char *file, int64_t file_len, int32_t line,
                         int32_t col) {
    if (i < 0 || i >= s->char_len) {
        pikoc_panic("index out of bounds", 19, file, file_len, line, col);
    }
    if (s->byte_len == s->char_len) return (unsigned char)s->data[i]; /* ASCII */
    return utf8_decode((const unsigned char *)s->data + str_byte_of(s, i));
}

PikocStr *pikoc_str_slice(const PikocStr *s, int64_t a, int64_t b) {
    int64_t n = s->char_len;
    a = a < 0 ? (n + a < 0 ? 0 : n + a) : (a > n ? n : a);
    b = b < 0 ? (n + b < 0 ? 0 : n + b) : (b > n ? n : b);
    if (b <= a) {
        PikocStr *e = str_alloc(0);
        e->char_len = 0;
        return e;
    }
    int64_t from, to;
    if (s->byte_len == n) {
        from = a;
        to = b;
    } else {
        /* (The cache is a lookup aid, not the string's value: writing it is fine.) */
        from = str_byte_of((PikocStr *)s, a);
        to = str_byte_of((PikocStr *)s, b);
    }
    PikocStr *r = str_alloc(to - from);
    memcpy(r->data, s->data + from, (size_t)(to - from));
    r->char_len = b - a;
    return r;
}

/* ---------------------------------------------------------------- printing */

void pikoc_print_i64(int64_t v) { printf("%" PRId64, v); }

void pikoc_print_u64(uint64_t v) { printf("%" PRIu64, v); }

void pikoc_print_bool(int32_t v) { fputs(v ? "true" : "false", stdout); }

void pikoc_print_str(const char *ptr, int64_t len) {
    if (len > 0) fwrite(ptr, 1, (size_t)len, stdout);
}

void pikoc_print_newline(void) { putchar('\n'); }

void pikoc_print_string(const PikocStr *s) { pikoc_print_str(s->data, s->byte_len); }

/* Encodes a Unicode scalar value as UTF-8; returns the byte count. */
static int utf8_encode(uint32_t c, char *out) {
    if (c < 0x80) {
        out[0] = (char)c;
        return 1;
    } else if (c < 0x800) {
        out[0] = (char)(0xC0 | (c >> 6));
        out[1] = (char)(0x80 | (c & 0x3F));
        return 2;
    } else if (c < 0x10000) {
        out[0] = (char)(0xE0 | (c >> 12));
        out[1] = (char)(0x80 | ((c >> 6) & 0x3F));
        out[2] = (char)(0x80 | (c & 0x3F));
        return 3;
    }
    out[0] = (char)(0xF0 | (c >> 18));
    out[1] = (char)(0x80 | ((c >> 12) & 0x3F));
    out[2] = (char)(0x80 | ((c >> 6) & 0x3F));
    out[3] = (char)(0x80 | (c & 0x3F));
    return 4;
}

void pikoc_print_char(uint32_t c) {
    char buf[4];
    fwrite(buf, 1, (size_t)utf8_encode(c, buf), stdout);
}

/* ---------------------------------------------------------------- number formatting
 *
 * Must produce exactly what `pikoc_interp::format_float` produces: the shortest digits that
 * round-trip, laid out like ECMAScript's Number::toString. */

/* Lays out 0.d1d2…dk × 10^n (digits has k chars). */
static int js_layout(bool neg, const char *digits, int k, int n, char *out) {
    int len = 0;
    if (neg) out[len++] = '-';
    if (k <= n && n <= 21) {
        memcpy(out + len, digits, (size_t)k);
        len += k;
        for (int i = 0; i < n - k; i++) out[len++] = '0';
    } else if (0 < n && n <= 21) {
        memcpy(out + len, digits, (size_t)n);
        len += n;
        out[len++] = '.';
        memcpy(out + len, digits + n, (size_t)(k - n));
        len += k - n;
    } else if (-6 < n && n <= 0) {
        out[len++] = '0';
        out[len++] = '.';
        for (int i = 0; i < -n; i++) out[len++] = '0';
        memcpy(out + len, digits, (size_t)k);
        len += k;
    } else {
        out[len++] = digits[0];
        if (k > 1) {
            out[len++] = '.';
            memcpy(out + len, digits + 1, (size_t)(k - 1));
            len += k - 1;
        }
        int e = n - 1;
        len += sprintf(out + len, "e%c%d", e < 0 ? '-' : '+', e < 0 ? -e : e);
    }
    out[len] = '\0';
    return len;
}

static int special(double v, char *out) {
    if (isnan(v)) return sprintf(out, "NaN");
    if (isinf(v)) return sprintf(out, v > 0 ? "Infinity" : "-Infinity");
    /* Zero by its bits: where subnormals are flushed to zero, a subnormal compares equal to 0.0 (#189). */
    uint64_t raw;
    memcpy(&raw, &v, sizeof raw);
    if ((raw & 0x7FFFFFFFFFFFFFFFull) == 0) return sprintf(out, "0");
    return -1;
}


/* --- The shortest digits of a subnormal double, by exact integer arithmetic (#189) ---
 * Some C libraries flush subnormals to zero in printf and strtod (Windows on arm64 printed
 * 5e-324 as 0.0), so a subnormal is not given to them: v = f * 2^-1074 exactly, and the
 * shortest digits that read back as v are found within half a unit of it (steps of 2^-1075),
 * rounding half to even at the edges, as strtod does. Plain big integers: 2^1075 has 1076 bits,
 * 2f * 10^324 about 1130, and at most 17 digits are made, so 48 limbs of 32 bits are enough. */
#define SUB_LIMBS 48
typedef struct { uint32_t w[SUB_LIMBS]; } sub_big;

static void sub_small(sub_big *b, uint64_t v) {
    memset(b, 0, sizeof *b);
    b->w[0] = (uint32_t)v;
    b->w[1] = (uint32_t)(v >> 32);
}
static void sub_mul(sub_big *b, uint32_t m) {
    uint64_t carry = 0;
    for (int i = 0; i < SUB_LIMBS; i++) {
        uint64_t x = (uint64_t)b->w[i] * m + carry;
        b->w[i] = (uint32_t)x;
        carry = x >> 32;
    }
}
static int sub_cmp(const sub_big *a, const sub_big *b) {
    for (int i = SUB_LIMBS - 1; i >= 0; i--)
        if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}
static void sub_sub(sub_big *a, const sub_big *b) { /* a -= b, a >= b */
    int64_t borrow = 0;
    for (int i = 0; i < SUB_LIMBS; i++) {
        int64_t x = (int64_t)a->w[i] - b->w[i] - borrow;
        borrow = x < 0;
        a->w[i] = (uint32_t)(x + (borrow ? (int64_t)1 << 32 : 0));
    }
}
static void sub_add(sub_big *out, const sub_big *a, const sub_big *b) {
    uint64_t carry = 0;
    for (int i = 0; i < SUB_LIMBS; i++) {
        uint64_t x = (uint64_t)a->w[i] + b->w[i] + carry;
        out->w[i] = (uint32_t)x;
        carry = x >> 32;
    }
}

/* The digits (no trailing zeros) of the subnormal with mantissa bits f (1 .. 2^52 - 1), and in
 * *n where the decimal point goes (value = 0.d1d2... * 10^n), as shortest_digits gives them. */
static int shortest_subnormal(uint64_t f, char *digits, int *n) {
    sub_big S, R, M, t;
    sub_small(&S, 1);
    for (int i = 0; i < 1075; i++) sub_mul(&S, 2); /* S = 2^1075: one half-step is 1/S */
    /* The decimal exponent k of the first digit: v * 10^-k in [1, 10). v < 2.3e-308, so -k is
     * at least 308; start from an estimate and correct it. */
    int bits = 0;
    for (uint64_t x = f; x; x >>= 1) bits++;
    int k = (int)((bits - 1 - 1074) * 0.30102999566398) - 1;
    for (;;) {
        sub_small(&R, 2 * f);
        for (int i = 0; i < -k; i++) sub_mul(&R, 10); /* R / S = v * 10^-k */
        t = S;
        sub_mul(&t, 10);
        if (sub_cmp(&R, &t) >= 0) { k++; continue; }
        if (sub_cmp(&R, &S) < 0) { k--; continue; }
        break;
    }
    sub_small(&M, 1);
    for (int i = 0; i < -k; i++) sub_mul(&M, 10); /* M / S = half a step * 10^-k */
    bool even = (f & 1) == 0; /* an even mantissa: the edges round to it (half to even) */
    int len = 0;
    for (;;) {
        int d = 0;
        while (sub_cmp(&R, &S) >= 0) { sub_sub(&R, &S); d++; }
        sub_add(&t, &R, &M);
        int lo = sub_cmp(&R, &M), hi = sub_cmp(&t, &S);
        bool low = even ? lo <= 0 : lo < 0;   /* the digits so far are within the interval */
        bool high = even ? hi >= 0 : hi > 0;  /* one more than d is */
        if (low || high || len == 16) {
            bool up = high && !low;
            if (high && low) { /* both: the nearer one, half to an even digit */
                sub_big r2 = R;
                sub_mul(&r2, 2);
                int c = sub_cmp(&r2, &S);
                up = c > 0 || (c == 0 && (d & 1));
            }
            if (!high && !low) { /* the 17th digit: rounded to nearest */
                sub_big r2 = R;
                sub_mul(&r2, 2);
                up = sub_cmp(&r2, &S) >= 0;
            }
            if (up) d++;
            digits[len++] = (char)('0' + d);
            break;
        }
        digits[len++] = (char)('0' + d);
        sub_mul(&R, 10);
        sub_mul(&M, 10);
    }
    /* A rounding up that carried (…9 → …10). */
    for (int i = len - 1; i > 0 && digits[i] > '9'; i--) {
        digits[i] = '0';
        digits[i - 1]++;
    }
    if (digits[0] > '9') {
        digits[0] = '1';
        for (int i = 1; i < len; i++) digits[i] = '0';
        k++;
    }
    while (len > 1 && digits[len - 1] == '0') len--;
    digits[len] = 0;
    *n = k + 1;
    return len;
}

/* Whether the p-digit integer m times 10^(e - p + 1) reads back as v. */
static bool round_trips(unsigned long long m, int p, int e, double v, bool is_f32) {
    char s[48];
    snprintf(s, sizeof s, "%llue%d", m, e - (p - 1));
    return is_f32 ? (strtof(s, NULL) == (float)v) : (strtod(s, NULL) == v);
}

/* The shortest digits d1…dk (into `digits`, returns k) and exponent *n with
 * |v| = 0.d1…dk × 10^n that round-trip. Tries the shortest "%.*e" (half-to-even), and at each
 * precision the next decimal up and down when it doesn't round-trip: below a power of two the
 * floats are twice as dense, so the other neighbour may (2^-24, #184). v finite, > 0. Must match
 * `pikoc_interp::shortest_digits`. */
static int shortest_digits(double v, bool is_f32, char *digits, int *n) {
    char sci[40];
    if (!is_f32) {
        uint64_t raw;
        memcpy(&raw, &v, sizeof raw);
        uint64_t mant = raw & 0x000FFFFFFFFFFFFFull;
        if ((raw & 0x7FF0000000000000ull) == 0 && mant != 0) return shortest_subnormal(mant, digits, n);
    }
    int max = is_f32 ? 9 : 17;
    for (int p = 1; p <= max; p++) {
        snprintf(sci, sizeof sci, "%.*e", p - 1, is_f32 ? (double)(float)v : v);
        unsigned long long m = 0;
        const char *s = sci;
        while (*s && *s != 'e') {
            if (*s >= '0' && *s <= '9') m = m * 10 + (unsigned long long)(*s - '0');
            s++;
        }
        int e = atoi(s + 1);
        unsigned long long low = 1;
        for (int i = 1; i < p; i++) low *= 10;
        unsigned long long cm[3] = {m, m + 1 == low * 10 ? low : m + 1, m == low ? low * 10 - 1 : m - 1};
        int ce[3] = {e, m + 1 == low * 10 ? e + 1 : e, m == low ? e - 1 : e};
        for (int c = 0; c < 3; c++) {
            if (!round_trips(cm[c], p, ce[c], v, is_f32)) continue;
            int k = snprintf(digits, 24, "%llu", cm[c]);
            while (k > 1 && digits[k - 1] == '0') k--;
            *n = ce[c] + 1;
            return k;
        }
    }
    /* Where the C library's strtod can't give v back (a subnormal on Windows arm64): the 17
     * significant digits, as before #184. */
    snprintf(sci, sizeof sci, "%.16e", is_f32 ? (double)(float)v : v);
    const char *s = sci;
    int k = 0;
    while (*s && *s != 'e') {
        if (*s != '.') digits[k++] = *s;
        s++;
    }
    while (k > 1 && digits[k - 1] == '0') k--;
    *n = atoi(s + 1) + 1;
    return k;
}

static int format_shortest(double v, bool is_f32, char *out) {
    int n = special(v, out);
    if (n >= 0) return n;
    char digits[24];
    int k = shortest_digits(fabs(v), is_f32, digits, &n);
    return js_layout(v < 0, digits, k, n, out);
}

int pikoc_format_f64(double v, char *buf) { return format_shortest(v, false, buf); }

int pikoc_format_f32(float v, char *buf) { return format_shortest((double)v, true, buf); }

void pikoc_print_f64(double v) {
    char buf[40];
    fwrite(buf, 1, (size_t)pikoc_format_f64(v, buf), stdout);
}

void pikoc_print_f32(float v) {
    char buf[40];
    fwrite(buf, 1, (size_t)pikoc_format_f32(v, buf), stdout);
}

/* ---------------------------------------------------------------- format specs
 *
 * Must match `pikoc_interp::format_spec`. */

typedef struct Buf {
    char *p;
    int64_t len, cap;
} Buf;

static void buf_put(Buf *b, const char *s, int64_t n) {
    if (b->len + n > b->cap) {
        int64_t cap = b->cap ? b->cap * 2 : 64;
        while (cap < b->len + n) cap *= 2;
        char *p = pikoc_alloc(cap);
        if (b->len) memcpy(p, b->p, (size_t)b->len);
        b->p = p;
        b->cap = cap;
    }
    if (n) memcpy(b->p + b->len, s, (size_t)n);
    b->len += n;
}

static void buf_puts(Buf *b, const char *s) { buf_put(b, s, (int64_t)strlen(s)); }

static void buf_char(Buf *b, uint32_t c) {
    char tmp[4];
    buf_put(b, tmp, utf8_encode(c, tmp));
}

/* Shortest digits in fixed notation (never an exponent). */
static void put_shortest_fixed(Buf *b, double a, bool is_f32) {
    if (a == 0.0) {
        buf_puts(b, "0");
        return;
    }
    char digits[24];
    int n;
    int k = shortest_digits(a, is_f32, digits, &n);
    if (n <= 0) {
        buf_puts(b, "0.");
        for (int i = 0; i < -n; i++) buf_puts(b, "0");
        buf_put(b, digits, k);
    } else if (n >= k) {
        buf_put(b, digits, k);
        for (int i = 0; i < n - k; i++) buf_puts(b, "0");
    } else {
        buf_put(b, digits, n);
        buf_puts(b, ".");
        buf_put(b, digits + n, k - n);
    }
}

/* Rust-style exponent: "1.5e3", "1e-7" (no '+', no zero padding). */
static void put_exp(Buf *b, const char *mant, int mlen, int e, bool upper) {
    char tmp[16];
    buf_put(b, mant, mlen);
    snprintf(tmp, sizeof tmp, "%c%d", upper ? 'E' : 'e', e);
    buf_puts(b, tmp);
}

static void put_float_body(Buf *b, double a, bool is_f32, const PikocFmt *f) {
    char tmp[512];
    int p = f->precision;
    switch (f->kind) {
    case 8: /* f */
        if (p >= 0) {
            snprintf(tmp, sizeof tmp, "%.*f", p, a);
            buf_puts(b, tmp);
        } else {
            put_shortest_fixed(b, a, is_f32);
        }
        break;
    case 6: /* e */
    case 7: /* E */
        if (p >= 0) {
            snprintf(tmp, sizeof tmp, "%.*e", p, a);
            char *e = strchr(tmp, 'e');
            put_exp(b, tmp, (int)(e - tmp), atoi(e + 1), f->kind == 7);
        } else if (a == 0.0) {
            put_exp(b, "0", 1, 0, f->kind == 7);
        } else {
            char digits[24], mant[32];
            int n;
            int k = shortest_digits(a, is_f32, digits, &n);
            int m = 0;
            mant[m++] = digits[0];
            if (k > 1) {
                mant[m++] = '.';
                memcpy(mant + m, digits + 1, (size_t)(k - 1));
                m += k - 1;
            }
            put_exp(b, mant, m, n - 1, f->kind == 7);
        }
        break;
    case 9: { /* % */
        double y = a * 100.0;
        if (p >= 0) {
            snprintf(tmp, sizeof tmp, "%.*f", p, y);
            buf_puts(b, tmp);
        } else {
            put_shortest_fixed(b, y, false);
        }
        buf_puts(b, "%");
        break;
    }
    default:
        if (p >= 0) {
            snprintf(tmp, sizeof tmp, "%.*f", p, a);
            buf_puts(b, tmp);
        } else {
            int n = format_shortest(a, is_f32, tmp);
            buf_put(b, tmp, n);
        }
    }
}

/* Applies sign, prefix, width, fill and alignment around `body`. */
static PikocStr *pad(bool neg, const char *prefix, const Buf *body, bool numeric, const PikocFmt *f) {
    const char *sign = neg ? "-" : (numeric && f->sign == 1) ? "+" : (numeric && f->sign == 2) ? " " : "";
    int64_t len = (int64_t)strlen(sign) + (int64_t)strlen(prefix) + count_chars(body->p, body->len);
    int64_t width = f->width < 0 ? 0 : f->width;
    Buf out = {0};
    if (len >= width) {
        buf_puts(&out, sign);
        buf_puts(&out, prefix);
        buf_put(&out, body->p, body->len);
    } else if (f->zero && numeric) {
        buf_puts(&out, sign);
        buf_puts(&out, prefix);
        for (int64_t i = 0; i < width - len; i++) buf_puts(&out, "0");
        buf_put(&out, body->p, body->len);
    } else {
        int align = f->align ? f->align : (numeric ? 2 : 1);
        int64_t missing = width - len;
        int64_t left = align == 1 ? 0 : align == 2 ? missing : missing / 2;
        for (int64_t i = 0; i < left; i++) buf_char(&out, f->fill);
        buf_puts(&out, sign);
        buf_puts(&out, prefix);
        buf_put(&out, body->p, body->len);
        for (int64_t i = 0; i < missing - left; i++) buf_char(&out, f->fill);
    }
    return pikoc_str_new(out.p, out.len);
}

static PikocStr *fmt_int(bool neg, uint64_t mag, const PikocFmt *f, double as_float) {
    Buf body = {0};
    char tmp[80];
    if (f->kind >= 6 && f->kind <= 9) {
        put_float_body(&body, fabs(as_float), false, f);
        return pad(as_float < 0, "", &body, true, f);
    }
    const char *prefix = "";
    switch (f->kind) {
    case 2:
        snprintf(tmp, sizeof tmp, "%" PRIx64, mag);
        if (f->alternate) prefix = "0x";
        break;
    case 3:
        snprintf(tmp, sizeof tmp, "%" PRIX64, mag);
        if (f->alternate) prefix = "0x";
        break;
    case 4:
        snprintf(tmp, sizeof tmp, "%" PRIo64, mag);
        if (f->alternate) prefix = "0o";
        break;
    case 5: {
        int n = 0;
        do {
            tmp[n++] = (char)('0' + (mag & 1));
            mag >>= 1;
        } while (mag);
        for (int i = 0; i < n / 2; i++) {
            char c = tmp[i];
            tmp[i] = tmp[n - 1 - i];
            tmp[n - 1 - i] = c;
        }
        tmp[n] = '\0';
        if (f->alternate) prefix = "0b";
        break;
    }
    default:
        snprintf(tmp, sizeof tmp, "%" PRIu64, mag);
    }
    buf_puts(&body, tmp);
    return pad(neg, prefix, &body, true, f);
}

PikocStr *pikoc_fmt_i64(int64_t v, const PikocFmt *f) {
    uint64_t mag = v < 0 ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
    return fmt_int(v < 0, mag, f, (double)v);
}

PikocStr *pikoc_fmt_u64(uint64_t v, const PikocFmt *f) { return fmt_int(false, v, f, (double)v); }

PikocStr *pikoc_fmt_f64(double v, int32_t is_f32, const PikocFmt *f) {
    Buf body = {0};
    bool neg = false;
    if (isnan(v)) {
        buf_puts(&body, "NaN");
    } else {
        neg = v < 0;
        /* (9: a percentage, which can be infinite when the value isn't.) */
        if (isinf(v) || (f->kind == 9 && isinf(v * 100))) buf_puts(&body, "Infinity");
        else put_float_body(&body, fabs(v), is_f32 != 0, f);
    }
    return pad(neg, "", &body, true, f);
}

/* `"…"` / `'…'` with escapes (debug format). */
static void put_quoted(Buf *b, const char *s, int64_t len, char q) {
    char tmp[16];
    buf_put(b, &q, 1);
    for (int64_t i = 0; i < len;) {
        int n = utf8_len((unsigned char)s[i]);
        uint32_t cp = utf8_decode((const unsigned char *)s + i);
        if (cp == '\\') buf_puts(b, "\\\\");
        else if (cp == '\n') buf_puts(b, "\\n");
        else if (cp == '\r') buf_puts(b, "\\r");
        else if (cp == '\t') buf_puts(b, "\\t");
        else if (cp == 0) buf_puts(b, "\\0");
        else if (cp == (uint32_t)q) {
            buf_puts(b, "\\");
            buf_put(b, &q, 1);
        } else if (cp < 0x20 || cp == 0x7F) {
            snprintf(tmp, sizeof tmp, "\\u{%x}", cp);
            buf_puts(b, tmp);
        } else {
            buf_put(b, s + i, n);
        }
        i += n;
    }
    buf_put(b, &q, 1);
}

PikocStr *pikoc_fmt_str(const PikocStr *s, const PikocFmt *f) {
    Buf body = {0};
    if (f->kind == 10) {
        put_quoted(&body, s->data, s->byte_len, '"');
    } else if (f->precision >= 0 && f->precision < s->char_len) {
        int64_t b = 0;
        for (int32_t c = 0; c < f->precision; c++) b += utf8_len((unsigned char)s->data[b]);
        buf_put(&body, s->data, b);
    } else {
        buf_put(&body, s->data, s->byte_len);
    }
    return pad(false, "", &body, false, f);
}

PikocStr *pikoc_fmt_char(uint32_t c, const PikocFmt *f) {
    Buf body = {0};
    char tmp[4];
    int n = utf8_encode(c, tmp);
    if (f->kind == 10) put_quoted(&body, tmp, n, '\'');
    else buf_put(&body, tmp, n);
    return pad(false, "", &body, false, f);
}

PikocStr *pikoc_fmt_bool(int32_t v, const PikocFmt *f) {
    Buf body = {0};
    buf_puts(&body, v ? "true" : "false");
    return pad(false, "", &body, false, f);
}

/* ---------------------------------------------------------------- panics */

/* Panics unwind through the regions guarded by `try … finally` (innermost last): each guard is
 * a jmp_buf in the guarded function's frame. The report waits until no guard is left. */
#define PIKOC_MAX_GUARDS 4096
#define PIKOC_MAX_FRAMES 64
static _Thread_local void *guards[PIKOC_MAX_GUARDS];
/* The shadow-stack top when each guard was pushed, restored when a panic jumps to it. */
static _Thread_local PikocFrame *guard_frames[PIKOC_MAX_GUARDS];
static _Thread_local int32_t guard_arenas[PIKOC_MAX_GUARDS];
/* How many objects were being shown when each guard was pushed (a panic that leaves show
 * functions doesn't leave their objects marked, #8). */
static _Thread_local int64_t guard_showing[PIKOC_MAX_GUARDS];
static _Thread_local int nguards;
static _Thread_local char *panic_msg;
static _Thread_local int64_t panic_msg_len;
static _Thread_local const char *panic_file;
static _Thread_local int64_t panic_file_len;
static _Thread_local int32_t panic_line, panic_col;
static _Thread_local void *panic_frames[PIKOC_MAX_FRAMES];
static _Thread_local int panic_nframes;

void pikoc_guard_push(void *buf) {
    if (nguards == PIKOC_MAX_GUARDS) {
        fflush(stdout);
        fputs("fatal: too many nested `finally` regions\n", stderr);
        abort();
    }
    guard_frames[nguards] = pikoc_gc_top;
    guard_arenas[nguards] = pikoc_arena_level();
    guard_showing[nguards] = showing_len;
    guards[nguards++] = buf;
}

void pikoc_guard_pop(void) {
    if (nguards > 0) nguards--;
}

/* A frame's function name: pikoc functions are `pikoc.<name>` (exported in debug builds), the
 * top level is `pikoc_entry`; anything else (the runtime, libc) is NULL. */
static const char *frame_name(void *addr) {
#if PIKOC_BACKTRACE
    Dl_info info, self;
    /* A return address can point just past its function (after a call to a noreturn
     * function), so look up the byte before it. */
    if (dladdr((char *)addr - 1, &info)) {
        const char *n = info.dli_sname;
        if (n) {
            if (n[0] == '_' && strncmp(n + 1, "pikoc", sizeof "pikoc" - 1) == 0) n++;
            if (strncmp(n, "pikoc.", sizeof "pikoc." - 1) == 0) return n + sizeof "pikoc." - 1;
            if (strcmp(n, "pikoc_entry") == 0) return "<main>";
            return NULL;
        }
        /* No symbol outside the executable (glibc's static `__libc_start_call_main`): not
         * ours. The runtime is linked into the executable, so this function's object is it. */
        if (dladdr((void *)frame_name, &self) && info.dli_fbase != self.dli_fbase) return NULL;
    }
#else
    (void)addr;
#endif
    return "";
}

/* 1 in release builds (codegen defines it): traces print offsets for `pikoc symbolize`, also
 * where the executable keeps symbols. (Not const: a weak const default gets folded.) */
__attribute__((weak)) int32_t pikoc_release_trace = 0;

#if PIKOC_BACKTRACE
/* The executable's build ID in hex (`pikoc symbolize` matches it with the debug file): the GNU
 * build-ID note on Linux, the LC_UUID on macOS. "" when there's none. */
static char build_id_hex[65];

#if defined(__APPLE__)
/* (Mach-O's layouts, declared here: cross builds don't have <mach-o/…>.) */
struct pikoc_mach_header_64 {
    uint32_t magic, cputype, cpusubtype, filetype, ncmds, sizeofcmds, flags, reserved;
};
struct pikoc_load_command {
    uint32_t cmd, cmdsize;
};
extern const void *_dyld_get_image_header(uint32_t image_index);

static void find_build_id(void) {
    const struct pikoc_mach_header_64 *h = _dyld_get_image_header(0);
    /* MH_MAGIC_64; LC_UUID is 0x1b, its 16 bytes after the command's header. */
    if (!h || h->magic != 0xfeedfacfu) return;
    const char *p = (const char *)(h + 1);
    for (uint32_t i = 0; i < h->ncmds; i++) {
        const struct pikoc_load_command *lc = (const struct pikoc_load_command *)p;
        if (lc->cmd == 0x1b) {
            const uint8_t *u = (const uint8_t *)(lc + 1);
            for (int k = 0; k < 16; k++) sprintf(build_id_hex + 2 * k, "%02x", u[k]);
            return;
        }
        p += lc->cmdsize;
    }
}
#else
static int build_id_note(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size;
    (void)data;
    /* (The first object is the executable.) */
    for (int i = 0; i < info->dlpi_phnum; i++) {
        const ElfW(Phdr) *ph = &info->dlpi_phdr[i];
        if (ph->p_type != PT_NOTE) continue;
        const char *p = (const char *)(info->dlpi_addr + ph->p_vaddr);
        const char *end = p + ph->p_memsz;
        while (p + sizeof(ElfW(Nhdr)) <= end) {
            const ElfW(Nhdr) *n = (const ElfW(Nhdr) *)p;
            const char *name = p + sizeof(*n);
            const unsigned char *desc =
                (const unsigned char *)name + ((n->n_namesz + 3) & ~3u);
            if (n->n_type == NT_GNU_BUILD_ID && n->n_namesz == 4 && memcmp(name, "GNU", 4) == 0) {
                size_t len = n->n_descsz > 32 ? 32 : n->n_descsz;
                for (size_t k = 0; k < len; k++) sprintf(build_id_hex + 2 * k, "%02x", desc[k]);
                return 1;
            }
            p = (const char *)desc + ((n->n_descsz + 3) & ~3u);
        }
    }
    return 1;
}

static void find_build_id(void) { dl_iterate_phdr(build_id_note, NULL); }
#endif
#endif

/* `Error.stack` (#364). Capturing is cheap: the return addresses as hex text, which the error
 * keeps; naming them waits until `stack` is read. (No backtraces on musl or Windows: "".) */
char *pikoc_frames_capture(size_t *len) {
    *len = 0;
#if PIKOC_BACKTRACE
    void *frames[PIKOC_MAX_FRAMES];
    int n = backtrace(frames, PIKOC_MAX_FRAMES);
    char *out = malloc((size_t)n * 17 + 1);
    if (!out) return NULL;
    size_t k = 0;
    for (int i = 0; i < n; i++) {
        k += (size_t)sprintf(out + k, "%s%" PRIxPTR, i ? " " : "", (uintptr_t)frames[i]);
    }
    *len = k;
    return out;
#else
    return NULL;
#endif
}

/* The captured frames named, one per line: a pikoc function's name (`<main>` for the top level),
 * or in release builds `app+0xOFFSET` for `pikoc symbolize`. The runtime's and libc's frames are
 * left out. */
char *pikoc_frames_format(const char *s, size_t n, size_t *len) {
    *len = 0;
    size_t cap = 256, k = 0;
    char *out = malloc(cap);
    if (!out) return NULL;
#if PIKOC_BACKTRACE
    int release = *(volatile int32_t *)&pikoc_release_trace;
    size_t i = 0;
    while (i < n) {
        char hex[20];
        size_t h = 0;
        while (i < n && s[i] != ' ' && h < sizeof hex - 1) hex[h++] = s[i++];
        hex[h] = 0;
        while (i < n && s[i] == ' ') i++;
        void *addr = (void *)(uintptr_t)strtoull(hex, NULL, 16);
        const char *name = frame_name(addr);
        if (!name) continue;
        char line[512];
        int m;
        if (*name && !release) {
            m = snprintf(line, sizeof line, "%s\n", name);
        } else {
            Dl_info info;
            if (dladdr(addr, &info) && info.dli_fname && info.dli_fbase) {
                const char *base = strrchr(info.dli_fname, '/');
                base = base ? base + 1 : info.dli_fname;
                m = snprintf(line, sizeof line, "%s+0x%" PRIxPTR "\n", base,
                             (uintptr_t)addr - (uintptr_t)info.dli_fbase);
            } else {
                m = snprintf(line, sizeof line, "%p\n", addr);
            }
        }
        if (m <= 0) continue;
        if ((size_t)m >= sizeof line) m = (int)sizeof line - 1;
        while (k + (size_t)m + 1 > cap) {
            cap *= 2;
            char *grown = realloc(out, cap);
            if (!grown) {
                free(out);
                return NULL;
            }
            out = grown;
        }
        memcpy(out + k, line, (size_t)m);
        k += (size_t)m;
    }
#else
    (void)s;
    (void)n;
#endif
    *len = k;
    return out;
}

static _Noreturn void report_panic(void) {
    /* In a worker: it ends, and its parent's `onerror` gets the message. */
    pikoc_worker_failed(panic_msg ? panic_msg : "", panic_msg_len);
    fflush(stdout);
    fputs("panic: ", stderr);
    fwrite(panic_msg, 1, (size_t)panic_msg_len, stderr);
    fputc('\n', stderr);
    /* (The runtime's own checks, like the arena write barrier, know no source location.) */
    if (panic_file_len > 0) {
        fputs("  at ", stderr);
        fwrite(panic_file, 1, (size_t)panic_file_len, stderr);
        fprintf(stderr, ":%d:%d\n", panic_line, panic_col);
    }
    if (panic_nframes > 0) {
        /* Release builds have no symbols: their frames are offsets into the executable, and the
         * build ID finds the debug file (`pikoc symbolize`, spec §7.1). */
        int release = *(volatile int32_t *)&pikoc_release_trace;
        int named = 0;
        for (int i = 0; i < panic_nframes; i++) {
            const char *n = frame_name(panic_frames[i]);
            if (n && *n && !release) named = 1;
        }
        (void)named; /* (only read with backtraces) */
#if PIKOC_BACKTRACE
        if (!named) find_build_id();
        if (!named && build_id_hex[0]) {
            fprintf(stderr, "stack trace (build %s; `pikoc symbolize` resolves it):\n", build_id_hex);
        } else
#endif
            fputs("stack trace:\n", stderr);
        int k = 0;
        for (int i = 0; i < panic_nframes; i++) {
            const char *n = frame_name(panic_frames[i]);
            if (!n) continue;
            if (*n && !release) {
                fprintf(stderr, "  %d: %s\n", k++, n);
                continue;
            }
#if PIKOC_BACKTRACE
            Dl_info info;
            if (dladdr(panic_frames[i], &info) && info.dli_fname && info.dli_fbase) {
                const char *base = strrchr(info.dli_fname, '/');
                base = base ? base + 1 : info.dli_fname;
                uintptr_t off = (uintptr_t)panic_frames[i] - (uintptr_t)info.dli_fbase;
                fprintf(stderr, "  %d: %s+0x%" PRIxPTR "\n", k++, base, off);
                continue;
            }
#endif
            fprintf(stderr, "  %d: %p\n", k++, panic_frames[i]);
        }
    }
    fflush(stderr);
    pikoc_exit(PIKOC_PANIC_EXIT_CODE);
}

static _Noreturn void unwind(void) {
    if (nguards > 0) {
        void *buf = guards[--nguards];
        pikoc_gc_top = guard_frames[nguards];
        /* (Arenas opened inside the guarded region are dropped unchecked.) */
        pikoc_arena_release(guard_arenas[nguards]);
        if (showing_len > guard_showing[nguards]) showing_len = guard_showing[nguards];
        pikoc_longjmp(buf, 1);
    }
    report_panic();
}

_Noreturn void pikoc_resume(void) { unwind(); }

/* A `__catch_panic` handler stops the panic that jumped to it: its message. */
PikocStr *pikoc_panic_taken(void) {
    PikocStr *s = pikoc_str_new(panic_msg ? panic_msg : "", panic_msg ? panic_msg_len : 0);
    panic_nframes = 0;
    return s;
}

_Noreturn void pikoc_panic(const char *msg, int64_t msg_len, const char *file, int64_t file_len,
                         int32_t line, int32_t col) {
    free(panic_msg);
    panic_msg = malloc((size_t)msg_len + 1);
    if (panic_msg) memcpy(panic_msg, msg, (size_t)msg_len);
    panic_msg_len = panic_msg ? msg_len : 0;
    panic_file = file;
    panic_file_len = file_len;
    panic_line = line;
    panic_col = col;
#if PIKOC_BACKTRACE
    panic_nframes = backtrace(panic_frames, PIKOC_MAX_FRAMES);
#endif
    unwind();
}

_Noreturn void pikoc_panic_str(const PikocStr *msg, const char *file, int64_t file_len, int32_t line,
                             int32_t col) {
    pikoc_panic(msg->data, msg->byte_len, file, file_len, line, col);
}

_Noreturn void pikoc_uncaught(const PikocStr *cls, const PikocStr *msg) {
    {
        /* In a worker: it ends, and its parent's `onerror` hears about it (the message, without
         * the stack's `\n    at …` lines, #364). */
        size_t mlen = (size_t)msg->byte_len;
        for (size_t i = 0; i + 8 <= mlen; i++) {
            if (memcmp(msg->data + i, "\n    at ", 8) == 0) {
                mlen = i;
                break;
            }
        }
        size_t n = 9 + (size_t)cls->byte_len + 2 + mlen;
        char *text = malloc(n);
        if (text) {
            memcpy(text, "uncaught ", 9);
            memcpy(text + 9, cls->data, (size_t)cls->byte_len);
            memcpy(text + 9 + cls->byte_len, ": ", 2);
            memcpy(text + 11 + cls->byte_len, msg->data, mlen);
            pikoc_worker_failed(text, (int64_t)n);
            free(text);
        }
    }
    fflush(stdout);
    fputs("uncaught ", stderr);
    fwrite(cls->data, 1, (size_t)cls->byte_len, stderr);
    fputs(": ", stderr);
    fwrite(msg->data, 1, (size_t)msg->byte_len, stderr);
    fputs("\n", stderr);
    fflush(stderr);
    pikoc_exit(1);
}

/* ---------------------------------------------------------------- integer power */

static bool fits_s(__int128 v, int32_t bits) {
    __int128 lim = (__int128)1 << (bits - 1);
    return v >= -lim && v < lim;
}

int64_t pikoc_ipow_s(int64_t base, int64_t exp, int32_t bits, int32_t *overflow) {
    __int128 b = base, acc = 1;
    *overflow = 0;
    while (exp > 0) {
        if (exp & 1) {
            acc *= b;
            if (!fits_s(acc, bits)) {
                *overflow = 1;
                return 0;
            }
        }
        exp >>= 1;
        if (exp > 0) {
            b *= b;
            /* |b| >= 2 and b*b out of range: the result is out of range too. */
            if (!fits_s(b, bits)) {
                *overflow = 1;
                return 0;
            }
        }
    }
    return (int64_t)acc;
}

uint64_t pikoc_ipow_u(uint64_t base, uint64_t exp, int32_t bits, int32_t *overflow) {
    unsigned __int128 b = base, acc = 1;
    unsigned __int128 lim = (unsigned __int128)1 << bits;
    *overflow = 0;
    while (exp > 0) {
        if (exp & 1) {
            acc *= b;
            if (acc >= lim) {
                *overflow = 1;
                return 0;
            }
        }
        exp >>= 1;
        if (exp > 0) {
            b *= b;
            if (b >= lim) {
                *overflow = 1;
                return 0;
            }
        }
    }
    return (uint64_t)acc;
}

/* ---------------------------------------------------------------- coverage */

/* `pikoc test --coverage` (#70): counter `id` of `n` was reached once more. The counters are
 * allocated at the first hit (every hit passes the same `n`) and written at exit when
 * PIKOC_COVERAGE names a directory: `<dir>/<pid>.counts`, the executable's path on the first
 * line (its map is `<exe>.covmap`), then one count per line. */
static uint64_t *cov_counts;
static int64_t cov_n;

void pikoc_cov_hit(int64_t id, int64_t n) {
    uint64_t *c = __atomic_load_n(&cov_counts, __ATOMIC_ACQUIRE);
    if (!c) {
        uint64_t *fresh = calloc((size_t)n, sizeof(uint64_t));
        uint64_t *expected = NULL;
        if (__atomic_compare_exchange_n(&cov_counts, &expected, fresh, 0, __ATOMIC_SEQ_CST,
                                        __ATOMIC_SEQ_CST)) {
            cov_n = n;
            c = fresh;
        } else {
            free(fresh);
            c = expected;
        }
    }
    if (id >= 0 && id < n) __atomic_fetch_add(&c[id], 1, __ATOMIC_RELAXED);
}

extern char **pikoc_argv;

static void cov_dump(void) {
#if defined(__wasi__)
    return; /* (no coverage on WASI: no process ids, no PIKOC_COVERAGE directory) */
#else
    uint64_t *c = __atomic_load_n(&cov_counts, __ATOMIC_ACQUIRE);
    const char *dir = getenv("PIKOC_COVERAGE");
    if (!c || !dir || !*dir || !pikoc_argv || !pikoc_argv[0]) return;
#if defined(_WIN32)
    int pid = _getpid();
#else
    int pid = (int)getpid();
#endif
    char path[4096];
    snprintf(path, sizeof path, "%s/%d.counts", dir, pid);
    FILE *f = fopen(path, "w");
    if (!f) return;
    fprintf(f, "exe %s\n", pikoc_argv[0]);
    for (int64_t i = 0; i < cov_n; i++) fprintf(f, "%" PRIu64 "\n", c[i]);
    fclose(f);
#endif
}

/* ---------------------------------------------------------------- entry */

/* Ends the program with `code`, its output flushed. On WASI a code other than 0 goes through
 * `wasi:cli/exit`'s `exit-with-code`: the preview 1 adapter would make every failure 1. */
void (*pikoc_at_exit)(void);

void pikoc_run_at_exit(void) {
    void (*f)(void) = pikoc_at_exit;
    pikoc_at_exit = NULL;
    if (f) f();
    static int cov_written;
    if (!cov_written) {
        cov_written = 1;
        cov_dump();
    }
}

_Noreturn void pikoc_exit(int code) {
    pikoc_run_at_exit();
    fflush(stdout);
    fflush(stderr);
#if defined(__wasi__) && !defined(PIKOC_BROWSER) /* (the glue's `proc_exit` keeps codes) */
    if (code != 0) {
        extern void wasi_cli_exit_exit_with_code(uint8_t status_code);
        wasi_cli_exit_exit_with_code((uint8_t)code);
    }
#endif
    exit(code);
}

/* The program's arguments, for `std/process` (`args`). */
int pikoc_argc;
char **pikoc_argv;
/* When the program started (monotonic nanoseconds), for `performance.now()`. */
int64_t pikoc_start_ns;

/* A thread whose module instance exists (spec §10.2): the program's main thread, workers,
 * and threads that called into a library (`pikoc_lib_enter`). */
static _Thread_local int lib_ready;

/* The process-wide setup before the program's code runs (`main` is in pikoc_main.c, so a
 * library has none). */
void pikoc_runtime_start(int argc, char **argv) {
    lib_ready = 1;
    pikoc_argc = argc;
    pikoc_argv = argv;
#if defined(_WIN32)
    /* `\n` stays `\n`: the CRT's text mode would write `\r\n`. */
    _setmode(0, _O_BINARY);
    _setmode(1, _O_BINARY);
    _setmode(2, _O_BINARY);
#endif
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    pikoc_start_ns = (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

/* Called first by every `@export("c")` function (spec §12.4): a thread calling in from C
 * gets its own heap and module instance the first time, by running the program's top-level
 * code there. */
void pikoc_lib_enter(void) {
    if (lib_ready) return;
    lib_ready = 1;
    if (!pikoc_start_ns) {
        struct timespec ts;
        clock_gettime(CLOCK_MONOTONIC, &ts);
        pikoc_start_ns = (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
    }
    pikoc_entry();
    fflush(stdout);
}

/* (A worker thread runs its own entry.) */
void pikoc_lib_ready(void) { lib_ready = 1; }

#if defined(PIKOC_BROWSER)
/* wasm32-browser (spec §12.3): there's no `_start`; the JavaScript glue (`app.js`) calls
 * `pikoc_start`, then `pikoc_resume` (`pikoc_browser_resume`) whenever the event loop's next timer is due, for as long as
 * `pikoc_browser_pending` says something is (decision 258). The loop never blocks: where it
 * would wait it returns (`__io` 138), leaving the wait to the host. */
extern void __wasm_call_ctors(void);
extern int __main_void(void);
extern int64_t pikoc_browser_wait;
/* The core library's `__runEventLoop` (absent when the program has no loop). */
extern void pikoc_run_event_loop(void) __attribute__((weak));

__attribute__((export_name("pikoc_start"))) int pikoc_start(void) {
    __wasm_call_ctors();
    return __main_void(); /* args from the glue, then `main` */
}

__attribute__((export_name("pikoc_resume"))) void pikoc_browser_resume(void) {
    if (pikoc_run_event_loop) pikoc_run_event_loop();
    fflush(stdout);
    fflush(stderr);
}

/* For the glue's conversions of `@export("js")` arguments and results (decision 258). */
__attribute__((export_name("pikoc_js_alloc"))) void *pikoc_js_alloc(int32_t n) {
    void *p = calloc(1, n > 0 ? (size_t)n : 1);
    if (!p) abort();
    return p;
}
__attribute__((export_name("pikoc_js_free"))) void pikoc_js_free(void *p) { free(p); }
/* A string of `n` bytes for the glue to fill in (at offset 32), pinned until it's unpinned;
 * `pikoc_js_str_done` then counts its characters. */
__attribute__((export_name("pikoc_js_str"))) PikocStr *pikoc_js_str(int32_t n) {
    PikocStr *s = str_alloc(n);
    pikoc_gc_pin(s);
    return s;
}
__attribute__((export_name("pikoc_js_str_done"))) void pikoc_js_str_done(PikocStr *s) {
    s->char_len = count_chars(s->data, s->byte_len);
}
__attribute__((export_name("pikoc_js_pin"))) void pikoc_js_pin(void *p) { pikoc_gc_pin(p); }
__attribute__((export_name("pikoc_js_unpin"))) void pikoc_js_unpin(void *p) { pikoc_gc_unpin(p); }

/* How long until the loop wants `pikoc_resume` (ms), or -1 when it has finished. */
__attribute__((export_name("pikoc_browser_pending"))) int64_t pikoc_browser_pending(void) {
    int64_t w = pikoc_browser_wait;
    pikoc_browser_wait = -1;
    return w;
}
#endif
