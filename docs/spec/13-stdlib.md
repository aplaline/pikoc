# 13. Standard library

The stdlib is **batteries included**, and its API is **Web/Deno-compatible** wherever a Web
standard exists. Porting TS code should mostly mean adding types. All I/O is **async only**.

## 13.1 Globals
`print`, `println`, `console` (#379: `log`, `info`, `debug` to stdout, `error`, `warn` to stderr,
up to 6 arguments separated by spaces, strings as they are and other values in their debug form
`${x:?}`; `assert(condition, message?)` writes `Assertion failed` and carries on), `assert`,
`panic`, `Math`, `JSON`, `Array`, `Map`, `Set`, `Promise`, `Error` and
the built-in error classes, `fetch`, `Request`, `Response`, `Headers`, `URL`, `URLSearchParams`,
`TextEncoder`, `TextDecoder`, `setTimeout`, `setInterval`, `clearTimeout`, `queueMicrotask`,
`structuredClone`, `crypto` (`getRandomValues`, `randomUUID`, `subtle`), `performance.now()`,
`AbortController`, `AbortSignal`, `Worker`, `WeakRef`, `WeakMap`, `WeakSet`,
`FinalizationRegistry`, `Arena` (§9.4), `parseInt(s, radix?): int` (JavaScript's parsing: the
radix, or 16 after a `0x` prefix without one; a string without leading digits panics, since
`int` has no `NaN`: #374) and `parseFloat(s): number` (JavaScript's: the number at the start,
`NaN` without one), `isNaN`/`isFinite` (a string is converted first), `Number`, `String` and
`Boolean` (#375: called as functions they convert, as JavaScript's do, `Boolean` by
JavaScript's truthiness; `Number`'s statics are `MAX_SAFE_INTEGER`, `MIN_SAFE_INTEGER` (as
`int`s), `EPSILON`, `MAX_VALUE`, `MIN_VALUE`, `NaN`, `POSITIVE_INFINITY`, `NEGATIVE_INFINITY`,
`isNaN`, `isFinite`, `isInteger`, `isSafeInteger`, `parseFloat`, `parseInt`), and `eprint(text)` and
`eprintln(text = "")`, which write to stderr at once, after what `print` wrote. Integer arrays
have `sum()`; arrays have `shift()` and `unshift(...items)`, and strings `toUpperCase()`/`toLowerCase()`
(Unicode's full default case mapping, final sigma included, as JavaScript's; `toLocaleUpperCase`/
`toLocaleLowerCase(locale)` add Turkish and Azerbaijani i: #380), `trim`/`trimStart`/`trimEnd`
(JavaScript's white space, Unicode spaces too), `substring(start, end?)`
(JavaScript's clamping and swapping), `codePointAt(i)` (`null` outside; positions count code
points) and `localeCompare(other)` (case-insensitive first, then lower case first, as ICU orders
ASCII). Characters have `isDigit()`, `isAlpha()`, `isAlphanumeric()` and `isWhitespace()` (ASCII
only), and `new Map(other)` copies a map: the same entries in the same order (decision 344); more generally `new Map(iterable)` takes `[key, value]` pairs and `new Set(iterable)` values (#377: an array literal of mixed pairs, `[["a", 1]]`, is typed as tuples there). `Object` (#378) has JavaScript's `keys`, `values`, `entries` (an object's public fields in declaration order, values as `unknown`; a `Map<string, V>` record's entries with their type), `fromEntries` (a `Map<string, V>`) and `assign` (fields of the same names, through reflection; an object can't gain fields). Numbers have JavaScript's `toString(radix)`, `toFixed(digits)`, `toPrecision(p)` and
`toExponential(digits?)` (#376), rounding the exact binary value as JavaScript does (the larger
on a tie: `(2.5).toFixed(0)` is `3`, `(1.005).toFixed(2)` is `1.00`); a fractional
`toString(radix)` is V8's digits; arguments out of range throw `RangeError` (unchecked).

Arrays have JavaScript's methods (decision 394, #361, #365). Callbacks get the element, its index
and the array, `f(x, i, xs)` (`reduce`/`reduceRight`: `f(acc, x, i, xs)`), and may declare fewer
parameters (§5.6); the length is read once at the start, so elements pushed meanwhile aren't
visited and the call stops early when the array shrinks. Besides `map`, `filter`, `forEach`,
`find`, `findIndex`, `some`, `every`, `reduce`, `indexOf`, `includes`, `join`, `slice`, `splice`,
`concat`, `reverse` and `sort`: `at(i)` (`null` outside; negative counts from the end),
`lastIndexOf`, `indexOf`/`includes`/`lastIndexOf` with a start index, `findLast`,
`findLastIndex`, `reduce(f)` and `reduceRight(f)` without an initial value (a `TypeError` for an
empty array), `reduceRight(f, initial)`, `fill(value, start?, end?)`, `copyWithin(target, start,
end?)`, `flat()` (one level, on a `T[][]`), `flatMap(f)`, `keys()`, `values()` and `entries()`
(iterators, `[i, x]` pairs for `entries`), and the copying `toSorted()`, `toReversed()`,
`toSpliced(…)` and `with(i, value)` (a `RangeError` outside the array). `includes` finds `NaN`
(`indexOf` doesn't), and `join` writes a `null` element as nothing. `Array.from(iterable,
f?)`, `Array.of(...items)` and `Array.isArray(x)` are statics of the global `Array` (`isArray`
goes by the value's static type, and for a union or nullable by what it holds; it's false for an
`unknown`).

`Map` and `Set` iterate as JavaScript's do (decision 395, #362): `keys()`, `values()` and
`entries()` (and `for-of`) return **live iterators** in insertion order, so entries added while
one runs are visited and deleted ones are skipped, also after the map compacts itself or is
cleared. `Set.keys()` is `values()`, `Set.entries()` gives `[v, v]` pairs, and `forEach` passes
`(value, key, map)` (`(value, value, set)` for a set). For an array, `Array.from(m.keys())`. The
iterator protocol's `null` for "done" (§5.7) stops `values()` at a `null` value of a nullable
value type: use `entries()` or `forEach` then. `Headers`, `URLSearchParams` and `FormData` return
iterators from `keys()`, `values()` and `entries()` too (snapshots, taken when called).
`DataView` (§13.5) and `Promise.withResolvers<T, E>()` (ES2024: a pending `promise` with `resolve(value)`
and `reject(error)` functions, so `const { promise, resolve } = Promise.withResolvers<…>()` works; #384) are globals too, and `string.fromUtf8(bytes)` and `string.fromCBytes(bytes)`
make text of bytes without throwing (decision 345).

Text that may not be a number is parsed with the number types' `parse` (decision 340), which give
`null` instead of panicking: `int.parse(s, radix = 10): int?` and the same for `i8` … `i64` and
`u8` … `u64` (an optional sign, digits of the radix, nothing else; `null` when the value doesn't
fit the type), and `number.parse(s): number?` (`f64`, `f32`: decimal with an optional fraction and
exponent, `Infinity`, `NaN`). Spaces around the text are allowed.
```ts
const port = int.parse(text) ?? 8080
const mask = u32.parse("ff00", 16)
```

APIs that mirror a Web standard take that standard's **options object**, as a struct built from
an object literal (`fetch(url, { method: "POST", headers })`, `postMessage(m, { transfer })`).
pikoc's own APIs take options as named arguments (`new Command("git", args, cwd: repo)`).

```ts
const res = await fetch("https://api.example.com/users")
const users = await res.json<User[]>()        // typed, generated like JSON.parse<T>
```

## 13.2 Modules
| Module | Contents (draft) |
|--------|------------------|
| `std/timers` | `delay(ms, signal?)`: a cancellable promise timer (§10.5); `withTimeout(promise, ms)` and `TimeoutError` |
| `std/fs` | `readText`, `readBytes`, `writeText`, `writeBytes`, `open` (`File implements AsyncDisposable`), `readDir` (async iterator), `stat`, `mkdir`, `remove`, `rename`, `copy`, `symlink`, `readlink`, `chmod`, `watch` |
| `std/path` | `join`, `resolve`, `dirname`, `basename`, `extname`, `relative`, `sep` |
| `std/process` | `args`, `argv0`, `execPath`, `env`, `exit`, `cwd`, `spawn`/`Command` (async), `stdin`/`stdout`/`stderr` streams |
| `std/net` | TCP/UDP and Unix-domain sockets, `listen`, `connect`, `listenUnix`, `connectUnix`, DNS |
| `std/http` | `serve(handler)` on top of Web `Request`/`Response` (Deno.serve-like), WebSocket |
| `std/streams` | Web Streams: `ReadableStream`, `WritableStream`, `TransformStream`; `ByteStream`, `Channel`, `bytePipe`, length-prefixed framing |
| `std/bytes` | `ByteBuffer` |
| `std/checksum` | `Crc`, `crc`, `crc32` and the catalogue's CRC-8/16/32 algorithms |
| `std/os` | `platform`, `homeDir`, `tmpDir`, `dataDir`, `localDataDir`, `cacheDir`, `configDir`, `stateDir`, `userDirs` |
| `std/posix` | `open`, `fcntl`, `ioctl`, `close`, `dup`, `isatty`, `read`, `write`, `errno`, `errnoMessage`, `O_*`, `F_*`, `E*` (Linux, macOS) |
| `std/regex` | `RegExp` (also produced by regex literals) |
| `std/crypto` | hashes, HMAC, AEAD, signatures (Web Crypto shape) |
| `std/time` | `Instant`, `Duration`, `DateTime`, time zones, plain dates and times (Temporal) |
| `std/intl` | `DateTimeFormat` and `NumberFormat` (JavaScript's `Intl`, #61, #385) |
| `std/gc` | GC control (§9) |
| `std/worker` | `self` inside workers (§10) |
| `std/reflect` | runtime reflection (§11) |
| `std/meta` | decorator/comptime API (§11) |
| `std/js` | `JsValue`, `js.global` (wasm32-browser) |
| `std/test` | `describe`, `test`, `expect`, mocks (§14) |
| `std/math` | vectors/matrices (`Vec2/3/4`, `Mat3`, `Mat4`, `Quat`, and `f32` ones, with operator overloads), bigint, random |
| `std/collections` | `Deque`, `PriorityQueue`, `SortedMap`, `SortedSet`, `MultiMap`, `LinkedList`, `LruCache`, `BitSet` |
| `std/encoding` | base64, hex, utf-16, csv, toml |
| `std/fmt` | `Formattable`, padding/number formatting helpers, `wrap` |
| `std/text` | `editDistance`, `camelCase`, `kebabCase`, `snakeCase` |
| `std/term` | `stripAnsi`, `displayWidth` |

## 13.3 Target availability
`std/fs`, `std/net` and `std/process` aren't available on `wasm32-browser`, and importing them there
is a **compile error**. Use platform-specific files (`storage.wasm.pi` / `storage.pi`) to provide
alternatives.

A JS-compatible `Date` global is kept so ported code works, but new code should use `std/time`.
`std/math` includes `Vec2`, `Vec3`, `Vec4`, `Mat4` and `Quat` as structs with operator overloads.

### Availability matrix
| Module / feature | native | wasm32-wasi | wasm32-browser |
|------------------|:------:|:-----------:|:--------------:|
| `std/fs` | ✅ | ✅ (preopened dirs) | ❌ compile error |
| `std/net` | ✅ | ✅ (WASI p2 sockets) | ❌ compile error |
| `std/process`: args, env, exit, cwd, stdio | ✅ | ✅ | ❌ compile error |
| `std/process`: `Command` (spawn) | ✅ | ❌ (no WASI support yet) | ❌ |
| `Worker`, `std/worker` | ✅ | ❌ (wasi-threads unstable) | ✅ (Web Workers) |
| `fetch`, `std/http` client | ✅ | ✅ (wasi-http) | ✅ (browser fetch) |
| `std/http` `serve` | ✅ | ✅ (wasi-http incoming) | ❌ |
| `std/os` | ✅ | ✅ | ❌ compile error |
| `std/posix` | ✅ Linux, macOS (❌ Windows) | ❌ | ❌ |
| `std/js` | ❌ | ❌ | ✅ |
| everything else | ✅ | ✅ | ✅ |

Using an unavailable feature is a **compile error** that names the target. `comptime if
(target…)` or platform-specific files work around it. It's reported at the import (E0356): a module,
or a name from one (`Command` on wasm32-wasi; `serve` in the browser). `Worker` is a global:
`new Worker(…)` in the program's own code is E0356 on wasm32-wasi, as is importing `std/worker`
there. Decision 260.

### External processes
One cross-platform API runs wherever the platform supports processes, which is every native
target. Arguments are passed as an array, never through a shell, so there are no quoting
differences between Windows and POSIX. (Windows runs `.bat` and `.cmd` files with `cmd.exe`: an
argument for one that can't be passed safely, with a `"`, a `%` or a line end, is an error.)
```ts
import { Command } from "std/process"

const out = await new Command("git", ["status", "--short"], cwd: repo).output()
println(out.stdout)                         // string; out.code: i32; out.stderr

const child = new Command("ffmpeg", args, stdin: "pipe", stdout: "pipe", env: { "LANG": "C" }).spawn()
await child.stdin.write(bytes)
for await (const chunk of child.stdout) handle(chunk)
const status = await child.status()         // throws ProcessError when spawning fails
child.kill()                                // SIGTERM / TerminateProcess
```
`Command.shell("ls | wc -l")` runs through the platform shell when that's explicitly wanted.
On Windows that's `cmd.exe /d /s /c "script"` with the script as it is (as Node does), and a
program without an extension is looked up as CreateProcess does (`.exe` added, `PATH` last).
Windows has no signals: `kill` terminates the child, whose status then reads as if the signal
had ended it (`code` 128 + its number, `signal` set; decision 251).

```text
new Command(program, args = [], cwd?: string, env?: Map<string, string>, clearEnv = false,
            stdin: Stdio = "inherit", stdout: Stdio = "inherit", stderr: Stdio = "inherit")
type Stdio = "inherit" | "pipe" | "null"
Command.shell(script, …the same options)       // /bin/sh -c script (cmd.exe /c on Windows)
cmd.spawn(): Child                              // never throws; failures surface in status()
cmd.output(): Promise<Output, ProcessError>     // stdout and stderr piped, read as UTF-8
cmd.status(): Promise<ExitStatus, ProcessError>
```
`env` adds to or replaces this process's variables (with `clearEnv`, it's all the child gets);
a relative `cwd` is resolved against the working directory. A `Child` has `pid` (0 when it
couldn't start), `stdin` (a `Writer`), `stdout` and `stderr` (`Reader`s), `status()` (the same
promise on every call), `output()` (everything its piped streams still have, plus its status)
and `kill(signal = "SIGTERM")` (`"SIGKILL"`, `"SIGINT"`, `"SIGHUP"`; nothing happens once it has
ended). Using a stream that isn't piped panics. `ExitStatus` is `{ success, code, signal }`
(`code` is 128 + the signal's number when a signal ended the child, `signal` is `null`
otherwise); `Output` adds `stdout` and `stderr` strings. `ProcessError` (`command`, `kind` as
`IoError`'s, `message`: `cannot run nope: no such file or directory`) also reports output that
isn't UTF-8 (`InvalidData`).

A `Reader` reads chunks of bytes: `read(n = 65536): Promise<Uint8Array?, IoError>` (`null` at
the end), `for await (const chunk of r)`, or `text()` for the rest as UTF-8; one read at a
time (a second one while the first waits panics). `close()` stops reading: a pending read settles
with `null`, as do later ones, and the descriptor is closed (this process's stdin stays open), so a
program can stop reading a pipe or device whose other end never writes (decision 324). A `Writer` has `write(data: Uint8Array)` and
`writeText(text)` (both `Promise<int, IoError>`, the bytes written), which happen in the order
they're made, and `close()`, which ends the child's input after them. A child that stops
reading makes writes reject (`Other`, os error 32) instead of ending the program.

This process: `args: string[]` (the arguments after the program), `argv0` (the program as it
was started: its command line's first word as given; under `pikoc run --interp`, the entry
file), `execPath(): string?` (the program's file, absolute, symlinks resolved; the entry file
in the interpreter; `null` on WASI; decision 343), `pid`, `cwd()`, `env`
(`get(name): string?`, `has`, `set`, `delete`, `toObject(): Map<string, string>`; children
started later see changes), `exit(code = 0)` (ends the program at once: no `finally` blocks,
pending promises dropped; called in a worker, it ends the whole program too, decision 321) and `stdin` (a `Reader`), `stdout`, `stderr` (`Writer`s whose writes
are in order with `print`). `stdin`, `stdout` and `stderr` say whether they're a terminal
(`isTerminal`), and the writers give its size (`columns` and `rows`, `null` when it isn't one).
A writer's `hasColors()` says whether to write colours: no when `NO_COLOR` is non-empty or
`FORCE_COLOR` is `0` or `false`, yes when `FORCE_COLOR` is otherwise non-empty or `CLICOLOR_FORCE`
is set, else whether it's a terminal (decision 344).

## 13.4 Async-only I/O
No I/O function has a synchronous variant. Scripts use top-level `await`:
```ts
import { readText } from "std/fs"
const text = await readText("notes.txt")
for (const line of text.split("\n")) println(line)
```

### `std/fs`
Each operation runs on the runtime's I/O threads and settles its promise on the event loop.
Failures reject with the global `IoError` (`path`, `message`, and a portable `kind`:
`NotFound`, `AlreadyExists`, `PermissionDenied`, `NotADirectory`, `IsADirectory`,
`DirectoryNotEmpty`, `InvalidData`, `Other`); messages read `no such file or directory: a.txt`.
```text
readText(path): Promise<string, IoError>              // UTF-8; other bytes: InvalidData
readBytes(path): Promise<Uint8Array, IoError>
writeText(path, text, append = false), writeBytes(path, data: Uint8Array, append = false)
stat(path, followLinks = true): Promise<FileInfo, IoError>  // isFile, isDirectory, isSymlink, size, mtime (ms)
exists(path): Promise<bool>
mkdir(path, recursive = false), remove(path, recursive = false), rename(from, to)
copy(from, to)                                         // a file; keeps its permissions
symlink(target, path), readlink(path): Promise<string, IoError>  // target as written (not on Windows yet)
chmod(path, mode)                                      // 0o644 …; Windows: the owner's write bit only
readDir(path): AsyncIterator<DirEntry> throws IoError  // name, isFile, isDirectory, isSymlink; name order
open(path, read = true, write = false, append = false, create = false, truncate = false,
     createNew = false): Promise<File, IoError>
```
A `File` (`AsyncDisposable`) has `read(n): Promise<Uint8Array?>` (`null` at the end), `readable`
(the rest as a `ReadableStream<Uint8Array>` of chunks up to 64 KiB, closing the file at its end;
through `textDecoderStream()` for big text files, #64), `write(data):
Promise<int>`, `seek(position): Promise<int>` (from the start), `close()` (twice is fine) and
`path`. Using it after `close` panics.

```text
watch(path, recursive = true): Promise<Watcher, IoError>
```
A `Watcher` (`Disposable`, an async iterator: `next(): Promise<WatchEvent?>`, `for await`) reports
`WatchEvent`s (`kind`: `"create"`, `"modify"` or `"remove"`; `path`: the watched path joined with
the entry's path, or the watched path itself when watching a file). Events are differences between
snapshots of the tree (kind, size, modification time, inode per entry), compared when an event is
asked for and again while one waits, in path order. So changes made while nobody waits arrive
together as one difference (a file created and written is one `create`; created and removed,
nothing), a rename is a `remove` and a `create`, and directories are never `modify`d.
`close()` (twice is fine) makes waiting and later `next()` calls return `null`. The OS says which
directories changed (inotify on Linux, FSEvents on macOS, `ReadDirectoryChangesW` on Windows), and
only those are looked at again (nothing without a change). When it can't say (dropped events, an
overflowed queue or buffer, Linux's watch limit, a watched file, a root that's gone), the watcher
looks at the whole tree, the OS notification (inotify, kqueue, a Windows change notification) only
waking it up, and also every 250 ms: on a big tree (tens of thousands of entries) that costs
noticeable CPU, and on macOS a change to a file's contents in a tree of more than 256 entries (only
directories get a kqueue descriptor then) is only noticed by the 250 ms look.

### `StringBuilder`
A core class (no import): `append(x)` adds `x`'s string form and returns the builder (to chain),
`length` counts its characters, `clear()` empties it and `toString()` joins the pieces once. For
building a long string piece by piece: `+` copies the string so far each time.

### `std/path`
Node's `path`: `sep`, `delimiter`, `isAbsolute`, `normalize` (`a//b/../c/` → `a/c/`),
`join(...parts)`, `resolve(...parts)` (from the working directory; no trailing separator),
`dirname`, `basename(p, ext = "")`, `extname` (`.bashrc` has none), `relative(from, to)`.
`posix` and `win32` have these with `path.posix` and `path.win32` semantics on every platform;
the module's own are the target's (decision 250). Windows paths take `\` and `/` as separators,
drive letters (`C:`) and UNC roots (`\\server\share`), give results with `\`, and compare
case-insensitively in `relative`; per-drive working directories and `\\?\` paths aren't
supported. On Windows, `std/fs` takes paths in either form and returns native ones (the working
directory, `watch` events joined with `\`).

### `std/net`
TCP, Unix-domain sockets, UDP and DNS. Every operation that can wait (accepting, connecting, reading, writing,
sending, receiving, resolving) runs on the runtime's I/O threads and settles its promise on the
event loop. Failures reject with `NetError` (`address` as `host:port`, `message`, and a portable
`kind`: `ConnectionRefused`, `ConnectionReset`, `AddrInUse`, `AddrNotAvailable`, `TimedOut`,
`HostNotFound`, `InvalidData`, `PermissionDenied`, `Other`); messages read
`connection refused: 127.0.0.1:9`.
```ts
import { listen, connect } from "std/net"

const server = await listen(port: 9000)          // hostname = "127.0.0.1"; port 0 picks one
for await (const conn of server) echo(conn)       // conns until server.close()

const conn = await connect(9000, hostname: "localhost")
await conn.writeText("hi")
conn.closeWrite()
println(await conn.text())
conn.close()
```
```text
listen(port = 0, hostname = "127.0.0.1"): Promise<Listener, NetError>   // "0.0.0.0"/"::": every interface
connect(port, hostname = "127.0.0.1"): Promise<Conn, NetError>          // tries each address in turn
listenUnix(path): Promise<Listener, NetError>    // a Unix-domain socket (a stale socket file is replaced)
connectUnix(path): Promise<Conn, NetError>       // (macOS, Linux, Windows 10+; not WASI)
bind(port = 0, hostname = "127.0.0.1", options?: { reuseAddress? }): Promise<UdpSocket, NetError>
resolve(hostname): Promise<string[], NetError>                          // IP addresses, no repeats
networkInterfaces(): NetworkInterface[]  // { name, family: 4|6, address, up, loopback, multicast }
type Addr = { hostname: string, port: int }                             // hostname is an IP address
```
A Unix-domain socket's `Addr` is `{ hostname: path, port: -1 }` for both ends, and `NetError`s
name the path. Closing its listener removes the socket file, as in Node.js, and so does the
program's end while it's open (a return, `exit()`, a panic, and natively SIGINT, SIGTERM, SIGHUP
and crash signals whose action is the default; not SIGKILL). A socket file that
nothing listens on (a server that crashed left it) is replaced; a live listener's, or a file
that isn't a socket, gives `AddrInUse` (decision 325).
A `Listener` has `addr`, `accept(): Promise<Conn?, NetError>` (several at once each get a
connection, #65; `null` once closed), `for await`, and `close()` (twice is fine; a waiting `accept` gives `null`; accepted
connections stay open). A `Conn` has `localAddr`, `remoteAddr`, `read(n = 65536):
Promise<Uint8Array?, NetError>` (`null` once the other side finished writing or this side is
closed), `for await` over chunks, `text()` (the rest as UTF-8), `write(data)` and
`writeText(text)` (`Promise<int, NetError>`, in the order they're made), `closeWrite()` (the
other side reads the end after earlier writes; reading goes on) and `close()` (after earlier
writes; a waiting read gives `null`). One read at a time; a second while one waits panics, as
does writing after `closeWrite`/`close`. `setNoDelay(noDelay = true)` (`TCP_NODELAY`) and
`setKeepAlive(enable = false, initialDelay = 0)` (milliseconds of idling before the first probe;
0: the system's) set options (#65; a `NetError` on WASI). A `UdpSocket` has `addr`, `send(data, port, hostname =
"127.0.0.1")`, `sendText(text, port, hostname)` (one datagram each), `receive(n = 65536):
Promise<Datagram?, NetError>` (`{ data: Uint8Array, addr }`; bytes past `n` are dropped; `null`
once closed) and `close()`. Multicast (#214; IPv4 and IPv6, not on WASI or in the browser):
`addMembership(group, interfaceAddress = "")`, `dropMembership(…)`, `setMulticastTTL(n)`,
`setMulticastLoopback(on)` and `setMulticastInterface(address)`, as in Node.js's `dgram`; they
throw `NetError`. `bind`'s `reuseAddress` (`SO_REUSEADDR`, and `SO_REUSEPORT` where there is one)
lets several sockets share a port, e.g. mDNS's 5353 with the system's responder.
`networkInterfaces()` lists one entry per address (empty on WASI and in the browser). Web Streams (`conn.readable`, `conn.writable`) come with
`std/streams`. `TcpStream(conn)` and `UdpStream(socket, peerPort?, peerHost?)` are `ByteStream`s
(§13.5); a `UdpStream` without a peer answers whoever sent the last datagram it read (writes before
that are dropped).

### `std/os`
Where things go on this system (decision 345). `platform` is `"linux"`, `"macos"`, `"windows"` or
`"wasi"`. `homeDir()` (`$HOME`, `%USERPROFILE%`), `tmpDir()` (`$TMPDIR`, `%TEMP%`, `%TMP%`, else
`/tmp` or `C:\Windows\Temp`), and the per-user directories, `null` where nothing says:

| | Linux (XDG) | macOS | Windows |
|---|---|---|---|
| `dataDir()` | `$XDG_DATA_HOME`, `~/.local/share` | `~/Library/Application Support` | `%APPDATA%` |
| `localDataDir()` | as `dataDir()` | as `dataDir()` | `%LOCALAPPDATA%` |
| `cacheDir()` | `$XDG_CACHE_HOME`, `~/.cache` | `~/Library/Caches` | `%LOCALAPPDATA%` |
| `configDir()` | `$XDG_CONFIG_HOME`, `~/.config` | `~/Library/Application Support` | `%APPDATA%` |
| `stateDir()` | `$XDG_STATE_HOME`, `~/.local/state` | `null` | `null` |

They come from the environment; a variable that is empty or not an absolute path is ignored, as the
XDG specification says. Nothing is created. `userDirs(vars, os = platform)` gives all of them for an
environment and system (tests, or another system's layout).

### `std/posix`
Linux and macOS (decision 345): the POSIX calls device code needs, declared once, since header
imports leave variadic functions out (§12.2) and two declarations of one C symbol with different
signatures don't link. `open(path, flags, ...)`, `fcntl(fd, cmd, ...)`, `ioctl(fd, request, ...)`,
`close`, `dup`, `isatty`, `read(fd, buf: ptr<u8>, n)` and `write` (inside `unsafe` with a buffer:
`ptr.bytes(view)`); `errno()` (right after the failing call) and `errnoMessage(e = errno())`; the
`open` flags (`O_RDONLY` … `O_CLOEXEC`, each system's values), `F_GETFD`, `F_SETFD`, `F_GETFL`,
`F_SETFL`, `FD_CLOEXEC` and common `errno` values (`ENOENT`, `EAGAIN`, `EBUSY`, `ENOTTY`, …).

## 13.5 Streams and encoding
### `TextEncoder` and `TextDecoder`
Globals, as WHATWG Encoding: the encoder writes UTF-8, the decoder reads UTF-8, UTF-16 and the
legacy encodings.
`new TextEncoder().encode(text): Uint8Array`. `new TextDecoder(label = "utf-8", { fatal,
ignoreBOM })` takes the Web's labels of UTF-8, UTF-16LE (`"utf-16"`, `"ucs-2"`, …) and UTF-16BE
(`encoding` says which; #63: lone surrogates and an odd last byte are errors as below, a surrogate
pair can be split across streamed chunks) and of the Encoding Standard's legacy encodings (#63:
the 28 single-byte ones such as `windows-1252`, which `latin1` names, `iso-8859-2` and `koi8-r`;
`gbk`/`gb18030`, `big5`, `euc-jp`, `iso-2022-jp`, `shift_jis`, `euc-kr`, `x-user-defined`),
decoded by the standard's algorithms over its index tables (`stdlib/core/data/encodings.txt`,
generated by `scripts/gen-encodings.py`, embedded and paid for only by programs that decode
one; CC BY 4.0, in the notices file). Where Node's ICU differs from the standard (C1 bytes in
EUC-JP and EUC-KR, Big5's private-use code points, an ASCII byte after a bad lead), pikoc follows
the standard, as Firefox does. Another label, or the `replacement` encoding's, throws a
`RangeError`;
`decode(bytes = empty, { stream }): string throws TypeError`: each invalid sequence becomes
U+FFFD (the WHATWG "maximal subpart" rule) or, with `fatal`, throws `TypeError` (`The encoded
data was not valid utf-8 (at byte 1)`); a leading BOM is dropped unless `ignoreBOM`; with
`stream`, an incomplete sequence at the end waits for the next call. `TypeError` and `RangeError`
are core error classes. `Uint8Array` has `subarray(begin, end?)`, `slice(begin, end?)` (negative
positions count from the end; one copy), `set(source: Uint8Array, offset = 0)` (copies in one go,
overlap allowed; throws a `RangeError` if `source` doesn't fit, decision 397; `setAll` is its old
name), `copyWithin(target, start, end?)` (as on the Web; returns the view) and
`Uint8Array.from(values: int[])`.

`TextDecoder.utf8(options = {})` (no label) can't throw. `string.fromUtf8(bytes)` decodes as a decoder that
isn't fatal, keeping a BOM, and never throws; `string.fromCBytes(bytes)` stops at the first NUL byte
(a C string or a `char[n]` field). `Uint8Array` also has `indexOf(byte, from = 0)`, `includes`,
`fill(byte, start = 0, end?)` (as on the Web) and `equals(other)` (same length and bytes).

### `DataView`
A global, as on the Web: `new DataView(buffer, byteOffset = 0, byteLength?)`, or `new
DataView(view: Uint8Array)` for the view's bytes. `getInt8`/`getUint8`, `getInt16`/`getUint16`,
`getInt32`/`getUint32` (`int`), `getBigInt64` (`i64`), `getBigUint64` (`u64`), `getFloat16`
(ES2025, `f64`), `getFloat32` (`f32`), `getFloat64`, and the `set…` counterparts (integers store
their low bits; `setFloat16` rounds to nearest, ties to even, overflowing to infinity), all at any
byte offset and big-endian unless `littleEndian` is true. An access outside the view throws a
`RangeError`, as on the Web, which the accessors declare (decisions 345, 397).

### `std/bytes`
`ByteBuffer(capacity = 256)`: bytes written at the end (`write(bytes)`, `writeByte(b)`,
`writeUint16`, `writeUint32`, `writeBigUint64`, `writeFloat16`, `writeFloat32`, `writeFloat64`,
each with `littleEndian = false`) and read from the front (`read(n): Uint8Array?`, a copy, `null`
while it holds fewer; `skip(n)`; `get(i)`); `length`, `bytes()` (a view, valid until the next
write), `toUint8Array()`, `reserve(n)`, `clear()`. The storage doubles; bytes already read are
reclaimed when room is needed.

### `std/checksum`
`CrcSpec { width, poly, init, reflected, xorOut }` describes a CRC of 8 to 32 bits as the CRC
catalogue does; the presets are `CRC32`, `CRC32C`, `CRC16_MCRF4XX` (MAVLink's), `CRC16_X25`,
`CRC16_CCITT_FALSE`, `CRC16_XMODEM`, `CRC16_KERMIT`, `CRC16_MODBUS`, `CRC16_ARC` and `CRC8`. `new
Crc(spec, previous?)` is a running CRC (`update(bytes)`, `updateByte(b)`, `value`, `reset()`);
with `previous` it carries on after bytes whose CRC that was. `crc(bytes, spec = CRC32,
previous?)` and `crc32(bytes, previous = 0)` (zlib's) do it in one call.

### `std/encoding`
`base64.encode(data, url = false)` (RFC 4648; `url` uses `-`/`_` without padding) and
`base64.decode(text): Uint8Array throws TypeError` (either alphabet, padding optional,
whitespace skipped); `hex.encode(data)` (lowercase) and `hex.decode(text) throws TypeError`.
`csv.parse(text, { separator }): string[][] throws SyntaxError` reads RFC 4180 (quoted fields
with separators, doubled quotes and line breaks; `\n` or `\r\n` rows; a quote inside an unquoted
field kept; an unclosed quoted field, or text after one, is a `SyntaxError` with its line), and
`csv.stringify(rows, { separator, lineEnding = "\n" })` quotes the fields that need it (#63).
`toml` reads and writes TOML v1.0 (#63): `toml.parseValue(text): TomlValue throws SyntaxError`
gives the root table as a tree (`TomlValue`: `Str`, `Int`, `Float`, `Bool`, `DateTime` (its RFC
3339 text), `Array`, `Table` (a `Map`, keys in document order)); `toml.parse<T>(text)` reads
it into a `T` through the JSON machinery (`@json.name` applies; dates are strings);
`toml.stringify(tree)` writes plain keys, then `[tables]` and `[[arrays of tables]]` with
dotted headers, and `toml.stringify<T>(value)` does the same for a struct or map (nulls left
out). A key or table defined twice, an inline table extended later, leading zeros, a bad
escape, an unclosed string or arrays and inline tables more than 250 deep is a `SyntaxError` with
its line. `utf16.encode(text, {
littleEndian = true, bom = false })` and `utf16.decode(bytes, littleEndian = true)` (a byte
order mark decides; unpaired surrogates and an odd last byte decode as U+FFFD).

### `std/streams`
WHATWG Streams with chunk-counting queues, globals as on the Web (`std/streams` exports them
too, with `textEncoderStream()` and `textDecoderStream()`): `ReadableStream<T>`, `WritableStream<T>`,
`TransformStream<I, O>`, their default controllers, `ReadableStreamDefaultReader<T>`
(`read(): Promise<ReadResult<T>, Error>` with `{ done, value }`, `cancel`, `closed`,
`releaseLock`) and `WritableStreamDefaultWriter<T>` (`write`, `close`, `abort`, `ready`,
`desiredSize`, `closed`, `releaseLock`).
```ts
import { ReadableStream, TransformStream, WritableStream } from "std/streams"

const upper = new TransformStream<string, string>({ transform: (s, c) => c.enqueue(s.toUpperCase()) })
const sink = new WritableStream<string>({ write: (chunk, c) => println(chunk) })
await ReadableStream.from(["a", "b"]).pipeThrough(upper).pipeTo(sink)
for await (const chunk of conn.readable) handle(chunk)   // without a reader
```
Sources, sinks and transformers are structs of callbacks (`UnderlyingSource<T>`: `start`,
`pull`, `cancel`; `UnderlyingSink<T>`: `start`, `write`, `close`, `abort`; `Transformer<I, O>`:
`start`, `transform`, `flush`). Callbacks finish when they return; work that finishes later is
given as a promise through `pullAsync`, `writeAsync`, `closeAsync` and `transformAsync` (which
predate async lambdas). Strategies are `{ highWaterMark, size }` (`QueuingStrategy<T>`: the
mark, default 1, a transform's readable side 0, counts `size(chunk)`, default 1 per chunk; #63),
`CountQueuingStrategy` or `ByteLengthQueuingStrategy` (byte lengths of `Uint8Array`,
`ArrayBuffer`, `DataView` or UTF-8 strings). `for await` holds a stream's lock as a reader does
(#63; a locked stream's first step rejects with a `TypeError`): at the end it's released, and a loop that leaves early (`break`,
`return`, a throw) releases it and cancels the stream, unless iterated through
`values({ preventCancel: true })`. A `for await` over any `AsyncIterator` tells it about an
early exit (`__return()`, JavaScript's `return()`): a generator then finishes at its paused `yield`, running its
`finally` blocks and `using` disposals, and the loop waits for that. **Byte
streams** (#63): `new ReadableStream<Uint8Array>({ type: "bytes", start, pull, pullAsync,
cancel, autoAllocateChunkSize })` with a `ReadableByteStreamController` (`enqueue(bytes)`,
`close`, `error`, `desiredSize` in bytes, a mark of 0 by default, and `byobRequest`: the view a
waiting read wants filled, answered by `respond(n)` or `respondWithNewView(view)`), read by
default readers or `getReader({ mode: "byob" })`'s `ReadableStreamBYOBReader`:
`read(view, { min })` fills the caller's buffer (copying from what's queued first, else straight
from the source through `byobRequest`) and resolves with the filled part; `done` at the end. An
object literal argument picks the overload whose struct it fits (its keys are fields, required
fields are given, literal-typed fields such as `type: "bytes"` match), so the byte source and
the plain one are told apart. `pipeTo(dest, { preventClose, preventAbort, preventCancel, signal })` writes each chunk
after the last one was taken (an aborted `signal` stops it: the source is cancelled and the
destination errored unless prevented, and the pipe rejects with the signal's `AbortError`; #63); `pipeThrough(t)` returns `t.readable`. `ReadableStream.from(items)`
streams an array, an `Iterator<T>` or an `AsyncIterator<T, E>` (a generator's, read as it's
pulled; an async one's error errors the stream, #63); `tee()` gives two streams that each get every chunk (the source is locked;
an error fails both, and cancelling both cancels it). `textEncoderStream()` and `textDecoderStream()` are transform streams from
strings to UTF-8 bytes and back. `std/net`'s `Conn` and `std/process`'s `Reader`/`Writer` have
`readable`/`writable` streams of `Uint8Array` (closing a connection's writable finishes writing;
once both directions are finished the connection closes itself).

`ByteStream` is the interface protocol code takes for bytes in and out, whatever carries them:
`read(): Promise<Uint8Array?, Error>` (`null` at the end), `write(bytes): Promise<void, Error>`
and `close()`. `std/net` has `TcpStream` and `UdpStream`, `std/fs` `FileStream(path, chunkSize =
65536)` (a recording to replay: writes are discarded), and `bytePipe()` gives two connected
in-memory ends (`PipeEnd`; writes are copied; closing either ends both directions once what was
sent is read). `Channel<T>` is an unbounded async queue: `send(v): bool` (false once closed),
`receive(): Promise<T?>` (`null` once closed and empty), `close()`, `size`, `for await`.
Length-prefixed framing: `encodeFrame(message, options?)` puts a u32 big-endian length in front;
`FrameReader(options?)` takes chunks (`push`) and gives whole messages (`next(): Uint8Array?`,
`pending`), checking a length against the limit before buffering it; `frames(stream, options?)`
is an async iterator over a `ByteStream`'s messages. `FrameOptions { maxBytes = 16 MiB,
allowEmpty = false }`; failures are `FrameError` with `kind` `"Empty"`, `"TooLarge"`,
`"Truncated"` or `"Failed"` (after an error the reader is unusable). Decision 345.

## 13.6 HTTP
### `URL` and `URLSearchParams`
Globals, as WHATWG URL: `new URL(input, base?)` (throws `TypeError: Invalid URL: …`),
`URL.parse` (`null` instead), `URL.canParse`; `href`, `protocol`, `username`, `password`, `host`,
`hostname`, `port` (`""` for the scheme's default), `pathname`, `search`, `hash`, `origin`,
`searchParams` (changing it changes the URL), `toString()`, `toJSON()`. Special schemes (http,
https, ws, wss, ftp, file) get an authority, dot-segment removal and default ports; others an
opaque path. `pathname`, `search`, `hash`, `host` and `protocol` can be set (#66): the part is
replaced and the URL parsed again (`searchParams` follows); what the URL Standard rejects (a path
of an opaque URL, a host where there's none, a scheme between special and other) is ignored;
`username`, `password`, `hostname` and `port` are plain fields; `href` has no setter (make a new
`URL`). A special scheme's host goes through IDNA (#66), as the URL Standard's "domain to
ASCII": UTS #46 on Unicode 16.0, non-transitional (`straße.de` is `xn--strae-oqa.de`), with
CheckBidi and CheckJoiners and without the hyphen, STD3 and DNS length checks, so
`new URL("https://münchen.de/").hostname` is `xn--mnchen-3ya.de` and an invalid name throws a
`TypeError`; it agrees with every case of Unicode's IdnaTestV2 under those options (Node's
own URL parser is laxer on some: `xn--a.com`, bidi rules for leading hyphens). Its tables
(`stdlib/core/data/idna.txt`, 109 KB from `scripts/gen-idna.py`: the mapping table, NFC data,
bidi classes and joining types) are only in programs that parse a non-ASCII host or an
`xn--` label (Unicode License v3, in the notices file). Other schemes' hosts stay opaque,
percent-encoded. Not covered yet: IPv4 number forms.
`URLSearchParams(init: string | [string, string][] | Map<string, string>)` (a record, `{ a: "1" }`, too: #384) has `append`, `delete`, `get`,
`getAll`, `has`, `set`, `sort`, `size`, `keys`, `entries`, `for…of` and `toString()`
(`application/x-www-form-urlencoded`).

### `fetch`, `Headers`, `Request`, `Response`
Globals, as WHATWG Fetch. `fetch(input: string | URL | Request, init = {}): Promise<Response,
Error>` speaks HTTP/1.1 and keeps connections alive (#138): an origin's idle connections (up to 6,
for 4 s; they don't keep the program running) carry its later requests, unless either side sends
`Connection: close` or the body's end was only the connection's; a kept connection the server closed
meanwhile is replaced once, without failing the request. It follows up to 20 redirects (`redirect: "follow"`,
or `"manual"`, `"error"`; 303, and 301/302 after a POST, become a GET) and rejects with a
`TypeError` on network failures (`fetch failed: connection refused: 127.0.0.1:9`, with the
`NetError` as `cause`), never for HTTP error statuses. `https:` uses TLS (1.2 and 1.3, Mbed
TLS) and checks the server's certificate and name against the system's roots (`SSL_CERT_FILE`/
`SSL_CERT_DIR`, else the usual bundles such as `/etc/ssl/cert.pem`; on Windows the ROOT store;
on macOS the bundle and the Keychain's roots: its anchors and the certificates with trust
settings in the admin and user domains, where corporate and custom roots go; `PIKOC_TLS_DEBUG=1`
prints where they came from, #137); a failure is a `NetError`
of kind `TlsError` (`TLS: certificate verification failed: …`). Connections offer HTTP/1.1
by ALPN (#68). `RequestInit` is `{ method,
headers, body, redirect, signal, caCerts, clientCert, clientKey, timeout, connectTimeout,
maxBodyBytes }` (and a
`Request` keeps them). `signal`, an `AbortSignal` as on the Web, cancels the fetch: it rejects
with the signal's `AbortError` and closes the connection. The others are pikoc extensions:
`caCerts`, extra PEM certificates to trust; `clientCert` and `clientKey`, a PEM certificate
chain and private key for servers that ask for one (mutual TLS, #68; also `WebSocketOptions`
for `wss:`; one without the other is a `TypeError`); `timeout`, milliseconds for the whole fetch,
redirects and body included, and `connectTimeout`, for making each connection, TLS handshake
included, both rejecting with an `AbortError` whose `cause` says what timed out;
`maxBodyBytes`, the largest response body, rejecting with a `TypeError` before reading one whose
`content-length` is larger and as soon as a chunked or unsized body passes it (#136). The
response body streams (#66): `fetch` resolves once the head is in, the body is read from the
connection as `body`, `text()` and the like read it, and the connection goes back to the
keep-alive pool when it's been read to its end (a cancelled or failed body closes it). A body
nobody reads (only `status` looked at) closes its connection once its stream is collected, so
such responses don't pile up open sockets (not in the interpreter, which never collects the
stream's cycle); reading or `cancel()`ing the body frees it at once. `ResponseInit` `{ status,
statusText, headers }`; a body (`BodyInit`) is a `string` (`text/plain;charset=UTF-8`), a
`Uint8Array`, a `ReadableStream<Uint8Array>` (sent chunked), `URLSearchParams` (form
encoded) or `FormData` (`multipart/form-data` with a random boundary; #66). Bodies have `body` (a
stream), `bodyUsed`, `bytes()`, `arrayBuffer()`, `text()`, `json<T>()` (as `JSON.parse<T>`) and
`formData()` (a multipart or form-encoded body: text fields as `string`s, file fields as
`File`s), each readable once; `clone()` on a `Request` or `Response`
copies it before then (a streamed body is split with `tee`), and throws a `TypeError` after.
`FormData` (Web shape: `append(name, value)` with a string, or a `Blob` and a file name,
`set`, `get`, `getAll`, `has`, `delete`, `keys`, `values`, `entries`, iteration) holds
`FormDataEntryValue = string | File`; `File` is a `Blob` with `name` and `lastModified`
(`new File(parts, name, { type, lastModified })`). Names and file names are sent with `"`, CR
and LF percent-encoded and text values with CR LF line breaks, as browsers send them.
`Response.json<T>(data, init)` (`data` may be an object literal: an anonymous object, #53) and
`Response.redirect(url, status = 302)` build responses; `ok`, `status`, `statusText`, `url`,
`redirected`. Header fields are a `HeadersInit = [string, string][] | Map<string, string> |
Headers`, so a map literal works where they're expected, as in JS: `fetch(url, { headers: {
"Content-Type": "application/json" } })` (`RequestInit.headers`, `ResponseInit.headers`,
`new Headers(init)`). `Headers` keeps names lowercase; `get` joins
repeated values with `, ` (`getSetCookie()` keeps cookies apart); iteration is sorted by name.
Received bodies stream as they're read (#66), on both sides: a handler runs once the request's
head is in, and what it leaves of the body is read past afterwards (a handler still holding a
reader of it closes the connection instead).

### `std/http`
```ts
import { serve } from "std/http"

async function handle(req: Request): Promise<Response> {
  new Response(`hello ${new URL(req.url).pathname}`)
}
const server = await serve({ port: 8080 }, handle)   // ServeOptions { port = 8000, hostname = "127.0.0.1" }
await server.shutdown()                             // stop accepting, close idle connections
await server.finished
```
`serve(options, handler: (req: Request) => Promise<Response, Error>): Promise<HttpServer,
NetError>` resolves once it listens (`server.addr`). Connections stay open between requests
(HTTP/1.1 keep-alive) unless either side sends `Connection: close`; a handler that throws gets
a `500` response, a malformed request a `400`. Responses with a known length get
`content-length`, stream bodies `transfer-encoding: chunked`; `HEAD` responses carry headers
only. With `cert` and `key` (PEM texts, as in Deno: `serve({ port: 8443, cert, key }, handle)`)
it serves HTTPS; a client that fails the handshake is disconnected, as is one that hasn't
finished it within `handshakeTimeout` (milliseconds, 10 000 by default; #68). With
`clientCaCerts` (PEM), every client must present a certificate chaining to them (mutual TLS,
#68); the server selects HTTP/1.1 by ALPN.

### `Event`, `EventTarget`, `Blob`
Core globals, as on the Web (#67). An `Event` has a `type` and, once dispatched, a `target`.
An `EventTarget` keeps listeners per type: `addEventListener(type, listener, once = false)` or with JavaScript's options object `{ once, signal, capture, passive }` (#384: an abort of `signal` removes the listener, an already aborted one adds nothing; `capture` and `passive` are accepted)
(the same function added twice runs once), `removeEventListener(type, listener)` (the same
function), `dispatchEvent(e)` (in the order added). `WebSocket` and `AbortSignal` are
`EventTarget`s; as in browsers, an `"abort"` listener added after the signal aborted never runs
(check `signal.aborted`). A `Blob` is immutable bytes with a media `type`: `new Blob(parts, type)`
(parts: strings as UTF-8, a `BufferSource` — an `ArrayBuffer`, a typed array or a `DataView` —
or blobs), `size`, `text()`, `bytes()`, `arrayBuffer()`, `slice(start, end, type)`,
`stream()`.

### `WebSocket`
A global, as WHATWG WebSockets (RFC 6455): `new WebSocket(url, protocols = [], options = {})`
(`ws:` or `wss:`; `options.caCerts`, a pikoc extension, as for `fetch`; `options.maxMessageBytes`,
the largest message to receive, a bigger one failing the connection with 1009 before it's read,
#67, also for `upgradeWebSocket(req, protocol, options)`) connects in the background. `readyState` (`CONNECTING`
0, `OPEN` 1, `CLOSING` 2, `CLOSED` 3), `protocol`, `url`, `bufferedAmount` (the bytes of sent
messages not written yet, #67); callbacks `onopen(Event)`,
`onmessage(MessageEvent)` (`data: string | ArrayBuffer | Blob`, as in browsers: text, or
binary as a `Blob`, or an `ArrayBuffer` when `binaryType` is `"arraybuffer"`, #67; fragments are
joined), `send(string | BufferSource | Blob)`,
`onerror(Event)` and `onclose(CloseEvent)` (`code`, `reason`, `wasClean`; 1006 when the
connection was lost). A `WebSocket` is an `EventTarget` (#67): `addEventListener("message",
(e) => …)` gets a `MessageEvent`, `"close"` a `CloseEvent`, `"open"`/`"error"` an `Event`
(each after its `on*` property; `once: true`; `removeEventListener` by the same function).
`send(data: string | Uint8Array | Blob)` (throws `InvalidStateError` while connecting, declared:
an `on…` handler or event listener may throw, and what escapes one is reported on stderr with its
stack while the program carries on, as in browsers; decision 397) and
`close(code = 1000, reason = "")` (codes 1000 or 3000–4999, reason ≤ 123 bytes). Pings are
answered; client frames are masked with random keys. On the server:
```ts
import { serve, upgradeWebSocket } from "std/http"

async function handle(req: Request): Promise<Response> throws TypeError {
  const { socket, response } = upgradeWebSocket(req)   // throws TypeError if not an upgrade
  socket.onmessage = (e) => socket.send(e.data)
  response                                            // 101 Switching Protocols
}
```
`upgradeWebSocket(req, protocol = "")` checks `upgrade: websocket` and the key, and returns
`{ socket, response }`; once `serve` has sent the 101 response, the connection belongs to the
socket (`onopen` runs then). Messages are compressed with permessage-deflate (RFC 7692, #67)
when both sides agree, as browsers do: a client offers it, a server accepts an offer it can take,
and `extensions` says what was agreed (`""` for none; `options.compress: false`, a pikoc
extension, turns it off). Each message is compressed on its own (`server_no_context_takeover`;
messages under 32 bytes aren't); a decompressed message bigger than `maxMessageBytes` fails
with 1009. The browser build (WasmGC) neither offers nor accepts it.

## 13.7 Regular expressions
`RegExp` (a global, also exported by `std/regex`) has ECMAScript syntax and semantics:
alternation, greedy and lazy quantifiers (`*`, `+`, `?`, `{n}`, `{n,}`, `{n,m}`, each with `?`),
groups (capturing, `(?:…)`, named `(?<name>…)`), backreferences (`\1`, `\k<name>`), lookahead
and lookbehind (`(?=…)`, `(?!…)`, `(?<=…)`, `(?<!…)`), classes (`[a-z]`, `[^…]`, `\d \w \s \D \W
\S`, `.`), anchors (`^ $ \b \B`) and escapes (`\n \t \xHH \uHHHH \u{H…} \cX`). Captures inside a
repeated group are reset at each repetition and an iteration that matches nothing ends the
loop, as in JavaScript. The matcher backtracks; a match that resumes over 100 000 paths (plus
100 per code point of the input) at one start position throws a `RangeError` (unchecked), naming catastrophic backtracking
(#62: nested quantifiers such as `(a+)+` on a near miss), instead of running for hours. Groups and
classes nested more than 250 deep are a `SyntaxError`. Flags: `g` (global), `i` (case-insensitive), `m`
(`^`/`$` at line ends), `s` (`.` matches line ends), `y` (sticky), `u`, `v`, `d` (match indices).
With `u` or `v` (#62): Unicode property escapes `\p{…}`/`\P{…}` (Unicode 16.0: a General_Category
value, short or long (`\p{L}`, `\p{Lu}`, `\p{Letter}`, `\p{gc=Lu}`), a binary property
(`\p{Alphabetic}`, `\p{Emoji}`, `\p{White_Space}`, `\p{ASCII}`, `\p{Any}`, …), `\p{Script=Greek}` /
`\p{sc=Grek}` and `\p{Script_Extensions=…}`/`scx`; names exactly as ECMAScript spells them), and
`i` matches by simple case folding (Unicode's CaseFolding.txt, statuses C and S: what JavaScript
does; `ß` doesn't match `ss`). Without them, `i` compares single-code-point lowercase forms. `v`
adds class set expressions: `[\p{L}--[a-z]]` (subtraction), `[\p{L}&&\p{ASCII}]`
(intersection), nested classes and `\q{abc|d}` strings (alternatives matched longest first; a
negated class can't have them). The Unicode tables (`stdlib/core/data/unicode.txt`, generated by
`scripts/gen-unicode.py` and embedded in the compiler; core code reads such files with
`comptime.readFile("<core>/data/…")`) are only in programs that use them. A pattern compiles once per
flags: a literal evaluated again, or `new RegExp` with the same pattern, reuses the compiled
program (up to 256 of them). There are no `Symbol.replace`-style protocols (pikoc has no symbols):
`replace` takes a string or a function.
Matching is by code point, as if `u` were always on (`.` is one character), and indices count
code points, as pikoc strings do.

A regex literal (`/\d+/g`) is checked at compile time (E0010, with JavaScript's message:
`Invalid regular expression: /(abc/: Unterminated group`) and can't fail at runtime;
`new RegExp(pattern, flags = "")` throws a `SyntaxError` instead; `new RegExp(re)` copies a
`RegExp` (its own `lastIndex`) and `new RegExp(re, flags)` recompiles its pattern with other flags. A `RegExp` has `source`,
`flags`, `global`, `ignoreCase`, `multiline`, `dotAll`, `unicode`, `sticky`, `hasIndices`,
`lastIndex`, `exec(s): RegExpMatch?` (from `lastIndex` with `g`/`y`, which it updates), `test(s)`
and `toString()`. A `RegExpMatch` is array-like: `m[0]` is the match, `m[i]` group `i` (`string?`:
`null` when the group didn't take part), `length`, `index`, `input`, `groups` (named groups:
`Map<string, string?>?`), `indices` (with `d`, #62: a `RegExpIndices`, `[start, end]` in code
points per element, `null` for a group that didn't take part, and `indices.groups` by name;
`null` without `d`), `toArray()`, `for…of`.

String methods take a `string` or a `RegExp`: `replace(search, replacement)` (the first
occurrence; every match with `g`), `replaceAll(search, replacement)` (a `RegExp` must have `g`,
or it throws a `TypeError`, which the `RegExp` overload declares), `split(separator, limit = -1)` (a regex's groups are spliced in), and only a
`RegExp`: `match(re)` (`exec`'s match without `g`; with `g`, every match's text as the elements
and `index` -1), `matchAll(re): Iterator<RegExpMatch>` (#383: `re` must have `g`, or it throws a
`TypeError`, as in JavaScript), `search(re): int`. A replacement is a string with
`$&`, `$1`…`$99`, `$<name>`, `` $` ``, `$'` and `$$`, a function `(m: RegExpMatch) => string`, or
JavaScript's `(match: string, p1: string, …) => string` (up to 8 groups, `""` for one that didn't
take part; #383). `groups` is a record, so `m.groups?.year` reads a named group (§2.3).

## 13.8 Time
`std/time` follows Temporal. Instants are whole seconds and nanoseconds, so they span Temporal's
range, 100 000 000 days either side of 1970 (#61; `epochNanoseconds` panics beyond 1678–2262,
where an `int` can't hold it); durations' exact parts are `int` nanoseconds (about 292 years, and
`Instant.since` beyond that gives 24-hour days and the rest):

- `Duration` (#61): calendar `years`, `months`, `weeks`, `days` and an exact part
  (`nanoseconds`), all one sign (`ofSeconds(n)`, `ofMilliseconds(n)`, …, `ofDays(n)` as calendar
  days, `of({ years: 1, hours: 2 })`, `parse("P1Y2M10DT2H30M")`; a fraction only on the last time
  unit), with `plus`, `minus` (exact durations add exactly, days as 24 hours; with years, months
  or weeks field by field), `times`, `dividedBy`, `negated`, `abs`, `sign`, `equals` (field by
  field: `P1D` isn't `PT24H`), `compare` (years, then months, then the rest with 24-hour days),
  `toParts()`, `totalSeconds()`… (days as 24 hours; years and months panic: they have no fixed
  length) and ISO 8601 `toString()` (`P1Y2M3W4DT5H6M7.5S`; the exact part in hours at most:
  `PT36H`). Adding one to an `Instant` counts days as 24 hours (and panics on years or months);
  to a `DateTime` its calendar fields move the wall clock as `DurationParts` do.
- `Instant`: a point on the UTC time line (`now()`, `fromEpochMilliseconds(ms)`,
  `parse("2024-03-10T12:30:00Z")`, which needs `Z` or an offset), with `plus`/`minus` a
  `Duration`, `since`/`until`, comparisons, `inZone(zone)` and `toString()` in UTC.
- `Duration` and `Instant` have `round(smallestUnit, roundingMode = "halfExpand", increment = 1)`
  (#61): to a multiple of `increment` units from nanosecond to hour, with Temporal's nine rounding
  modes; a `RangeError` for another unit or mode.
- `TimeZone`: `utc()`, `local()` (`TZ`, else the system's zone: Windows' setting mapped to
  its IANA id, else `/etc/localtime`), `of(id)` for IANA ids (`Europe/Berlin`, from the
  system's tz database: `/usr/share/zoneinfo` or `TZDIR`; programs for targets without one,
  Windows, carry a bundled copy of the IANA database, 220 KB; each file's POSIX rule applies
  beyond its last transition) and offsets (`+05:30`), `fixed(seconds)`; it
  gives the offset, abbreviation and DST flag at an instant. An unknown id throws `RangeError`.
  `equals` compares ids, as Temporal does: `fixed(0)` (id `+00:00`) isn't `utc()` (id `UTC`),
  though their offsets agree; so `DateTime.equals` needs the same instant and the same zone id
  (`compare`, `isBefore` and `isAfter` look at instants only). Decision 320.
- `DateTime`: an instant in a zone with its ISO calendar fields (`year`, `month` 1–12, `day`,
  `hour`, …, `dayOfWeek` 1 = Monday, `dayOfYear`, `weekOfYear`, `offset`).
  `DateTime.of(y, m, d, h, mi, s, ns, zone, disambiguation)` resolves wall-clock times that a
  zone skips or repeats like Temporal (`"compatible"`: later in a gap, earlier in an overlap;
  `"earlier"`, `"later"`). `plus`/`minus` take a `Duration` (exact) or `DurationParts`
  (`{ months: 1, days: 2, hours: 3 }`: years and months keep the day, clamped to the month's
  end; days keep the wall-clock time; smaller units are exact). Also `with({ day: 1 })`,
  `withZone`, `startOfDay`, `parse` (`…+01:00[Europe/Berlin]`; a mismatched offset throws, but
  `…Z[Europe/Berlin]` is that instant in the zone),
  `toString()` (with `[zone]`), `toIsoString()` and `format(pattern)` (`yyyy-MM-dd HH:mm:ss`,
  `EEE`, `MMMM`, `a`, `XXX`, `z`, `VV`, `'quoted'`; see the doc comment). `since`/`until` are
  exact by default; with `{ largestUnit: "day" }` or larger they count calendar units on the wall
  clock and then the exact rest (`P1D` across a 23-hour DST day), as Temporal does.
  `toPlainDate()`, `toPlainTime()`, `toPlainDateTime()` drop the zone.
- Plain types without a zone (#61): `PlainDate` (`of(2024, 1, 31)`, `parse`, `today(zone)`,
  `plus`/`minus` with the same calendar rules, `with` clamping the day, `dayOfWeek`,
  `weekOfYear`, …, `toPlainDateTime(time)`, `inZone(zone, time)`), `PlainTime` (`of(9, 30)`,
  arithmetic wrapping at midnight, `round`), `PlainDateTime` (both; `inZone(zone,
  disambiguation)`), `PlainYearMonth` (`2024-05`: years and months only) and `PlainMonthDay`
  (`--12-24`; February 29th is the 28th in other years). Each has `compare` (not
  `PlainMonthDay`), `equals`, `toString()` in ISO 8601 and `format(pattern)` with the letters it
  has fields for (another panics). `since`/`until(other, options)` take `DifferenceOptions`
  (`largestUnit`, `smallestUnit`, `roundingMode` (default `"trunc"`), `roundingIncrement`):
  Temporal's ISO date difference (Jan 31 plus a month is Feb 29, but Jan 31 until Feb 29 is
  `P29D`; Feb 29 until Feb 28 next year is `P11M30D`), time borrowing from days, and rounding
  for time units (larger ones only truncate); bad options panic. `a.since(b)` is `a.until(b)`
  negated, with the rounding modes mirrored, so it counts months from `a` back and can differ from
  `b.until(a)` (decision 417).
- Calendars: ISO 8601 only. `[u-ca=iso8601]` annotations are accepted, other calendars are a
  `RangeError`. Plain types reject a UTC designator (`Z`) and ignore offsets and zones in what
  they parse. No leap seconds (as in Temporal and POSIX time): `:60` doesn't parse.

Locale formats (#61) follow JavaScript's `Intl.DateTimeFormat` over CLDR 48 data for ten
locales: en (en-US), en-GB (also en-IE, -AU, -NZ, -IN, -ZA, -SG, -MT), de, fr, es, it, pl, pt
(pt-BR), nl and ja. Another locale uses en-US; `pl_PL.UTF-8`-style tags are canonicalized; the
default is the environment's (`LC_ALL`, `LC_TIME`, `LANG`), else en-US. `std/intl`'s
`DateTimeFormat(locales, options)` has `format(d)` (a `Date`, `Instant`, `DateTime` in its own
zone, or a plain value's fields), `formatToParts(d)` (typed pieces: `year`, `month`, `literal`,
…; #385), `resolvedOptions()` and `supportedLocalesOf`; `import * as Intl
from "std/intl"` reads as JavaScript. `NumberFormat(locales, options)` (#385) is JavaScript's
`Intl.NumberFormat` for the same locales over CLDR 48 number data (`<core>/data/numfmt.txt`,
`scripts/gen-numfmt.py`): `style` `decimal`/`percent`/`currency` (`currency`, `currencyDisplay`
`symbol`/`narrowSymbol`/`code`), `minimum`/`maximumFractionDigits`, `minimumIntegerDigits`,
`useGrouping`, `notation: "compact"` (short forms), `signDisplay`; `format(x)` and
`formatToParts(x)`, rounding the shortest decimal digits half away from zero as ICU does (all of
5 900 combinations of locale, options and value agree with Node 26). Numbers have
`toLocaleString(locales?, options?)` over it. Not there: `unit` style, `currencyDisplay: "name"`
(the code is shown), long compact forms and scientific notation. `Date` has `toLocaleString`, `toLocaleDateString` and
`toLocaleTimeString`, and the `std/time` types have `toLocaleString`. The options are
JavaScript's `DateTimeFormatOptions` (`dateStyle`/`timeStyle`, or `weekday`, `era`, `year`,
`month`, `day`, `hour`, `minute`, `second`, `fractionalSecondDigits`, with `hour12`/`hourCycle`,
`timeZone` and `timeZoneName` `short`/`long`/`shortOffset`/`longOffset`), with its default
rules (ToDateTimeOptions). A pattern comes from the locale's styles or from its skeletons, as
ICU's pattern generator picks them, and output matches V8's for these locales (checked against
Node 26 / ICU 78 on 6 670 combinations of locale, options, zone and date), V8's plain spaces
included. Zone names come from CLDR's metazones (`CET`, `Central European Standard Time`,
`Mitteleuropäische Normalzeit`) with the GMT form otherwise (`GMT+1`, `UTC−4` in French). The
Gregorian calendar and Latin digits only; no `formatToParts`, `formatRange`, `dayPeriod` or
number formats. The data (110 KB, `stdlib/core/data/intl.txt`, Unicode License v3: listed in the notices file of a program
that has it) is paid for only by programs that format for a locale.

The `Date` global is JavaScript's: a `number` of milliseconds (`NaN` when invalid) seen in
local time or UTC, with the same constructor forms, getters, setters, `Date.UTC`, `Date.parse`
(ISO 8601 and the `toString`/`toUTCString` forms) and string forms, except that `toString`
shows the zone's abbreviation (`GMT+0100 (CET)`) and `toISOString` of an invalid date throws a
`RangeError` (unchecked).
`performance.now()` is milliseconds since the program started (`performance.timeOrigin()` when
it did, since 1970).

## 13.9 Math
`Math` (a global) is JavaScript's on `number`s: the constants (`PI`, `E`, …), `abs`, `sign`,
`floor`, `ceil`, `round` (half up, as in JavaScript), `trunc`, `fround`, `sqrt`, `cbrt`, `pow`,
`exp`, `expm1`, `log`, `log1p`, `log2`, `log10`, the trigonometric and hyperbolic functions,
`atan2`, `hypot(...)`, `min(...)`, `max(...)`, `clz32`, `imul` and `random()` (xoshiro128**
seeded from the system: not for cryptography). `abs`, `sign`, `min(first, ...rest)` and
`max(first, ...rest)` have integer overloads too, chosen for integer arguments (literals
included), which give an `int`. Library functions are the platform's libm in
both backends, except on Windows, whose programs carry musl's (the UCRT's differ from Linux's by
up to an ulp; decision 249).

`std/math` has `number` structs with operators (OpenGL conventions: right-handed, column-major
matrices acting on column vectors, so `a * b` applies `b` first): `Vec2`, `Vec3`, `Vec4` (`+ - *
/`, unary `-`, `[i]`, `dot`, `cross`, `length`, `normalize`, `distance`, `lerp`, `approxEquals`,
statics `of`, `zero`, `one`, `unitX`…), `Quat` (`fromAxisAngle`, `fromEuler`, `*`, `rotate(v)`,
`slerp`, `conjugate`, `inverse`, `toMat4`) and `Mat4` (`identity`, `fromRows`,
`fromColumnMajor`, `translation`, `scaling`, `rotation(axis, angle)`, `rotationX/Y/Z`,
`fromQuat`, `perspective`, `orthographic`, `lookAt`, `*` with a `Mat4` or `Vec4`,
`transformPoint`, `transformDirection`, `transpose`, `determinant`, `invert(): Mat4?`,
`toArray`) and `Mat3` (#60: 2D transforms on `Vec2` points and directions: `translation`,
`scaling`, `rotation(angle)`; `fromMat4`, `normalMatrix(m4)`, `*` with a `Mat3` or `Vec3`,
`transpose`, `determinant`, `invert(): Mat3?`). The same in `f32`: `Vec2f`, `Vec3f`, `Vec4f`,
`Mat3f`, `Mat4f` (shown in `f32`'s own shortest form; no `f32` quaternion: `Mat4f.rotation` is
direct). `BigInt` is an arbitrary-precision integer class (literals `10n`; multiplication
Karatsuba past 32 limbs, division Knuth's algorithm D) (`BigInt.of(n)`, `BigInt.parse(s,
radix)` throwing `SyntaxError`, `+ - * / %` truncating like JavaScript, `& | ^` and `not()` on two's complement values of any
width, `shiftLeft(n)`/`shiftRight(n)` (JavaScript's `<<`/`>>`, rounding down; #60), `pow`, `abs`,
`compareTo`, `equals`, `toInt`, `toNumber`, `toString()`, `toStringRadix(r)`). `Random` is a
seedable generator (`new Random(seed?)`: `float`, `int(lo, hi)` without bias, `bool(p)`,
`gaussian`, `pick`, `shuffle`, `nextU32`); a seed gives the same sequence on every target. Also
`clamp`, `lerp`, `degToRad`, `radToDeg`.

## 13.10 Collections
`std/collections` has `Deque<T>` (`pushBack`/`push`, `pushFront`/`unshift`, `popBack`/`pop`,
`popFront`/`shift` giving `T?`, `at(i)` with negative indices, `peekFront`, `peekBack`,
`length`, amortized O(1) at both ends), `PriorityQueue<T>` (a binary heap built with
`compare(a, b): int`, smallest first: `push`, `pop`, `peek`, `size`, `toSortedArray`, `for-of`
in priority order), `SortedMap<K extends Comparable<K>, V>` (`get`, `set`, `has`, `delete`,
`firstKey`, `lastKey`, `floorKey`, `ceilingKey`, `range(lo, hi)` for `lo <= k < hi`, `keys`,
`values`, `entries`, `for-of` in key order; an AVL tree, O(log n) per operation),
`SortedSet<T extends Comparable<T>>` (`add`, `has`, `delete`, `first`, `last`, `floor`,
`ceiling`, `range`, `values`, `for-of` in order), `MultiMap<K, V>` (`add(k, v)`, `get(k): V[]`,
`has`, `delete(k)` (all of `k`'s values), `size` (values), `keyCount`, `keys`, `entries`),
`LinkedList<T>` (`push`, `pop`, `unshift`, `shift`, `first`, `last`, `size`, `toArray`, `for-of`;
O(1) at both ends), `LruCache<K, V>(capacity)` (`get` and `set` count as uses, `peek` and `has`
don't; a new key past the capacity drops the least recently used entry; `delete`, `keys` most
recent first) and `BitSet` (`add`, `delete`, `has`, `set(i, on)`, `flip`, `size` (set bits),
`length`, `and`, `or`, `xor`, `andNot`, `equals`, `toArray`, `for-of` ascending). Iteration ends at the first
`null` (§5.7), so collections of nullable elements are walked through `toArray()`.

## 13.11 Formatting
`std/fmt` has `FormatSpec` (`parse(spec): FormatSpec?` for the §1.4 grammar, with `fill`,
`align`, `sign`, `alternate`, `zero`, `width`, `precision`, `kind` and `pad(text, numeric)`),
`formatInt(n, spec)`, `formatNumber(x, spec)` (floats through the compiler's formatting, so
rounding matches templates; precisions up to 20), `formatString(s, spec)`, `formatBool(b,
spec)`, `pad(text, width, align, fill)` and `groupDigits(text, separator = ",", size = 3)`. An
invalid spec panics. `DateTime` (`${dt:yyyy-MM-dd}` is its `format` pattern) and `std/math`'s
vectors, quaternions and `Mat4` (`${v:.2f}` per component or element) and `BigInt` (the integer
specs: `${b:#x}`, `${b:>30}`, …; #57) are `Formattable`. `wrap(text, width,
measure?)` wraps at spaces to `width` (measured by `measure`, by default code points): line
breaks and a line's leading spaces stay, the spaces at a break go, a longer word stays whole.

`std/text` has `editDistance(a, b)` (Damerau-Levenshtein, optimal string alignment, over code
points: for "did you mean" suggestions), `camelCase(s, separators = "-_ ")` (`pizza-type` →
`pizzaType`; letters other than the words' first are kept), `kebabCase(s)` and `snakeCase(s)`
(words split at `-`, `_`, whitespace and case changes, as in `HTTPServer` → `http-server`).
`std/term` has `stripAnsi(text)` (control sequences, operating-system commands and other escapes
removed) and `displayWidth(text)`: the terminal columns a line takes (no escapes, controls or
combining marks; 2 for East Asian wide characters and emoji). Decision 344.

## 13.12 Cryptography
Both the `crypto` global and `std/crypto` run on Mbed TLS (3.6 LTS, vendored in
`third_party/mbedtls`), natively and in the interpreter alike. The global follows Web Crypto:
`getRandomValues(u8)` (at most 65536 bytes), `randomUUID()` and `subtle`. `subtle` has
`digest`, `importKey`/`exportKey` (`"raw"`, `"pkcs8"`, `"spki"` and `"jwk"`, a `JsonWebKey`; #69),
`generateKey` (HMAC, AES-GCM, AES-CBC, AES-CTR, AES-KW; ECDSA P-256/P-384, ECDH
P-256/P-384/X25519, Ed25519 and RSASSA-PKCS1-v1_5/RSA-PSS/RSA-OAEP (`modulusLength` 1024 to
8192, `publicExponent`, `hash`) key pairs), `sign`/`verify` (HMAC; ECDSA with `r ‖ s` signatures;
Ed25519; RSASSA-PKCS1-v1_5 and RSA-PSS with `saltLength`), `encrypt`/`decrypt` (AES-GCM, 128-bit
tags; AES-CBC with `iv` and PKCS#7 padding, a wrong padding rejecting as `AuthenticationFailed`;
AES-CTR with `counter` and its `length` in bits; RSA-OAEP with `label`), `deriveBits` and
`deriveKey` (ECDH, HKDF, PBKDF2), and `wrapKey`/`unwrapKey` (any format; AES-KW, AES-GCM/CBC/CTR or
RSA-OAEP). RSA and the DER formats run on Mbed TLS; Ed25519 is the vendored ref10-derived
`third_party/ed25519` (Mbed TLS has no EdDSA); a JWK is written without its unset members. Algorithm
parameters are one struct, `Algorithm`, built from object literals (`{ name: "AES-GCM", iv }`).
Results are `Uint8Array`s, failures reject with `CryptoError` (`kind`: `InvalidArgument`,
`InvalidAccess`, `AuthenticationFailed`, `Internal`), and `CryptoKey` holds its bytes. A key's
`usages` are enforced (`sign`, `verify`, `encrypt`, `decrypt`, `deriveBits`, `deriveKey`,
`wrapKey`, `unwrapKey`; another use is
`InvalidAccess`), and a raw ECDSA/ECDH public key must be a point on its curve.

`std/crypto` is synchronous: `digest(alg, data)` and `hmac(alg, key, data)` (SHA-1, SHA-224,
SHA-256, SHA-384, SHA-512, SHA3-256/384/512; data as bytes or a UTF-8 string), streaming
hashes (`createHash(alg)`: `update(data)` any number of times, then `digest()` once; #69), `hkdf`, `pbkdf2`,
`Aead.aesGcm(key)` / `Aead.chacha20Poly1305(key)` with `seal(nonce, plaintext, aad)` (giving the
ciphertext then the tag) and `open` (which throws `CryptoError` when the data doesn't
authenticate), `EcKeyPair.generate(curve)` / `fromPrivateKey`, with `sign(hash, message)`
(deterministic ECDSA, RFC 6979) and `agree(peerPublic)` (ECDH), `ecdsaVerify`,
`timingSafeEqual` and `randomBytes`. Ed25519 and RSA are `crypto.subtle`'s only (above).
