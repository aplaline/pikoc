# 7. Errors

pikoc has two failure mechanisms:

| | Exceptions | Panics |
|---|---|---|
| For | expected failures (I/O, parsing, validation) | bugs (overflow, out-of-bounds, failed `assert`, `!` on null) |
| Declared | yes, `throws E` is **checked** | no |
| Caught by | `try`/`catch` | only at the top level or a thread boundary |
| Stack trace | always captured (except lightweight `Throwable`s) | always captured |

## 7.1 Error types
Two kinds of value can be thrown: subclasses of the built-in `Error` class (the default), and
**lightweight** structs/enums that `implement Throwable`.
```ts
class Error {
  constructor(public message: string, public cause: Error? = null) {}
  public get name(): string { … }    // the class's ("TypeError"), unless set: `e.name = "…"`
  public get stack(): string { … }   // "name: message", then "    at f" per frame
}

class IoError extends Error { constructor(public path: string, msg: string) { super(msg) } }   // a global; also has `kind` (§13.4)
class ParseError extends Error { constructor(public line: i32) { super(`parse error at ${line}`) } }
```
`throw` takes an `Error` subclass or a `Throwable`. An `Error` records where it was **made**, as
in JavaScript (decision 396, #364): its constructor keeps the return addresses, which are named
only when `stack` is read. `stack` is JavaScript's text, `name: message` and then a line
`    at f` per pikoc function, innermost first (`Class.method`, `<main>` for the top level; the
error's own constructors left out). Release builds give `app+0x…` offsets for `pikoc symbolize`
(below). Targets that can't walk their stack (musl, Windows, the browser, WasmGC) give only the
first line.

### Unchecked errors
A few library operations throw an error that **isn't declared** (decision 397, #363): JavaScript
throws there too, but the calls are so common that making every caller handle the error would
cost more than it saves. They're `JSON.stringify` of a cycle (`TypeError`), `toISOString` of an
invalid date and the typed-array constructors (`RangeError`), a regular expression's
backtracking limit (`RangeError`) or size (`SyntaxError`), a `WebSocket` close code or reason it
doesn't allow (`InvalidAccessError`, `SyntaxError`), and misusing a stream (`TypeError`: a second
reader, enqueuing after `close`, …). `catch (e: TypeError)` (or an untyped `catch`) catches them
like any error; uncaught, they end the program like any error. (The compiler finds the functions
that can raise one, through what they call, function values and overriding methods included, and
checks for it after calling them.) Bugs still
panic: an index out of bounds, overflow, `!` on `null`.

### Lightweight throwables
```ts
enum ParseFail implements Throwable { Eof, Unexpected(ch: char, at: int) }
function next(): Token throws ParseFail { … throw ParseFail.Eof }
```
`Throwable` requires only `message(): string`. Lightweight throwables are values, so there's no
allocation and no stack capture, which suits hot parsing loops and `--no-gc` code.

### Symbolization
Debug builds symbolize traces in-process. Release binaries print offsets into the executable
plus a build ID, and `pikoc symbolize trace.txt` resolves them from the separate debug file that
the release build produced next to the binary (`app.dbg` on Linux, `app.dSYM` on macOS; `.pdb`
on Windows is planned), checking the build ID:
```
stack trace (build 4c162639863f34213e87e7c053cfcff6; `pikoc symbolize` resolves it):
  0: app+0x1a560
  1: app+0x1ce18
```
becomes the debug build's trace with locations (inlined calls are frames too):
```
stack trace:
  0: inner at main.pi:1:34
  1: outer at main.pi:2:25
  2: <main> at main.pi:3:9
```
Decision 283.

## 7.2 Checked `throws`
A function that can throw must declare the errors it throws:
```ts
function readConfig(path: string): Config throws IoError | ParseError {
  const text = fs.readText(path)      // throws IoError
  parseConfig(text)                   // throws ParseError
}
```
- Calling a throwing function without handling or re-declaring every error type is a compile
  error.
- `throws A | B` is an error union. `throws Error` covers every subclass.
- A function with no `throws` clause can't throw.
- **Inference**: private (non-exported) functions and lambdas can leave out `throws`, and the
  compiler infers it. Exported functions must declare it.

### Throws polymorphism
A higher-order function is generic over what its callbacks throw, and the compiler infers this:
```ts
// declared in the stdlib:
map<U, E extends Error>(f: (x: T) => U throws E): U[] throws E

const nums = lines.map(l => parseInt(l))   // throws ParseError, so the call throws ParseError
const lens = lines.map(l => l.length)      // E = never, so the call can't throw
```
Inside such a function, an `E extends Error` it throws is covered by declaring `throws Error`.

## 7.3 `try` / `catch` / `finally`
`try` is an expression. Its value comes from the `try` block, or from whichever `catch` ran.
```ts
const port = try parsePort(s) catch (e: ParseError) 8080

const config = try {
  readConfig(path)
} catch (e: IoError) {
  println(`cannot read ${e.path}`)
  Config.default()
} catch (e: ParseError) {
  throw new ConfigError("bad config", cause: e)
} finally {
  log.flush()
}
```
- `catch (e: T)` clauses are typed and tried in order. A clause can also use a pattern:
  `catch (e: IoError { path })`.
- Catching narrows the error union. Uncaught types propagate and must be declared by the
  enclosing function.
- `catch (e)` without a type means `catch (e: Error)`: it doesn't catch lightweight throwables
  (§7.1), which are for control flow and must be caught by their own type. `catch (_)`, `try?`
  and `try!` catch everything (decisions 203, 312).
- `finally` always runs, and its value is ignored.
- An exception that escapes the top level prints `uncaught <Class>: <message>` to stderr, then
  an `Error`'s frames as in `stack` (as Node prints an uncaught error's stack; #364), and ends
  the program with exit code 1 (decision 197). A worker's parent gets only the first line. That includes a throwable that isn't an
  `Error`: it passes through every untyped `catch (e)` on its way.

### `try?` and `try!`
```ts
const port = try? parsePort(s)          // port: u16?  (any error becomes null)
const n = try! parseInt("42")           // a thrown error becomes a panic: use when failure is a bug
```

## 7.4 Async
```ts
async function fetchUser(id: i64): Promise<User> throws HttpError { … }
const u = await fetchUser(1)       // rethrows HttpError (checked)
```
The checker tracks the `throws` set together with the `Promise`: the function above returns a
`Promise<User, HttpError>`. `await` rethrows it, so the caller has to handle it or declare it.

## 7.5 Panics
A panic means a bug. Overflow, out-of-bounds indexing, division by zero, `x!` on null, failed
`assert`, out-of-range `as`, and an explicit `panic("msg")` all panic. Panics:
- unwind the current thread and run `finally` blocks;
- can't be caught by `catch`, nor stopped by a `finally` that leaves with `return`, `break`,
  `continue` or `throw`: the panic goes on once it has run;
- terminate the process when they happen on the main thread, printing the message and the stack trace;
- in a worker, surface to the parent as a `WorkerPanicked` event/error (§10).

The `at` line is where the panic happened. For a panic inside the core library or a `std/`
module, it's where the program's own code called into it (as Rust's `#[track_caller]`;
decision 322): `new Float64Array(-1)` reports the line of that `new`, not the library's check.
A module of the program reports its own file. (The WasmGC backend names only the entry file.)

The report on the main thread (decision 199):
```
panic: index out of bounds
  at src/main.pi:3:3
stack trace:
  0: inner
  1: outer
  2: <main>
```
