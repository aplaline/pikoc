# 4. Statements & declarations

## 4.1 Bindings
```ts
const a = 1            // can't be reassigned
let b: i32 = 2         // can be reassigned
const { x, y, ...rest } = point
const [first, second] = pair
const { port = 8080, host = "localhost" } = opts     // defaults apply when the field is null
```
`...rest` in an object pattern binds the other fields (of a struct, or the non-private fields
of a class instance) as a new anonymous object (§2), a shallow copy as in JavaScript: `rest` above
is a `{ z: f64 }` when `point` is a `{ x, y, z }` (#53).

A `let` can be declared without a value (`let x: T`). It has to be assigned on every path to where
it's read, and to where a closure that reads it is made; anything else is a compile error (E0359).
A nullable one (`let x: T?`) starts as `null`. For a top-level `let` that functions use, the
functions check when they run, and panic if it has no value yet.

`var` is accepted as `let` (#390), without JavaScript's function scoping or hoisting: every binding is block-scoped. Using a binding before its
declaration is a compile error. Top-level function and type declarations are an exception: they
can be referenced from anywhere in the module. So a function can be called before a top-level
binding it uses has been declared; using the binding then panics ("`x` used before its
declaration ran"), as JavaScript throws a `ReferenceError` (#439).

## 4.2 Top-level code
A program's root module runs top to bottom. Top-level statements in imported modules run once,
in dependency order, before the importer's own code.

**Entry module.** The top-level code of the module passed to `pikoc run`/`pikoc build` behaves like the
body of `main()`. `let` is allowed there. Those bindings can't be exported, but every function in the entry file
(named `function`s included) can use them as closures, just as in a JS script.

**Library modules.** Every other module's bindings must be `const`. Module-level `let` is a compile error, because there is no
global mutable state; this fits the strictly isolated threads (§10). A `const` holding a mutable
object (e.g. `const cache = new Map()`) is per thread: every worker evaluates module
initializers in its own heap.

## 4.3 Loops
```ts
for (let i = 0; i < n; i++) { … }          // C-style
for (const item of items) { … }            // any Iterable
for (const i of 0..10) { … }               // exclusive range
for (const i of (0..100).step(5)) { … }
for (const [k, v] of map) { … }
while (cond) { … }
do { … } while (cond)

const found = loop {                       // infinite loop; `break value` yields its value
  const line = readLine() ?? break null
  if (line.startsWith("#")) break line
}
```
- `break` and `continue` apply to the innermost loop. **No labels.**
- Only `loop` can produce a value with `break value`. `for`, `while` and `do-while` have type `void`.
- `for (const k in o)` is `for (const k of Object.keys(o))` (#390): an object's public field names, a record's keys, an array's indices as strings.

## 4.4 Type declarations
```ts
type Id = i64 | string               // alias
type Meters = distinct f64           // new nominal type
struct Vec2 { x: f32; y: f32 }
enum Color { Red, Green, Blue }
class Point { … }
interface Shape { area(): f64 }
```
