# Coming from TypeScript

pikoc reads like TypeScript and runs JavaScript's library: arrays, `Map`/`Set`, strings, `JSON`,
`RegExp`, promises, `fetch`, streams, `console`. Most TypeScript code ports by adding types where
pikoc can't infer them. This page lists what's **deliberately different**, and the pikoc way to
write each thing. The [tour](TOUR.md) covers the language, and the [spec](spec/) has the details.

## What works as in TypeScript

These have JavaScript's semantics, so ported code keeps its meaning:

- `Number(x)`, `String(x)`, `Boolean(x)`, `parseFloat`, `isNaN`, `isFinite`, the `Number`
  statics, and `toFixed`, `toPrecision`, `toExponential` and `toString(radix)` on numbers. Rounding
  is done on the exact binary value, as JavaScript does.
- Array callbacks get `(x, i, xs)`, and a function taking fewer parameters fits where more are
  passed. All of `Array.prototype` is available, along with `Array.from`, `Array.of` and
  `Array.isArray`.
- `Map`/`Set` iterators are live, and `new Map(entries)` and `new Set(iterable)` work.
  `Object.keys/values/entries/fromEntries/assign` work too.
- `console.log/info/debug/warn/error`, and `${xs}` of an array, which gives `1,2,3`.
- `JSON.parse` with a reviver, `JSON.stringify` with a replacer or key list and a string or
  number indent, and `JSON.parse<unknown>` for untyped data.
- `Error.stack`, `new Error(msg, { cause })`, `SuppressedError` from `using`, `AggregateError`
  from `Promise.any`. JavaScript's exceptions (`RangeError`, `TypeError`, `SyntaxError`) are thrown
  where JavaScript throws them, not panics.
- `fn.call`, `fn.apply` and `fn.bind`; `addEventListener(type, f, { once, signal })`;
  `const { promise, resolve } = Promise.withResolvers()`.
- `===`/`!==`, `var`, `undefined`, `for (k in o)`, `export default` and `import x from`.
- `[] as string[]`, `null as T?` and `{} as R` give a value its type, as an annotation does.
- Property access on records: `rec.name` reads a `Map<string, V>`'s entry, so `m.groups?.year`
  works.

## Numbers

| TypeScript | pikoc | Why |
|---|---|---|
| every number is a double | `int` (64-bit integer) and `number` (`f64`) are separate; an integer literal is an `int` | exact integers past 2^53, fast integer code |
| `7 / 2` is `3.5` | `7 / 2` is `3`; write `7.0 / 2.0` or `7 / 2.0` | integer division for integers |
| overflow loses precision | overflow panics | silent wraparound hides bugs |
| `1 / 0` is `Infinity` | integer `/ 0` panics; `1.0 / 0.0` is `Infinity` | as above |
| `x << 40` wraps at 32 bits | shifts work on 64 bits | `int` is 64-bit |
| `-2 ** 2` is a syntax error | the same (E0107) | |
| `parseInt("x")` is `NaN` | `parseInt` returns `int` and panics without digits | an `int` has no `NaN`; use `parseFloat` for `NaN`, or `int.parse(s)` for `int?` |
| `typeof 1` is `"number"` | `typeof 1` is `"i64"`; `typeof x == "number"` doesn't match an `int` | pikoc's types are more precise; narrow with `is int` or `is number` |

Mixing `int` and `number` needs an explicit `as`: `n as number`, or `x as int`, which truncates.

## Truthiness

Conditions take only `bool`s: `if (str)`, `if (count)` and `x || "default"` on non-bools don't
compile. Write what you mean:

```ts
const name: string? = null
if (name != null && name.length > 0) println(name)
const label = name ?? "anonymous"      // instead of name || "anonymous"
println(label)
```

`Boolean(x)` gives JavaScript's truthiness as a value when you need it.

## Strings

- Strings are UTF-8, and lengths and indices count **code points**: `"🙂".length` is 1, not 2.
- `s[i]` is a `char`, and an index past the end panics.
- `toUpperCase`/`toLowerCase` cover ASCII letters, and `trim` removes ASCII white space.

## `null` and `undefined`

There's one absent value, `null`. `undefined` is another spelling of it. Destructuring defaults
(`{ port = 8080 }`) apply to `null` too, and a reviver or replacer returning `null` removes a
member, as one returning `undefined` does in JavaScript.

## Objects, classes and values

- Classes are **nominal**: two classes with the same shape don't convert into each other.
  Interfaces are nominal too: a class `implements` them.
- Methods are final unless `virtual`/`override`, and there are no prototypes.
- `struct`s, tuples and fixed arrays are **values**, copied on assignment and when passed. Use a
  class for shared, mutable objects.
- `==` calls `equals()` and compares structs field by field. `Map` and `Set` match keys by
  `equals`/`hashCode`, so equal structs are the same key.
  A plain class (no `equals`/`hashCode`) can't be a `Map` key or a `Set` value, since there's
  no stable identity hash: give it `@derive(Eq, Hash)`, key the map by an id, or use a
  `WeakMap`, whose keys are objects by identity.
- A method used as a value is bound: `const f = obj.m; f()` keeps `obj`. `call`/`apply`/`bind`
  accept a `thisArg` and ignore it.
- An object can't gain properties: `Object.assign` copies only the fields the target has. Use a
  `Map<string, V>` (a record) for open-ended keys.
- Anonymous objects keep their keys in name order: `Object.keys({ b: 1, a: "x" })` is `a, b`.

## Errors

- Exceptions are **checked**: a function declares what it throws (`throws IoError`), and callers
  handle it or declare it in turn. `try!` turns an error into a panic.
- Errors JavaScript can throw almost anywhere are unchecked: a `RangeError` from typed-array
  access, a `TypeError` from a JSON cycle.
- Panics (an index out of bounds, overflow, `x!` on `null`, a failed `as`, `assert`) aren't
  exceptions. They run `finally` blocks and end the program, because they're bugs.
- `abort(reason)` gives the signal an `AbortError` whose `cause` is `reason`, rather than `reason`
  itself, so `signal.reason` is always an `AbortError`.

## Async

- I/O is **async only**: there's no `readFileSync` and there won't be. Use `await` (top-level
  `await` works in the entry module).
- Iterators' `next()` returns `T?`, with `null` meaning done.
- A function value's parameters must match where it's passed: a promise's `resolve` is
  `(value: T) => void`, so for a `Promise<void>` pass `() => resolve()` to `setTimeout`, not
  `resolve` itself.

## Syntax

- There's no automatic semicolon insertion across lines. A line starting with `(`, `[`, `-` or a
  template literal starts a new statement, so end the previous line with an operator to continue
  it.
- A block body returns its last expression: `() => { f() }` returns `f()`'s value. A trailing `;`
  makes it `void`.
- Arrays have no holes, and they don't grow by assigning past the end: use `push`. Their
  `length` can't be assigned either: `xs.splice(n)` shortens an array (`xs.splice(0)` empties it).

## The JavaScript boundary (browser builds)

64-bit integers cross as JavaScript numbers. Structs and enums cross as copies, while classes
cross as handles that keep their object alive until `free()`. A pikoc array reaches JavaScript as a
live `Proxy`, and a JavaScript array passed in is copied, then written back when the call returns.
