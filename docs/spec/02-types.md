# 2. Types

## 2.1 Primitive types
| Type | Description |
|------|-------------|
| `i8 i16 i32 i64` | signed integers |
| `u8 u16 u32 u64` | unsigned integers |
| `f32 f64` | IEEE-754 floats |
| `isize usize` | pointer-sized integers (FFI and unsafe code) |
| `int` | alias for `i64`; the type of `.length` and indices |
| `number` | alias for `f64` |
| `bool` | `true` / `false` |
| `char` | a Unicode scalar value |
| `string` | immutable UTF-8 text; `.length` counts code points; `s[i]` returns a `char` (O(n) with a cached index); `s.bytes()` gives the UTF-8 bytes |
| `null` | the only "absent" value |
| `unknown` | top type; must be narrowed before use |
| `never` | bottom type |
| `void` | the type of expressions with no useful value |

There is no `any`. `undefined` is another spelling of `null`, as a value and as a type (#390): pikoc has one absent value.

## 2.2 Numeric rules
- **Implicit conversion only when it's lossless**: `i32 → i64`, `u8 → u16/i16/…`, `f32 → f64`,
  `i32 → f64`, `u32 → f64`. A conversion is lossless when every value of the source type is exactly
  representable in the target.
- Every other conversion needs `as`: `x as i32`. A float→int `as` that's out of range panics.
- **Integer overflow always panics**, in debug and release builds alike. For other behavior there
  are explicit methods: `a.wrappingAdd(b)`, `a.saturatingAdd(b)`, `a.checkedAdd(b): i32 | null`,
  and the same for `Sub` and `Mul`, on every integer type (`b` has `a`'s type).
- Integer division by zero panics.

```ts
const a: i32 = 10
const b: i64 = a          // ok: widening
const c: i16 = a as i16   // explicit narrowing (panics if out of range)
const d = 255u8 + 1u8     // compile error E0347: constant overflow (decision 219)
function inc(x: u8): u8 { x + 1u8 }
inc(255u8)                // panic: overflow
```

## 2.3 Nominal typing
Two classes with identical shapes are still **different types**. Assignability follows only the
declared `extends`/`implements` relationships.

```ts
class Meters { constructor(public value: f64) {} }
class Feet   { constructor(public value: f64) {} }
const m: Meters = new Feet(3)   // error: Feet is not Meters
```
Object type literals (`{ x: f64, y: f64 }`) are anonymous types (#53): objects shared by
reference, as in JavaScript (assigning or passing one hands over the same object, so a change
through any holder is seen by all, and `==` is identity), the same type wherever the same field
names have the same types, in any order. A plain
`{ x, y }` literal is accepted when the expected type is a named struct/class/record type, and it
constructs that type; with nothing else expected (`const p = { x: 1, y: 2 }`, a generic
parameter) it builds an anonymous object, its field types inferred. Fields are kept, shown
(`{ x: 1, y: 2 }`) and written as JSON in the order of their names. An optional field `a?: T`
is a `T?` (written out in literals).

When the expected type is `Map<K, V>` (also `Map<K, V>?`, or a union with one map member, nullable
or not), an
object literal builds that map, entries in source order (decisions 175, 311):
```ts
const env: Map<string, string> = { "LANG": "C", PATH: p, home }   // identifier, string, shorthand keys
const byId: Map<int, string> = { [1]: "one", [id]: name }          // computed keys: any `K`
const all: Map<string, string> = { ...env, LANG: "en_US" }         // spreads copy a `Map<K, V>`
```
Identifier, string and shorthand keys need `K = string`, and each may appear only once (E0312).
Computed keys `[k]` are any expression of type `K`. A spread `...m` takes a `Map<K, V>` of the
same type and sets its entries in its order; a later key replaces an earlier value and keeps its
place, as `set` does. Keys and values are evaluated left to right. Without an expected map type,
string keys, computed keys and spreads are errors (E0313).

A `Map<string, V>` is also a **record** (#383): `rec.name` that isn't one of `Map`'s public members
reads the entry for `"name"` (`V?`: `null` when it's missing, as JavaScript's `undefined`), and
`rec.name = v` (or `+=` …) sets it, so `m.groups?.year` and `config.port` read as in JavaScript.

## 2.4 Nullability
`T | null` is the only optional type, and `T?` is shorthand for it (`string?`). Narrowing works with `!= null`,
`?.`, `??`, and `!` (a non-null assertion that panics when the value is null).

Narrowing is flow-sensitive and applies to variables: after `if (x == null) return`, or inside
`if (x != null && …)`, `x` has type `T`. Assigning the variable ends the narrowing, and so does a
loop that assigns it. When a closure assigns the variable, or any function does for a top-level
`let`, a call ends it too, since the call may run that code (so does an `await`, and a loop);
built-in functions and methods on plain values don't. Copy the variable to a `const` to keep what's
known. `a?.b.c()` is `null` as a whole when `a` is null. A null prints as `null`
(decision 184).

## 2.5 Unions and literal types
```ts
type Dir = "north" | "south" | "east" | "west"
type Id = i64 | string
function show(id: Id): string {
  if (typeof id == "string") id else id.toString()
}
```
A value of a literal type is one of its base type in arithmetic, `+` and `<`: with `n: 1 | 2`, `n + 3`
is an `int`, and `n += 1` and `n++` are errors (the result needn't be `1` or `2`). `k as N` with a
literal type `N` panics when `k` isn't one of its values. `xs as N[]` looks at every element (tuples
and nullables too), and gives the same array, not a copy.

An object doesn't know its type arguments, so a test for a generic class (`instanceof Box<int>`, a
pattern) is an error unless they follow from the type tested: with `class Leaf<T> extends Tree<T>`, a
`Tree<int>` can be a `Leaf<int>`.

Narrowing works with `typeof`, `instanceof`, `==` against literals, discriminant fields and
`match`. A value of a member type goes where its union is expected, and so does a union all of
whose members are members of the wider one (`string | i64` where `string | i64 | bool` is
expected; nullable forms too; #314). Each union is its own tagged type in memory, so the value is
re-tagged on the way.

`unknown` (#53) is the top type: any value goes where it's expected, `null` included, and is
boxed with its type. It's used only after narrowing: `match` (type patterns `n: int`, `null`;
a `_` arm is required, since there are infinitely many types), `is` (`if (u is i64) u + 1`: the
variable is a `T` where `u is T` is true, as for a union member), or a checked `as` that
panics when the value has another type. A class object is kept as itself, so `x: Animal` also
matches a `Dog`, and a test for an interface matches the classes, structs and enums that
implement it (`x: Named` matches a `User` that `implements Named`). An interface value keeps the type
of what implements it: a `Shape` holding a `Circle` is a `Circle` as an `unknown` (decision 415). `typeof u` names the type of the value it holds (`"i64[]"`, `"Dog"`, `"null"`; #367), as for a union, so `Array.isArray(u)` sees an array in it. Nothing else applies to an `unknown` (no members, operators or string form).
```ts
function describe(u: unknown): string {
  match (u) {
    n: int => `int ${n}`,
    s: string => `string ${s}`,
    null => "null",
    _ => "something else",
  }
}
const n = (42 as unknown) as int   // 42
```

## 2.6 Enums (sum types)
Payload enums are the primitive sum type:
```ts
enum Shape {
  Circle(r: f64),
  Rect(w: f64, h: f64),
  Empty,
}
const s = Shape.Circle(r: 1)
```
Discriminated object unions are also supported. They lower to an anonymous enum:
```ts
type Event = { kind: "click", x: i32, y: i32 } | { kind: "key", code: u32 }
```
Both are tagged unions in memory and can be matched exhaustively.

A declared enum can have methods, after its variants (decision 339). `this` is the value, usually
taken apart with `match`; methods overload as functions do (§5.4):
```ts
enum Shape {
  Circle(r: f64),
  Square(side: f64),

  area(): f64 {
    return match (this) { Circle(r) => Math.PI * r * r, Square(s) => s * s }
  }
}
Shape.Circle(r: 1).area()
```
A `static` method is a plain function in the enum's namespace, called as `Enum.m(args)` (and a
value as `Enum.m`); it has no `this`, and a variant of the same name is the variant:
```ts
enum Color {
  Red, Green

  static parse(s: string): Color? { match (s) { "red" => Color.Red, "green" => Color.Green, _ => null } }
}
Color.parse("red")
```
Enums can be generic (#51). The type arguments of a variant come from its fields or from the
expected type; methods see the enum's type parameters and may add their own:
```ts
enum Opt<T> {
  Some(value: T),
  None

  getOr(d: T): T { match (this) { Opt.Some(v) => v, Opt.None => d } }
}
const a = Opt.Some(value: 5)      // Opt<int>
const b: Opt<string> = Opt.None   // `Opt.None` alone is E0329: nothing says `T`
```
Each instance (`Opt<int>`, `Opt<string>`) has its own layout.

An enum can implement interfaces (#51) with its methods (their types after `this` must be the
interface's); it's then a value of the interface (boxed, like a struct), gets the interface's
defaults, and meets `T extends I` bounds:
```ts
interface Named { name(): string }
enum Color implements Named { Red, Green
  name(): string { match (this) { Color.Red => "red", Color.Green => "green" } } }
const n: Named = Color.Red
```
A generic enum implements interfaces the same way (`enum Opt<T> implements Box<T>`), each
instance with its interface arguments. A generic function's type arguments are also inferred
through an interface: `first<T>(b: Box<T>)` called with an `Opt<int>`, or with a class
implementing `Box<int>`, takes `T = int`.

## 2.7 Structs (value types)
```ts
struct Vec3 {
  x: f32
  y: f32
  z: f32
  length(): f32 { Math.sqrt(x*x + y*y + z*z) }   // members are implicit, `this.` is optional
}
```
- Structs are stored inline (on the stack, inside arrays, inside other objects) and copied on
  assignment.
- A struct is never GC-allocated on its own; it is boxed only when converted to `unknown` or an
  interface type.
- Structs may contain GC references such as strings or class instances, and the GC traces them
  wherever the struct lives. `@pod struct` restricts a struct to plain data (primitives and other
  pod structs) with a C-compatible layout, for FFI and GPU buffers.
- `==` compares fields unless `equals` is defined.
- Methods receive `this` by reference, so a method that assigns to fields changes the value it
  was called on. Everything else (assignment, arguments, return values) copies.
- `const` only stops the binding from being reassigned: `const p = Point { … }` still allows
  `p.x = 5` and mutating method calls, as with TS objects. Use `immutable T` (§2.11) for a deep
  read-only view.
- A struct literal must give every field exactly once, except optional fields: `label?: string`
  is a `string?` field that a literal may leave out (it's then `null`). `${p:?}` shows
  `Point { x: 1, y: 2 }`;
  structs have no other string form unless they implement `Formattable` (§1.4) or have a
  `toString(): string` method, which `${p}` (without a spec), `println(p)` and string `+` use.
- Structs can implement interfaces but cannot be inherited from.

## 2.8 Tuples and arrays
| Syntax | Meaning |
|--------|---------|
| `T[]` / `Array<T>` | growable, GC-managed array |
| `[T; N]` | fixed-size inline array (value type); `[value; N]` builds one filled with `value` |
| `[A, B]` | tuple (value type) |
| `Map<K, V>`, `Set<T>` | hash collections using `equals`/`hashCode` |

- An array literal's kind comes from the expected type: `const p: [string, i32] = ["a", 1]` is a
  tuple, `const g: [u8; 4] = [1, 2, 3, 4]` a fixed array, otherwise it's a `T[]`. Without an
  expected type the element type comes from the first element that isn't an untyped literal
  (all literals: `int`, or `number` if one is a float), so `[]` needs an annotation.
- Tuples are indexed with a constant (`pair[1]`) or destructured (`const [k, v] = pair`).
  Indexing an array out of bounds panics (`index out of bounds`). `xs.pop()` returns `T?`.
- `a..b` is a `Range` of an integer type with `.start`, `.end` and `.step(n)`; `n` must be
  positive (otherwise a panic), and iteration stops at the end without overflowing (decision 183).

### Equality, hashing, ordering
| Interface | Method | Used by |
|-----------|--------|---------|
| `Equatable<T>` | `equals(o: T): bool` | `==`, `!=` |
| `Hashable` | `hashCode(): u64` | `Map`, `Set` keys |
| `Comparable<T>` | `compareTo(o: T): i32` | `<`, `<=`, `>`, `>=`, `sort` |

Structs, enums and tuples get all three automatically (field by field, in declaration order).
Classes opt in with `@derive(Eq, Hash, Ord)`, or implement the methods by hand. A class without
`equals` compares by identity. `@derive` is an ordinary decorator of the core library
(§11.2) that writes those methods from the class's own fields, so generic code (`Map` keys,
`sort`) and `==`/`<` use them like hand-written ones.

The built-in bound `T extends object` (as in TypeScript) admits class types and arrays, i.e.
references to heap objects: the targets of `WeakRef` and the keys of `WeakMap` (§9.3).
```ts
@derive(Eq, Hash)
class UserId { constructor(public value: i64) {} }
```

## 2.9 Generics
Generics are **monomorphized**: every instantiation is compiled separately.
```ts
function max<T extends Comparable<T>>(a: T, b: T): T { if (a.compareTo(b) >= 0) a else b }

function uniqueSorted<T>(xs: T[]): T[] where T: Comparable<T> & Hashable<T> { … }
```

## 2.10 Distinct types
`type Meters = distinct f64` creates a new nominal type with the same representation as `f64` and
no runtime cost. Converting between the two needs `as`.
```ts
type Meters = distinct f64
type Feet = distinct f64
const m: Meters = 3.0 as Meters
const f: Feet = m          // error
```
A plain `type X = Y` is still just an alias.

## 2.11 Immutability
- `const` stops a binding from being reassigned, as in TS.
- `readonly` on a field stops that field from being reassigned (shallow).
- `immutable T` is a **deep** read-only view: no field anywhere in the reachable object graph can be
  mutated through it, and only methods marked `readonly` can be called. The compiler checks that a
  `readonly` method doesn't mutate `this` (deeply) and calls only other `readonly` methods on it.
```ts
class Scene { public readonly count(): int { nodes.length } }
```
```ts
function render(scene: immutable Scene) { scene.nodes.push(x) }  // error
```
