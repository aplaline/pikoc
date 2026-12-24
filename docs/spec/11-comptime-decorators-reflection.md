# 11. Comptime, decorators & reflection

## 11.1 Compile-time evaluation
Two mechanisms work together:
1. **Automatic constant folding.** Pure expressions over constants are evaluated at compile time
   without any annotation (`const KB = 1 << 10`).
   Constants flow through `const` bindings and through anything assigned only that constant.
   That includes strings: `"a" + "b"` and the string forms of constant integers, `bool`s and
   `char`s in templates fold too (floats are formatted at run time).
   An operation on constants that would panic at run time (overflow, division by zero, a shift
   out of range, an out-of-range `as`) is a compile error (E0347), even in code that never runs
   (decision 219).
2. **Explicit `comptime`.** Forces evaluation at compile time and enables code generation:
```ts
comptime const CRC_TABLE: [u32; 256] = buildCrcTable()   // runs in the compiler

function vec<comptime N: i32>(): [f32; N] { … }          // comptime parameter

comptime {
  if (target.os == "windows") println("building for windows")  // compile-time log
}

const impl = comptime if (target.arch == "wasm32") wasmImpl else nativeImpl
```
- Comptime code is ordinary pikoc, run by an interpreter inside the compiler. It can't do I/O,
  except reading files under the package root (`comptime.readFile`, only inside `comptime`
  code; relative paths that stay inside the root). The clock, the event loop and workers aren't
  available either.
- Comptime code can't use the variables of the code around it (it runs before they exist), nor
  globals that only the running program sets; it can use `comptime const`s declared before it,
  constants, and any function.
- A comptime value becomes part of the program, so it must be data: numbers, strings, `char`,
  `bool`, structs, tuples, fixed and growable arrays, enums and nullables of those. Objects and
  functions aren't allowed (a growable array becomes a fresh array each time its expression
  runs).
- **Comptime parameters**: `function vec<comptime N: i32>()` and `function f(comptime n: i32)`
  take constants (literals, or a comptime parameter of the code around them; anything else is
  E0353). Each distinct constant instantiates the function, like a generic, and the parameter
  is a constant inside it, usable as an array length (`[f32; N]`, never negative) and inferred
  from a fixed-array argument (`sum(xs)` with `xs: [f32; 3]`). For now the parameter's type is
  an integer type, `bool` or `string` (decision 221). Generic types take them too (#53):
  `struct Vec<comptime N: i32> { items: [f64; N] }`, where `N` is a constant in the members
  (`size(): i32 { N }`, `[fill; N]`); `Vec<3>` and `Vec<2>` are different types.
- `comptime if (c) a else b` evaluates only the condition at compile time and keeps only the
  chosen branch, which may be any runtime value (a function, as above).
- `comptime const x = e` is `const x = comptime e`. Output of comptime code is the compile-time
  log, which the compiler prints.
- `target` (`os`, `arch`, `triple`) and `build` (`mode`, `flags`, `entry`: the entry file's path,
  #70) are compile-time constants,
  usable anywhere (unless the program declares its own names `target`/`build`).
- Types are values at comptime (`comptime T: type`, as a generic or a value parameter:
  `schema(Point)`; as a value parameter it's given by position or by name like the others,
  `schema(prefix: "> ", T: Point)`, and the runtime parameters around it keep their defaults,
  #53). A type answers `T.name`, `T.kind` (`"struct"`, `"class"`, `"enum"`,
  `"primitive"`, …), `T.fields` (`FieldInfo { name, typeName }`) and `T.methods`
  (`MethodInfo { name, signature }`, the signature as `(a: i64, ...rest: string[]): bool`, #56;
  also in run-time reflection's `methods`); private members are listed only inside the declaring module
  (decision 222).
- **Limit**: 10 million evaluation steps per top-level comptime evaluation, after which a compile
  error shows the comptime backtrace. Override it with `@comptimeLimit(50_000_000)` on the
  declaration.
- **Diagnostics**: decorators and comptime code report through `decl.error(msg, span?)`,
  `decl.warn(…)` and `decl.note(…)`. These show up as normal compiler diagnostics pointing at the
  decorated source.

## 11.2 Decorators
A decorator is a **comptime function** that receives a description of the declaration it's
attached to. What a decorator can do:

| Capability | Example |
|------------|---------|
| **Add members** | `@derive(Eq, Hash, Ord)`, `@json` (add `toJSON`/`fromJSON`), `@builder` |
| **Wrap functions** | `@memoize`, `@log`, `@route("GET", "/users")` (wrap or register) |
| **Validate** | `@mustUse`, custom lint rules that emit compile errors and warnings |

Decorators **can't** add new top-level declarations to a module. They can attach **hidden
statics** to the declaration they decorate: `decl.addStatic(name, init)` creates private,
once-initialized state (per thread, like module `const`s) that only the generated code can
reference. It returns a reference to splice into templates.
```ts
import { ClassDecl, FunctionDecl } from "std/meta"

export decorator function memoize(fn: FunctionDecl): FunctionDecl {
  const cache = fn.addStatic("cache", `new Map<u64, ${fn.returnType}>()`)
  fn.wrapBody((args, call) => `
    const key = ${args.hashKey()}
    const hit = ${cache}.get(key)
    if (hit != null) return hit
    const v = ${call}
    ${cache}.set(key, v)
    v
  `)
  fn
}

export decorator function mustHaveId(c: ClassDecl) {
  if (!c.hasField("id")) c.error("entity classes need an `id` field")
}

@derive(Eq, Hash)
@mustHaveId
class User { constructor(public id: i64, public name: string) {} }
```
Code generation offers two APIs: **quasi-quote templates** (backtick code with `${}` splicing,
parsed and type-checked when the decorator runs) and an **AST builder** (`ast.call(...)`,
`ast.ident(...)`) for precise control. Both produce code text (decision 224), so builder
pieces splice into templates (`${ast.string(fn.name)}`); errors in generated code are
reported where it was generated, with a label at the decorator that generated it.

Decorators are allowed on classes, structs, enums, functions, methods, fields and parameters.
A decorator is used by its name in the module: declared there, imported (also through modules
that re-export it with `export { d } from` or `export *`, #54), or the core library's.

**How they run** (decision 223): before the program is compiled, its decorators run in a
program of their own (the core library, `std/meta`, and the declarations the decorator
functions use), one call per use with a fresh `ClassDecl` (classes and structs) or
`FunctionDecl`, followed by the decorator's arguments, evaluated in the module that uses the
decorator (#54: `@route(PREFIX + "/users")` sees that module's `PREFIX`; a bare name it has
no value for is passed as a string, as in `@derive(Eq)`).
Their requests apply in order: `addMethod`/`addField`/`addMember(code)` parse a member into
the class, `addStatic(name, init)` adds a module-level hidden `const` (initialized before the
module's other code) and returns its name, `wrapBody(f)` replaces the body with the code `f`
returns, in which `call` runs the original body (`args.hashKey()`, `args.list()` and
`args.names` describe the arguments), and `error`/`warn`/`note` report at the decorator (an
error is E0354). A decorator taking a `ClassDecl` used on a function (or the reverse) is
E0354. Decorator functions and their uses are then removed from the program. Generated code
is parsed as written, so mistakes in it are reported in a generated file named after the
decorator.

What a decorator receives depends on what it's on (#54): a class, struct or **enum** gets a
`ClassDecl` (`kind` says which; an enum's `addField` is an error), a function or **method** a
`FunctionDecl` (`wrapBody` wraps the method), a **field** a `FieldDecl` (`name`, `typeName`,
and `owner`, the type's `ClassDecl`, through which it adds members) and a **parameter** a
`ParamDecl` (`name`, `typeName`, `index`, and `owner`, the function's `FunctionDecl`, whose
body it can wrap) and a **binding** (`const`/`let`, top-level or local) a `BindingDecl`
(`name`, `typeName`, `isConst`) to check it: it doesn't generate code. Each has
`error`/`warn`/`note`. A decorator used on the wrong kind of
declaration is E0354. The user decorators that were on a field or method stay visible to
reflection: `decorators` of a runtime field and of `MethodInfo`, and of comptime `T.fields`
and `T.methods` (`DecoratorInfo` is a struct, `{ name, args }`).

## 11.3 Runtime reflection
Reflection metadata is produced **on demand for the whole program**: the compiler emits it for
exactly those types that can reach a reflection call. Types that are never reflected cost nothing.
```ts
import { reflect } from "std/reflect"
const t = reflect.typeOf(user)
for (const f of t.fields) println(`${f.name}: ${f.type.name} = ${f.show(user)}`)
const age = t.field("age")!.get<int>(user)
t.field("age")!.set<int>(user, age + 1)
```
- `reflect.typeOf<T>()` / `reflect.typeOf(value)` give a `TypeInfo<T>`: `name` and `kind` (as
  `T.name`/`T.kind`), `fields: Field<T>[]` (instance fields, inherited ones first), `methods:
  MethodInfo[]`, `interfaces: Type[]` (those declared with `implements`), `base: TypeInfo<T>?`,
  `decorators: DecoratorInfo[]`, and `field(name): Field<T>?`. For a class value,
  `typeOf(value)` describes its **runtime class** (a `User` variable holding an `Admin`
  describes `Admin`; a `Box<int>` holding a `Labeled<int>`, for `class Labeled<T> extends
  Box<T>`, describes `Labeled<int>`, #56). Printing a value and the field accessors dispatch
  the same way.
- A `Field<T>` has `name`, `type: Type` (`name`, `kind`), `decorators`, `isReadonly`, and
  typed accessors: `get<V = unknown>(obj: T): V`, `set<V>(obj: T, value: V)` and `show(obj: T):
  string` (the value as a class's default string form shows it, §6.1). `get` without a type
  gives an `unknown` (§2.5) whatever the field's type (#56); `get<V>`/`set` panic if `V` isn't
  the field's type, if the object isn't of the class
  the field belongs to (a subclass's field on a base-class object), for a `readonly` field
  (`set`), and on a struct (`set`; structs are passed by value).
- `DecoratorInfo` has `name` (`json.name`) and `args`: each argument's source text
  (`@table("users")` → `["\"users\""]`). A type's, field's (`Field.decorators`) and method's
  (`MethodInfo.decorators`) decorators are kept (#54).
- Private members are visible to reflection only in the declaring module (the module that
  calls `reflect.typeOf`).
- Metadata is built where `typeOf` runs, once per type (#56): later calls return the same
  `TypeInfo` (per thread), whose fields are `readonly`. Only the types that reach `typeOf`
  get metadata; a program that doesn't reflect compiles exactly as without `std/reflect`.

## 11.4 JSON
`JSON.parse<T>(text): T throws JsonError` and `JSON.stringify(value)` are generated at **compile
time** for each `T`. The generated code validates shape and types and constructs real nominal
instances, with no runtime reflection involved.
```ts
struct Config { port: u16; host: string; tags: string[]; debug?: bool }
const c = JSON.parse<Config>(text)     // throws JsonError("field 'port': expected u16, got \"x\"")
```
Field renaming and other options are set with decorators (`@json.name("user_id")`).
- **Types**: integers (range-checked: `70000` isn't a `u16`, `1.5` isn't an `i64`), floats,
  `bool`, `string`, `char` (a one-character string), arrays, `T?` (`null`), structs and classes
  (objects; recursive types work), and `Map<string, V>` (an object with any keys, in insertion
  order; paths like `env.LANG`), and enums whose payloads are JSON, externally tagged (#58): a
  unit variant is its name (`"Red"`), a variant with a payload a one-key object
  (`{"Circle": {"r": 1.5}}`; `{"Empty": {}}` for `Empty()`). Anything else (tuples, functions,
  maps with other key types, interfaces, type parameters left generic) is a compile-time error at
  the call.
- **Objects**: keys match field names, or `@json.name`. Unknown keys are skipped; a missing
  field is an error unless it's nullable (then `null`) or a class field with an initializer
  (#58: the class's field initializers run first, in order, then the fields present replace
  theirs). Classes are built without running a constructor.
- **Errors**: `JsonError.message` is `field '<path>': <problem>` with paths like
  `servers[2].host` (`element '[0]': …` at the top level of an array, no prefix for the value
  itself). Problems: `expected u16, got "x"` (strings and numbers as written, otherwise `an
  object`, `an array`, `the end of the text`) and `missing field 'host'`. Text that isn't
  JSON gives `invalid JSON at <line>:<column>: <what>` (`expected ',' or '}'`, `unterminated
  string`, `unexpected text after the value`, `nested more than 1024 deep`).
- **`stringify(value, indent = 0)`** writes compact JSON, or with `indent > 0` one member or
  element per line indented by that many spaces per level, with `": "` after keys (as
  JavaScript's `JSON.stringify(v, null, indent)`): keys in field order, `null` for null values (and for
  `NaN`/infinities), numbers as `println` shows them. An object graph with a cycle throws a
  `TypeError` (unchecked; objects of classes nested over 1024 deep, #58), as JavaScript does.
  The indent may also be a string (`"\t"`), and at most 10 characters or spaces a level count.
- **Untyped JSON, replacers and revivers** (#382): `unknown` has a JSON form, a tree of
  `unknown`s (objects `Map<string, unknown>` with their members in order, arrays `unknown[]`,
  numbers `number`, strings, `bool`s, `null`), so `JSON.parse<unknown>(text)` is JavaScript's
  untyped `JSON.parse`. `stringify(value, replacer, space?)` calls `replacer(key, value)` on the
  whole value (key `""`) and on every member and element of its tree, innermost last, and
  `stringify(value, keys, space?)` keeps only the members named in `keys`;
  `parse<T>(text, reviver)` calls `reviver(key, value)` innermost first and converts the result
  to `T`. As `undefined` is `null` (#390), a replacer or reviver returning `null` leaves the
  member out (an element becomes `null`). Typed values go through their JSON text, so the tree
  holds what JSON holds (numbers as `number`).

## 11.5 Deterministic cleanup: `using`
```ts
{
  using lock = mutex.lock()                   // Disposable: dispose() at scope end
  await using f = await fs.open("data.bin")   // File implements AsyncDisposable
  await using conn = await db.connect(url)
  …
}                                      // disposed in reverse order, also when an exception is thrown
```
`Disposable` has `dispose(): void`, and `AsyncDisposable` has `disposeAsync(): Promise<void>`.
`await using` (as in TS 5.2) awaits `disposeAsync()` at scope exit, on every way out, after the
function's result is computed (an async function's promise settles once disposal is done).
It's allowed in async functions and at the entry's top level. Because all I/O is async, files and
sockets are `AsyncDisposable`. When disposing fails while an error is already on its way out,
the two become a `SuppressedError` (`error`: the disposal's, `suppressed`: the earlier one), as in
JavaScript (#381); a failure on a normal exit is thrown as it is.
