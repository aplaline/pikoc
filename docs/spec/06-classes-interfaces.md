# 6. Classes & interfaces

## 6.1 Classes
```ts
class Animal {
  static count = 0
  static { Animal.count = 0 }                 // static init block

  constructor(public name: string, protected age: i32) { count++ }
  constructor(name: string) { this(name, 0) }  // overloaded constructor delegates

  public get description(): string { `${name} (${age})` }
  public set nickname(v: string) { … }

  public virtual speak(): string { "..." }
  public describe(): string { `${name} says ${speak()}` }   // not virtual, can't be overridden
}

class Dog extends Animal {
  constructor(name: string) { super(name, 3) }
  public override speak(): string { "Woof" }
}
```
- **Visibility**: class members are **private by default**. `private` means class-private. Use `public` or `protected` to widen
  them. Module-level declarations are private unless `export`ed.
- **Implicit members**: inside methods, `name` means `this.name` unless a local shadows it.
- **Static initialization** (#391): a class of the program's code runs its static initializers
  and `static {}` blocks where it's declared, in file order with the other top-level code, as
  JavaScript does, so they can use the bindings above them. Reading one of its static fields in
  top-level code above the class is an error (E0202). A class whose statics are only literals is
  set up before any code runs (that can't be told apart), and so are library classes.
- **Inheritance**: single inheritance. Classes are **open** to extension by default, and
  `final class` prevents it.
- **Methods are final by default.** A method has to be `virtual` (or `abstract`) before it can be
  overridden, and an override has to say `override`. Leaving out `override` is an error.
- **Abstract**: `abstract class` and `abstract` methods, as in TS.
- **Constructors** can be overloaded, by parameter types as functions are (`constructor(x: int)`
  and `constructor(s: string)`, §5.1). One constructor can delegate to another with
  `this(...)`. `super(...)` calls the base constructor. Constructor parameter properties
  (`public name: string`) declare and assign a field.
- Every field must be definitely assigned by the end of each constructor, and before the constructor
  reads it (E0320). Until then `this` can only be used to assign and read fields: calling a method,
  passing `this` on, or giving a function that reads an unassigned field to something that may call it
  is an error (decision 415). A function that's only stored (`this.onClick = () => this.count++`) is
  fine. Parameter properties, then initializers in declaration order, come before the constructor's body.
- A base class's constructor runs before the subclass's fields are assigned, so a method it calls on
  `this` can't read them where a subclass overrides it (E0320).
- **String form**: a class instance converts to a string silently in templates (`${p}`),
  `print`/`println`, `p.toString()` and `+` with a string (§3.3). It uses the class's
  `toString(): string` (no parameters, or only defaulted ones; no `throws`; any visibility; inherited ones count). Without
  one, it's `Name (field = value, …)`: every field, inherited ones first, in declaration order.
  Strings and `char`s show quoted, compound values use the debug format, nested objects use
  their own string form, functions show as `<function>`. The **runtime** class decides, so a
  `Base` holding a `Derived` shows `Derived (…)` or `Derived`'s `toString`. An object that's
  already being shown further up (a cycle) shows as `Name (…)`:
  ```ts
  class Node { public next: Node? = null; constructor(public value: int) {} }
  const a = new Node(1)
  a.next = a
  println(a)              // Node (next = Node (…), value = 1)
  ```
  Structs don't get this (they have the debug format `${s:?}`).

## 6.2 Interfaces
```ts
interface Shape {
  area(): f64
  perimeter(): f64
  describe(): string { `shape with area ${area():.2f}` }   // default method
}

class Circle implements Shape {
  constructor(public r: f64) {}
  public area(): f64 { Math.PI * r * r }
  public perimeter(): f64 { 2 * Math.PI * r }
}
```
- Interfaces are **nominal**. A type conforms only by declaring `implements` explicitly.
- Default methods take the place of mixins. If two interfaces provide conflicting defaults, the
  class has to override that method.
- Interface members are always public. A method that implements an interface member is **not**
  automatically virtual: subclasses can override it only if it's marked `virtual`.
- Interfaces can `extend` other interfaces and can be generic. A class implements a generic
  interface with type arguments, `class Cell implements Box<int>`, and a `Cell` is then a
  `Box<int>` (not a `Box<string>`); an interface can extend one the same way
  (`interface Named extends Box<string>`). Calls through a `Box<T>` see the receiver's arguments,
  so generic functions over `Box<T>` work. A generic class can implement interfaces too,
  `class Cell<T> implements Box<T>`: each instance (`Cell<int>`, `Cell<string>`) has its own
  itable. A generic interface's default methods work as other defaults: each implementation
  gets an instance for its type arguments.
- Instances of a generic class with different type arguments are different types: a `Map<string,
  Dog>` isn't a `Map<string, Animal>`, which any animal could be put into. Only what just gives out
  values gives out subclasses too: a `Promise<Dog>`, `Iterator<Dog>` or `AsyncIterator<Dog>` is a
  `Promise<Animal>` and so on, and `Promise<T, never>` fits where `Promise<T, Error>` is expected.
- A class can extend a generic class with type arguments, `class IntBox extends Box<int>` or
  `class Cell<T> extends Box<T>` (#51): inherited fields and methods see them, `super(…)` and
  `super.method()` call the base's instance, and an `IntBox` is a `Box<int>` (not a
  `Box<string>`). Not yet: virtual (`virtual`, `abstract`, `override`) methods in generic
  classes, declared or inherited (E0900; a vtable would need an instance per type argument).
- Structs and enums can also `implement` interfaces.
- There are no `sealed` hierarchies. For a closed set of cases, use an `enum`.

## 6.3 Dispatch
- Calls to non-virtual methods and to struct methods are static.
- Calls to virtual methods go through a vtable.
- A generic method is instantiated per type argument at compile time, so it can't be dispatched
  at run time: a generic method can't be `virtual`, `abstract`, an `override` or an interface
  method (E0358, decision 342). Put the type parameter on the class instead.
- Calls through an interface type go through an interface table (fat pointer: object + itable).
