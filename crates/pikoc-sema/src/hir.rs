//! The high-level IR: the AST with every name resolved and loops desugared.
//!
//! Every expression has an [`ExprId`]; the type checker stores its results in tables indexed
//! by it. `for` loops become [`ExprKind::While`] (with an `update` step that `continue` runs),
//! and `for-of` stays [`ExprKind::ForOf`] (its lowering depends on the iterated type).

use crate::ty::Ty;
pub use crate::ty::{EnumId, StructId};
use pikoc_diag::{FileId, Span};
use pikoc_syntax::ast::{BinOp, UnOp};
use pikoc_syntax::token::NumSuffix;

use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GlobalId(pub u32);

#[derive(Debug)]
pub struct Program {
    pub file: FileId,
    pub fns: Vec<Function>,
    /// The entry module's top-level code, as a function.
    pub entry: FnId,
    /// Top-level bindings of the entry module, visible to every function.
    pub globals: Vec<Binding>,
    /// Span of every expression, indexed by `ExprId`.
    pub expr_spans: Vec<Span>,
    pub structs: Vec<StructDef>,
    /// Anonymous object types by their sorted field names (#53).
    pub anon_structs: HashMap<Vec<String>, StructId>,
    pub enums: Vec<EnumDef>,
    /// The prelude's `Error` class.
    pub error_class: Option<StructId>,
    /// The prelude's `Iterator<T>` class.
    pub iterator_class: Option<StructId>,
    /// The prelude's `Reactive<T>` class (spec §16), and its `computed(getter)` function.
    pub reactive_class: Option<StructId>,
    pub readonly_computed: Option<FnId>,
    /// The core library's files: reactive cells aren't transparent there (`Reactive<T>` is an
    /// ordinary class in its own implementation).
    pub prelude_files: std::collections::HashSet<pikoc_diag::FileId>,
    /// The `std/` modules' files: with the prelude's, library code whose panics are reported at
    /// the program's call into it (decision 322).
    pub std_files: std::collections::HashSet<pikoc_diag::FileId>,
    /// The prelude's `Throwable` interface.
    pub throwable_iface: Option<StructId>,
    /// The prelude's `Iterable` interface (arrays and strings meet it too).
    pub iterable_iface: Option<StructId>,
    /// Methods of built-in types written in pikoc: top-level functions `__Array_map`,
    /// `__String_…` whose first parameter is the receiver, by (`Array`/`String`, method name).
    pub extensions: HashMap<(String, String), Vec<FnId>>,
    /// The promises of async lambdas without a written result type (#52): `new Promise()`
    /// whose type arguments are the lambda's result type, expected or hinted.
    pub async_promises: std::collections::HashSet<ExprId>,
    /// Async lambdas (desugared to plain ones returning a promise): they fit only function
    /// types returning a `Promise` in overload resolution.
    pub async_closures: std::collections::HashSet<FnId>,
    /// Functions that initialize classes' static fields; the entry function calls them first.
    pub static_inits: Vec<FnId>,
    /// File-based workers' modules (spec §10.2), worker id `i + 1` for index `i`: their
    /// top-level code runs in their own thread, not in the entry's.
    pub workers: Vec<FileId>,
    /// `new Worker(f)` appears somewhere: inline workers need an entry function.
    pub uses_inline_workers: bool,
    /// `@export("js")` / `@export("c")` functions (spec §12.3, §12.4).
    pub exports: Vec<Export>,
    /// Functions of `extern "C"` blocks (spec §12.1).
    pub externs: Vec<Extern>,
    /// Libraries `@link("name")` asks for.
    pub links: Vec<String>,
    /// Names the HIR doesn't keep, and where each is declared (use, declaration), for the
    /// language server's index: type names (types don't keep spans), `new C` and `S { … }`,
    /// imported names.
    pub name_refs: Vec<(Span, Span)>,
    /// Classes with field initializers: a hidden method that runs them on `this` (as the
    /// constructor does before its body) and the indices of the fields they set, for
    /// `JSON.parse` to fill a missing field from its initializer (#58).
    pub field_initializers: HashMap<StructId, (FnId, Vec<u32>)>,
    /// The core library's internal names that modules export under public ones
    /// (`__ClassDecl` → `ClassDecl`, from `std/meta`'s `export { __ClassDecl as ClassDecl }`),
    /// for the language server's hovers.
    pub public_names: HashMap<String, String>,
}

/// A function declared in an `extern "C"` block: calls go to the C symbol.
#[derive(Clone, Debug)]
pub struct Extern {
    pub func: FnId,
    pub symbol: String,
}

/// Who an exported function is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportAbi {
    Js,
    C,
}

/// An `@export(…)` function.
#[derive(Clone, Debug)]
pub struct Export {
    pub func: FnId,
    pub abi: ExportAbi,
    pub name: String,
    /// The decorator.
    pub span: Span,
}

#[derive(Debug)]
pub struct VariantDef {
    pub name: String,
    pub span: Span,
    /// Payload fields; empty for a unit variant like `Empty`.
    pub fields: Vec<FieldDef>,
    /// `Circle(r: f64)` (even with no fields, `Unit()`) as opposed to `Empty`.
    pub has_parens: bool,
}

#[derive(Debug)]
pub struct EnumDef {
    pub name: String,
    pub name_span: Span,
    pub variants: Vec<VariantDef>,
    /// What the enum stands for, if it wasn't declared with `enum`.
    pub origin: EnumOrigin,
    /// `implements Throwable`: its values can be thrown.
    pub throwable: bool,
    /// Methods (#51): functions whose first parameter is the value (`this`), called as
    /// `v.m(args)` like the core library's extensions of built-in types.
    pub methods: Vec<(String, FnId)>,
    /// Static methods (#51): plain functions, called as `Enum.m(args)`.
    pub statics: Vec<(String, FnId)>,
    /// Type parameters (`enum Opt<T>`, #51); `Ty::Param(Ty::enum_owner(id), i, _)` in the
    /// variants' fields.
    pub generics: Vec<TypeParam>,
    /// Interfaces it implements (other than `Throwable`), with their type arguments (#51).
    pub implements: Vec<(StructId, Vec<Ty>)>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum EnumOrigin {
    Declared,
    /// A union of these types: variant `i` holds member `i` in its one field.
    Union(Vec<Ty>),
    /// A discriminated object union: each variant is an object type whose field 0 is the
    /// discriminant (named here), set to the variant's name.
    Discriminated(String),
}

impl EnumDef {
    pub fn variant(&self, name: &str) -> Option<(u32, &VariantDef)> {
        self.variants
            .iter()
            .enumerate()
            .find(|(_, v)| v.name == name)
            .map(|(i, v)| (i as u32, v))
    }
}

impl VariantDef {
    pub fn field(&self, name: &str) -> Option<(usize, &FieldDef)> {
        self.fields.iter().enumerate().find(|(_, f)| f.name == name)
    }
}

#[derive(Debug)]
pub struct FieldDef {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
    /// Assigned before the constructor body runs (an initializer or a parameter property),
    /// or nullable (implicitly `null`).
    pub preassigned: bool,
    /// `readonly`: assigned only by constructors.
    pub readonly: bool,
    /// `@weak` (core library only, spec §9.3): a `C?` or `T[]?` field that doesn't keep its
    /// target alive; the collector sets it to `null` when the target is collected.
    pub weak: bool,
    /// `@ephemeron` (core library only, #72): traced only while the target of the object's
    /// `@weak` field is alive (a `WeakMap` entry's value); the collector clears it otherwise.
    pub ephemeron: bool,
    /// `@json.name("key")`: the field's key in JSON (spec §11.4).
    pub json_name: Option<String>,
}

/// A struct or a class (`is_class`). Classes share the id space so most member code is shared.
#[derive(Debug)]
pub struct StructDef {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<FieldDef>,
    /// Methods by name; each is a function whose `this` is set.
    pub methods: Vec<(String, FnId)>,
    pub is_class: bool,
    /// An interface: `methods` are its methods (inherited ones first), each a default
    /// implementation or (in `abstract_fns`) a stub.
    pub is_interface: bool,
    /// Interfaces this type implements directly (`implements`), or an interface extends.
    pub implements: Vec<StructId>,
    /// The type arguments each of `implements` is given (`implements Box<int>`), in order (#51).
    pub implements_args: Vec<Vec<Ty>>,
    /// The type arguments `extends` gives a generic base (`extends Base<int>`, #51), in this
    /// type's parameters.
    pub base_args: Vec<Ty>,
    /// Type parameters (`struct Pair<A, B>`); `Ty::Param(Ty::type_owner(id), i, _)` inside.
    pub generics: Vec<TypeParam>,
    /// The constructors (classes always have at least one, possibly synthesized), with
    /// their parameter types; overloads have different parameter types (#150).
    pub ctors: Vec<(FnId, Vec<Ty>)>,
    /// The class this one `extends`.
    pub base: Option<StructId>,
    pub is_abstract: bool,
    pub is_final: bool,
    /// Virtual method slots: the implementation in each slot, and slot numbers by name.
    pub vtable: Vec<FnId>,
    pub virtual_slots: Vec<(String, u32)>,
    /// Abstract methods (stubs that panic) and methods that can't be overridden further.
    pub abstract_fns: std::collections::HashSet<FnId>,
    /// Vtable slots whose method is `final` (can't be overridden further).
    pub final_slots: std::collections::HashSet<u32>,
    /// `protected` members (accessible in subclasses).
    pub protected: std::collections::HashSet<String>,
    /// Where each inherited member was declared (own members aren't listed).
    pub declared_in: HashMap<String, StructId>,
    /// `@pod struct`: plain data with a C layout (spec §9.1).
    pub pod: bool,
    /// Methods marked `readonly` (callable through `immutable`; they can't mutate `this`).
    pub readonly_methods: std::collections::HashSet<String>,
    pub getters: Vec<(String, FnId)>,
    pub setters: Vec<(String, FnId)>,
    pub static_fields: Vec<(String, GlobalId)>,
    pub static_methods: Vec<(String, FnId)>,
    /// `static get x()`: read as `Class.x`.
    pub static_getters: Vec<(String, FnId)>,
    /// Class members that aren't `public`/`protected` (classes are private by default).
    pub private: std::collections::HashSet<String>,
    /// The decorators on the declaration (kept for reflection, spec §11.3): each one's name
    /// and its arguments' source text.
    pub decorators: Vec<(String, Vec<String>)>,
    /// The same for its fields and methods, by name (#54).
    pub member_decorators: HashMap<String, Vec<(String, Vec<String>)>>,
}

impl StructDef {
    pub fn new(name: String, name_span: Span, is_class: bool) -> StructDef {
        StructDef {
            name,
            name_span,
            fields: Vec::new(),
            methods: Vec::new(),
            is_class,
            pod: false,
            is_interface: false,
            implements: Vec::new(),
            implements_args: Vec::new(),
            base_args: Vec::new(),
            generics: Vec::new(),
            ctors: Vec::new(),
            base: None,
            is_abstract: false,
            is_final: false,
            vtable: Vec::new(),
            virtual_slots: Vec::new(),
            abstract_fns: Default::default(),
            final_slots: Default::default(),
            protected: Default::default(),
            declared_in: HashMap::new(),
            member_decorators: HashMap::new(),
            readonly_methods: Default::default(),
            getters: Vec::new(),
            setters: Vec::new(),
            static_fields: Vec::new(),
            static_methods: Vec::new(),
            static_getters: Vec::new(),
            private: Default::default(),
            decorators: Vec::new(),
        }
    }

    pub fn field(&self, name: &str) -> Option<(usize, &FieldDef)> {
        self.fields.iter().enumerate().find(|(_, f)| f.name == name)
    }

    pub fn method(&self, name: &str) -> Option<FnId> {
        find(&self.methods, name)
    }

    /// Every method with this name (operators can be overloaded by operand type).
    pub fn methods_named(&self, name: &str) -> Vec<FnId> {
        self.methods
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, f)| *f)
            .collect()
    }

    pub fn getter(&self, name: &str) -> Option<FnId> {
        find(&self.getters, name)
    }

    pub fn setter(&self, name: &str) -> Option<FnId> {
        find(&self.setters, name)
    }

    pub fn static_field(&self, name: &str) -> Option<GlobalId> {
        self.static_fields
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, g)| *g)
    }

    /// Every static method with this name (overloads).
    pub fn static_methods_named(&self, name: &str) -> Vec<FnId> {
        self.static_methods
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, f)| *f)
            .collect()
    }

    pub fn static_method(&self, name: &str) -> Option<FnId> {
        find(&self.static_methods, name)
    }

    /// Whether code outside the class may use member `name`.
    pub fn is_public(&self, name: &str) -> bool {
        !self.private.contains(name) && !self.protected.contains(name)
    }

    /// The type as seen inside its own declaration: its parameters as the arguments.
    pub fn self_ty(&self, id: StructId) -> Ty {
        let owner = Ty::type_owner(id);
        let args: std::sync::Arc<[Ty]> = self
            .generics
            .iter()
            .enumerate()
            .map(|(i, p)| Ty::Param(owner, i as u32, p.name.as_str().into()))
            .collect();
        self.ty_with(id, args)
    }

    /// The type with these type arguments.
    pub fn ty_with(&self, id: StructId, args: std::sync::Arc<[Ty]>) -> Ty {
        let name: std::sync::Arc<str> = self.name.as_str().into();
        if self.is_class {
            Ty::Class(id, name, args)
        } else if self.is_interface {
            Ty::Iface(id, name, args)
        } else {
            Ty::Struct(id, name, args)
        }
    }

    /// A field's type for a value of type `of` (substituting the type arguments).
    pub fn field_ty(&self, id: StructId, i: usize, of: &Ty) -> Ty {
        self.fields[i].ty.subst(Ty::type_owner(id), of.type_args())
    }

    /// The vtable slot of method `m` (its implementation in this class), if it's virtual. With
    /// overloads, several slots share a name, so a method is found by its id (#153).
    pub fn slot_of(&self, m: FnId) -> Option<u32> {
        self.vtable.iter().position(|f| *f == m).map(|i| i as u32)
    }

    pub fn virtual_slot(&self, name: &str) -> Option<u32> {
        self.virtual_slots
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, s)| *s)
    }

    /// The constructor taking `n` arguments.
    pub fn ctor_with(&self, n: usize) -> Option<FnId> {
        self.ctors
            .iter()
            .find(|(_, ps)| ps.len() == n)
            .map(|(f, _)| *f)
    }
}

fn find(list: &[(String, FnId)], name: &str) -> Option<FnId> {
    list.iter().find(|(n, _)| n == name).map(|(_, f)| *f)
}

impl Program {
    pub fn func(&self, id: FnId) -> &Function {
        &self.fns[id.0 as usize]
    }

    pub fn global(&self, id: GlobalId) -> &Binding {
        &self.globals[id.0 as usize]
    }

    /// Whether values of `t` may hold references (what the collector traces; type parameters
    /// may).
    pub fn holds_refs(&self, t: &Ty) -> bool {
        match t {
            Ty::Str
            | Ty::Array(_)
            | Ty::Class(..)
            | Ty::Iface(..)
            | Ty::Fn(..)
            | Ty::Ref(_)
            | Ty::Param(..) => true,
            Ty::Nullable(t) | Ty::Fixed(t, _) => self.holds_refs(t),
            Ty::Tuple(ts) => ts.iter().any(|t| self.holds_refs(t)),
            Ty::Struct(sid, _, args) => self
                .struct_def(*sid)
                .fields
                .iter()
                .any(|f| self.holds_refs(&f.ty.subst(Ty::type_owner(*sid), args))),
            Ty::Enum(eid, _, _) | Ty::Union(eid, _) | Ty::Variant(eid, _, _) => self.enums
                [eid.0 as usize]
                .variants
                .iter()
                .any(|v| v.fields.iter().any(|f| self.holds_refs(&f.ty))),
            Ty::Lits(b, _) | Ty::Distinct(_, _, b) | Ty::Immutable(b) => self.holds_refs(b),
            _ => false,
        }
    }

    pub fn struct_def(&self, id: StructId) -> &StructDef {
        &self.structs[id.0 as usize]
    }

    /// The lightweight throwable types (structs implementing `Throwable`, throwable enums), in
    /// a fixed order: a thrown value's runtime tag is its index + 1 (0 is an `Error` object).
    pub fn throwables(&self) -> Vec<Ty> {
        let mut out = Vec::new();
        if let Some(t) = self.throwable_iface {
            for (i, s) in self.structs.iter().enumerate() {
                if !s.is_class
                    && !s.is_interface
                    && s.generics.is_empty()
                    && s.implements.contains(&t)
                {
                    out.push(
                        self.struct_def(StructId(i as u32))
                            .self_ty(StructId(i as u32)),
                    );
                }
            }
        }
        for (i, e) in self.enums.iter().enumerate() {
            if e.throwable {
                out.push(self.enum_ty(EnumId(i as u32)));
            }
        }
        out
    }

    /// A lightweight throwable type's runtime tag.
    pub fn throw_tag(&self, t: &Ty) -> Option<u32> {
        self.throwables()
            .iter()
            .position(|x| x == t)
            .map(|i| i as u32 + 1)
    }

    pub fn enum_def(&self, id: EnumId) -> &EnumDef {
        &self.enums[id.0 as usize]
    }

    pub fn enum_ty(&self, id: EnumId) -> Ty {
        let d = &self.enums[id.0 as usize];
        let owner = Ty::enum_owner(id);
        Ty::Enum(
            id,
            d.name.as_str().into(),
            d.generics
                .iter()
                .enumerate()
                .map(|(i, g)| Ty::Param(owner, i as u32, g.name.as_str().into()))
                .collect(),
        )
    }

    /// Whether type `sid` (a struct, class or interface) conforms to interface `iface`:
    /// directly, through a base class, or through interface inheritance.
    /// The type arguments of interface `iface` as enum `eid` implements it (directly or
    /// through the interfaces those extend), `None` when it doesn't (#51).
    pub fn enum_iface_args(&self, eid: EnumId, iface: StructId) -> Option<Vec<Ty>> {
        for (i, args) in &self.enums[eid.0 as usize].implements {
            if let Some(inner) = self.iface_args(*i, iface) {
                let owner = Ty::type_owner(*i);
                return Some(inner.iter().map(|t| t.subst(owner, args)).collect());
            }
        }
        None
    }

    pub fn implements(&self, sid: StructId, iface: StructId) -> bool {
        if sid == iface {
            return true;
        }
        let d = &self.structs[sid.0 as usize];
        d.implements.iter().any(|i| self.implements(*i, iface))
            || d.base.is_some_and(|b| self.implements(b, iface))
    }

    /// The type arguments of the interface `iface` as `sid` implements it (through the
    /// interfaces it extends too): `[int]` for `class C implements Box<int>`, `None` when it
    /// doesn't (#51).
    pub fn iface_args(&self, sid: StructId, iface: StructId) -> Option<Vec<Ty>> {
        if sid == iface {
            let owner = Ty::type_owner(sid);
            return Some(
                self.structs[sid.0 as usize]
                    .generics
                    .iter()
                    .enumerate()
                    .map(|(i, p)| Ty::Param(owner, i as u32, p.name.as_str().into()))
                    .collect(),
            );
        }
        let d = &self.structs[sid.0 as usize];
        for (k, i) in d.implements.iter().enumerate() {
            if let Some(inner) = self.iface_args(*i, iface) {
                let args = d.implements_args.get(k).cloned().unwrap_or_default();
                let owner = Ty::type_owner(*i);
                return Some(inner.iter().map(|t| t.subst(owner, &args)).collect());
            }
        }
        d.base.and_then(|b| {
            let inner = self.iface_args(b, iface)?;
            Some(
                inner
                    .iter()
                    .map(|t| t.subst(Ty::type_owner(b), &d.base_args))
                    .collect(),
            )
        })
    }

    /// The type arguments of the ancestor class `anc` as class `sid` (in its own parameters)
    /// sees it: `[int]` for `class S extends Base<int>` (#51); `None` when it isn't one.
    pub fn base_args_of(&self, sid: StructId, anc: StructId) -> Option<Vec<Ty>> {
        let d = &self.structs[sid.0 as usize];
        if sid == anc {
            let owner = Ty::type_owner(sid);
            return Some(
                d.generics
                    .iter()
                    .enumerate()
                    .map(|(i, p)| Ty::Param(owner, i as u32, p.name.as_str().into()))
                    .collect(),
            );
        }
        let b = d.base?;
        let inner = self.base_args_of(b, anc)?;
        Some(
            inner
                .iter()
                .map(|t| t.subst(Ty::type_owner(b), &d.base_args))
                .collect(),
        )
    }

    /// How `sid<xs>` sees the type parameters of the generic interface that declares `ifn`
    /// (the owner whose parameters to replace, and with what), `None` when that interface isn't
    /// generic (#51). Inherited interface methods are typed with their own interface's
    /// parameters, so `Named extends Box<string>` gives `Box.get` `T = string`.
    pub fn method_subst(&self, sid: StructId, xs: &[Ty], ifn: FnId) -> Option<(u32, Vec<Ty>)> {
        let f = self.func(ifn);
        let k = f.this.map(|t| t.1).or(f.owner)?;
        if self.structs[k.0 as usize].generics.is_empty() {
            return None;
        }
        let args = self.iface_args(sid, k)?;
        // (No `xs`: as `sid`'s own code sees it, its type parameters stay.)
        if xs.is_empty() {
            return Some((Ty::type_owner(k), args));
        }
        let own = Ty::type_owner(sid);
        Some((
            Ty::type_owner(k),
            args.iter().map(|t| t.subst(own, xs)).collect(),
        ))
    }

    /// The bounds of type parameter `t` (none for other types).
    pub fn param_bounds(&self, t: &Ty) -> &[Bound] {
        let Ty::Param(owner, i, _) = t else {
            return &[];
        };
        let generics = if let Some(e) = Ty::owner_enum(*owner) {
            &self.enums[e.0 as usize].generics
        } else if owner & 0x8000_0000 != 0 {
            &self.structs[(owner & 0x7fff_ffff) as usize].generics
        } else {
            &self.func(FnId(*owner)).generics
        };
        generics.get(*i as usize).map_or(&[][..], |g| &g.bounds[..])
    }

    /// The type arguments of `owner`, a type or the base class of it that a member comes from, for
    /// a value of type `recv`.
    pub fn owner_args(&self, recv: &Ty, owner: StructId) -> Vec<Ty> {
        let args = recv.type_args();
        match recv {
            Ty::Class(sid, ..) if *sid != owner => self
                .base_args_of(*sid, owner)
                .unwrap_or_default()
                .iter()
                .map(|t| t.subst(Ty::type_owner(*sid), args))
                .collect(),
            _ => args.to_vec(),
        }
    }

    /// Whether `sid` is the core library's `Map`.
    pub fn is_core_map(&self, sid: StructId) -> bool {
        let d = &self.structs[sid.0 as usize];
        d.name == "Map" && self.prelude_files.contains(&d.name_span.file)
    }

    /// Whether `sid` is one of the core library's classes that only give out values of their type
    /// parameters.
    pub fn only_gives(&self, sid: StructId) -> bool {
        let d = &self.structs[sid.0 as usize];
        matches!(&*d.name, "Promise" | "Iterator" | "AsyncIterator")
            && self.prelude_files.contains(&d.name_span.file)
    }

    /// `K` and `V` when `t` is a core `Map<K, V>`.
    pub fn map_args<'a>(&self, t: &'a Ty) -> Option<(&'a Ty, &'a Ty)> {
        match t {
            Ty::Class(sid, _, args) if self.is_core_map(*sid) => Some((&args[0], &args[1])),
            _ => None,
        }
    }

    /// Whether class `sub` is `sup` or inherits from it.
    pub fn is_subclass(&self, mut sub: StructId, sup: StructId) -> bool {
        loop {
            if sub == sup {
                return true;
            }
            match self.structs[sub.0 as usize].base {
                Some(b) => sub = b,
                None => return false,
            }
        }
    }

    pub fn struct_ty(&self, id: StructId) -> Ty {
        self.structs[id.0 as usize].self_ty(id)
    }

    pub fn expr_count(&self) -> usize {
        self.expr_spans.len()
    }
}

/// A local variable, parameter or global.
#[derive(Debug, Clone)]
pub struct Binding {
    pub name: String,
    pub mutable: bool,
    /// The declared type, if any.
    pub ty: Option<Ty>,
    pub span: Span,
    /// Lives in a heap cell (the local holds a reference to it): a `let` that a closure
    /// captures, or a closure's reference to such a variable.
    pub boxed: bool,
}

#[derive(Debug)]
pub struct Function {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<LocalId>,
    pub ret: Option<Ty>,
    /// Span of the return type annotation, for messages.
    pub ret_span: Option<Span>,
    pub locals: Vec<Binding>,
    pub body: Block,
    pub span: Span,
    pub is_entry: bool,
    /// `unsafe function`: its body may use unsafe operations, and calls of it need `unsafe`.
    pub is_unsafe: bool,
    /// For methods: the `this` local and its struct or class. A struct's `this` is passed by
    /// reference, a class's is the object reference.
    pub this: Option<(LocalId, StructId)>,
    /// The struct or class whose code this is (methods, constructors, static members): it
    /// may use the type's private members.
    pub owner: Option<StructId>,
    /// Type parameters (`function max<T extends …>`); `Ty::Param(this fn, i, _)` in the body.
    pub generics: Vec<TypeParam>,
    /// A closure (arrow or function expression): what it captures, and the function it's in.
    pub closure: Option<ClosureInfo>,
    /// Each parameter's default (`p = 1`, and `null` for `p?: T`), evaluated in the callee
    /// (it may use earlier parameters) when the caller leaves the parameter out.
    pub defaults: Vec<Option<Expr>>,
    /// The last parameter is a rest parameter (`...xs: T[]`).
    pub rest: bool,
    /// A C variadic extern (`function printf(fmt: string, ...): c_int`, spec §12.1).
    pub c_variadic: bool,
    /// The `throws` clause: the error classes the function may throw.
    pub throws: Vec<Ty>,
    /// No `throws` clause, and the function may leave it out: the type checker infers what
    /// it throws (lambdas, non-exported top-level functions).
    pub infer_throws: bool,
    /// The step function of a generator (`function*`): its locals and resume point live in
    /// its environment, and `yield v` returns `v` from one call.
    pub generator: bool,
}

#[derive(Debug, Clone)]
pub struct ClosureInfo {
    pub parent: FnId,
    pub captures: Vec<Capture>,
}

/// A variable of the enclosing function that a closure uses: copied (`const`) or shared
/// through its box (`let`).
#[derive(Debug, Clone)]
pub struct Capture {
    pub outer: LocalId,
    pub inner: LocalId,
    pub by_ref: bool,
}

/// What `T.member` asks about a type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeMember {
    Name,
    Kind,
    Fields,
    Methods,
}

impl TypeMember {
    pub fn from_name(n: &str) -> Option<TypeMember> {
        Some(match n {
            "name" => TypeMember::Name,
            "kind" => TypeMember::Kind,
            "fields" => TypeMember::Fields,
            "methods" => TypeMember::Methods,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone)]
pub struct TypeParam {
    pub name: String,
    pub span: Span,
    pub bounds: Vec<Bound>,
    /// The type arguments of its generic interface bounds (`B extends Box<T>`: `Box`, `[T]`),
    /// for calls of their methods on a `B` (#51).
    pub iface_args: Vec<(StructId, Vec<Ty>)>,
    /// `T = i64`: used when a type is written without its arguments.
    pub default: Option<Ty>,
    /// `comptime N: i32`: a constant of this type, not a type (the argument is a literal
    /// type such as `4`; spec §11.1).
    pub comptime: Option<Ty>,
    /// A `comptime n: i32` value parameter: the index of the parameter whose (constant)
    /// argument decides this hidden type parameter.
    pub value_param: Option<usize>,
    /// A `comptime` parameter used as an array length (it can't be negative).
    pub is_len: bool,
}

/// What a type argument must provide.
#[derive(Debug, Clone, PartialEq)]
pub enum Bound {
    /// Implements this interface.
    Iface(StructId),
    /// The built-in `Comparable<T>`: `compareTo(o: T): i32` (numbers, chars, strings).
    Comparable,
    /// The built-in `Equatable<T>`: `==` / `equals(o: T): bool`.
    Equatable,
    /// `E extends Error`: an error class, or `never` (throws nothing).
    Error,
    /// The built-in `Hashable<T>`: `hashCode(): u64` plus `==` (keys of `Map`, `Set`).
    Hashable,
    /// `T extends object`: a class or an array, i.e. a reference to a heap object (the targets
    /// of `WeakRef`, the keys of `WeakMap`).
    Object,
    /// `T extends Sendable`: can be sent to a worker (deep-copied; spec §10.3).
    Sendable,
}

impl Function {
    pub fn local(&self, id: LocalId) -> &Binding {
        &self.locals[id.0 as usize]
    }
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The last expression when it has no trailing `;`: the block's value.
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        var: Var,
        init: Option<Expr>,
        span: Span,
    },
    Expr(Expr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Var {
    Local(LocalId),
    Global(GlobalId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Print,
    Println,
    Assert,
    Panic,
    /// The collector's intrinsics (`std/gc` wraps them, spec §9.2).
    GcCollect,
    GcCollectYoung,
    GcPause,
    GcResume,
    GcDumpRoots,
    /// `__gc_stat(i)`: statistic `i` (the `GcStats` fields in order).
    GcStat,
    /// `__ref_id(x)`: an object's (or array's) identity as an int (its address natively), for
    /// `WeakMap`. Unique among live objects.
    RefId,
    /// What a promise keeps of a value thrown in async code (#52), per instance of its `E`:
    /// `__thrown_tag(e)` its exception tag (0 for an `Error`), `__thrown_raw(e)` an `Error`
    /// value as an `Error`, `__thrown_text(e)` a throwable's message (its `message()`, an
    /// enum's form). Lowered inline.
    ThrownTag,
    ThrownRaw,
    ThrownText,
    /// `__identical(a, b)`: whether two values of a type are the same value (spec §16.2): the
    /// same reference for classes, arrays, maps and functions, the same value for primitives and
    /// strings, field by field for structs. Never calls `equals`. Lowered to comparisons.
    Identical,
    /// `__reactivity_on()`: whether the program's own code uses reactive state (spec §16.6),
    /// a constant: the core library's deep-reactivity hooks are folded away without it.
    ReactivityOn,
    /// Opening and closing a scoped arena (lowering emits them around `arena { … }`).
    ArenaEnter,
    ArenaExit,
    /// `pikoc test --coverage`: counter `id` of `count` (constant `int`s) was reached once more.
    /// Only the coverage pass emits it (#70).
    CovHit,
    /// Closing an arena while an exception leaves it: what the pending exception reaches in
    /// the arena is first copied to the heap.
    ArenaExitRescue,
    /// `__raw_arena_new(capacity)` / `__raw_arena_free(arena)`: the `Arena` object's memory
    /// (an opaque int).
    RawArenaNew,
    RawArenaFree,
    /// `__clock_ms()`: a monotonic clock in milliseconds (the event loop's timers).
    ClockMs,
    /// `__parse_f64(text)`: the nearest `f64` to a decimal number's text (JSON numbers;
    /// `NaN` if it isn't one).
    ParseF64,
    /// `__math(op, x, y)`: a floating-point library function (`Math`'s, by number).
    Math,
    /// `__catch_panic(f)`: runs `f`; a panic inside it ends there, giving its message
    /// (`null` when `f` returns). For `std/test`'s `toPanic`.
    CatchPanic,
    /// The message of the panic a `__catch_panic` handler stopped (MIR only).
    PanicTaken,
    /// `__loop_wait(ms)`: blocks for up to `ms` milliseconds waiting for events (none yet
    /// but timeouts).
    LoopWait,
    /// Workers (spec §10.2): `__worker_op(op, arg): int` (see `pikoc_worker_op`),
    /// `__worker_post(handle, value)` (deep-copies a Sendable value), `__worker_error(handle)`.
    WorkerOp,
    WorkerPost,
    WorkerError,
    /// `__buf_op(op, a, b, c): int`: `ArrayBuffer`s' off-heap memory (see `pikoc_buf_op`).
    BufOp,
    /// `__zlib_op(op, a, b, c): int`: raw DEFLATE streams (`pikoc_zlib_op`, #67); 0 from op 41
    /// where there are none (WasmGC).
    ZlibOp,
    /// `__io(op, a, b, c, s, t): int`: file-system jobs (`pikoc_io`, spec §13.4);
    /// `__io_text(job): string` a finished job's text.
    Io,
    IoText,
    /// `__comptime_info(k)`: a fact about the build (comptime only): the target's os, arch
    /// and triple, then the build mode.
    ComptimeInfo,
    /// `comptime.readFile(path)`: a file under the package root (comptime only).
    ComptimeReadFile,
    /// `__meta_emit(decl, kind, a, b)`: a decorator's request (comptime only; `std/meta`).
    MetaEmit,
}

/// The global built-in functions a program can call (implemented by the compiler, so they
/// have no pikoc declaration): name, signature and documentation (Markdown), for the language
/// server and `pikoc doc`.
pub const BUILTIN_DOCS: &[(&str, &str, &str)] = &[
    (
        "print",
        "function print(value): void",
        "Writes `value`'s string form to standard output, without a newline.\n\n\
Anything with a string form can be printed: numbers, `bool`, `char`, strings, class instances \
(their `toString()`, or `Name (field = value, …)`) and nullable ones of these (`null`). For other \
values, build the text first: `print(xs.join(\", \"))`, `` print(`${p.x}, ${p.y}`) ``.\n\n@example\n```ts\nprint(\"a\")\nprint(1)\nprintln()   // a1\n```",
    ),
    (
        "println",
        "function println(value?): void",
        "Writes `value`'s string form and a newline to standard output; without an argument, just \
the newline.\n\n\
Anything with a string form can be printed: numbers, `bool`, `char`, strings, class instances \
(their `toString()`, or `Name (field = value, …)`) and nullable ones of these (`null`). To print \
several values, use a template: `` println(`${a} ${b}`) ``.\n\n@example\n```ts\nprintln(\"hello\")   // hello\nprintln(42)        // 42\nprintln()          // an empty line\n```",
    ),
    (
        "assert",
        "function assert(cond: bool, message?: string): void",
        "Panics when `cond` is false, with `message` (or `assertion failed`) and where the \
assertion is.\n\n\
A panic means a bug: it can't be caught, runs `finally` blocks while unwinding, and on the main \
thread ends the process (exit code 101) with the message and a stack trace. For failures a \
caller should handle, throw an error instead.\n\n@example\n```ts\nconst xs = [1, 2, 3]\nassert(xs.length == 3, \"three elements\")\nprintln(\"ok\")   // ok\n```",
    ),
    (
        "panic",
        "function panic(message: string): never",
        "Stops the current thread with `message`: a bug, not an error to handle.\n\n\
A panic can't be caught, runs `finally` blocks while unwinding, and on the main thread ends the \
process (exit code 101) with the message and a stack trace; in a worker, the parent gets a \
`WorkerPanicked` error. For failures a caller should handle, throw an error instead.\n\n@example\n```ts\nfunction at(xs: int[], i: int): int {\n  if (i >= xs.length) panic(`no element ${i}`)\n  xs[i]\n}\nprintln(at([1, 2], 1))   // 2\n```",
    ),
];

/// The members of built-in types the type checker implements itself (the others are the core
/// library's `__Array_…`/`__String_…` functions): the type (`Array`, `String`, `Fixed`), the
/// name, the signature and the documentation (Markdown).
pub const BUILTIN_MEMBER_DOCS: &[(&str, &str, &str, &str)] = &[
    (
        "Array",
        "length",
        "(property) length: i64",
        "How many elements the array has.\n\n@example\n```ts\nconst xs = [1, 2, 3]\nprintln(xs.length)   // 3\n```",
    ),
    (
        "Array",
        "push",
        "(method) Array.push(...values: T): void",
        "Appends `values` to the end of the array, in order.\n\n@example\n```ts\nconst xs: int[] = []\nxs.push(1)\nxs.push(2, 3)\nprintln(xs.join(\", \"))   // 1, 2, 3\n```",
    ),
    (
        "Array",
        "pop",
        "(method) Array.pop(): T?",
        "Removes the last element and returns it; `null` (and nothing changes) when the array is \
empty.\n\n@example\n```ts\nconst xs = [1, 2]\nprintln(xs.pop())     // 2\nprintln(xs.length)    // 1\n```",
    ),
    (
        "String",
        "length",
        "(property) length: i64",
        "How many code points the string has (as `s[i]` and the string methods count).\n\n@example\n```ts\nprintln(\"héllo\".length)   // 5\n```",
    ),
    (
        "String",
        "slice",
        "(method) String.slice(start: i64, end?: i64): string",
        "The part of the string from code point `start` up to (not including) `end`, or to the \
end. Negative indices count from the end; both are clamped to the string.\n\n@example\n```ts\nconst s = \"hello world\"\nprintln(s.slice(0, 5))   // hello\nprintln(s.slice(-5))     // world\n```",
    ),
    (
        "Fixed",
        "length",
        "(property) length: i64",
        "How many elements the fixed-size array has (part of its type).\n\n@example\n```ts\nconst grid: [u8; 16] = [0; 16]\nprintln(grid.length)   // 16\n```",
    ),
];

impl Builtin {
    /// [`BUILTIN_DOCS`]' entry for a built-in a program can call.
    pub fn docs(self) -> Option<(&'static str, &'static str)> {
        BUILTIN_DOCS
            .iter()
            .find(|(n, ..)| *n == self.name())
            .map(|&(_, sig, docs)| (sig, docs))
    }

    pub fn name(self) -> &'static str {
        match self {
            Builtin::Print => "print",
            Builtin::Println => "println",
            Builtin::Assert => "assert",
            Builtin::Panic => "panic",
            Builtin::GcCollect => "__gc_collect",
            Builtin::GcCollectYoung => "__gc_collect_young",
            Builtin::GcPause => "__gc_pause",
            Builtin::GcResume => "__gc_resume",
            Builtin::GcDumpRoots => "__gc_dump_roots",
            Builtin::GcStat => "__gc_stat",
            Builtin::RefId => "__ref_id",
            Builtin::Identical => "__identical",
            Builtin::ThrownTag => "__thrown_tag",
            Builtin::ThrownRaw => "__thrown_raw",
            Builtin::ThrownText => "__thrown_text",
            Builtin::ReactivityOn => "__reactivity_on",
            Builtin::ArenaEnter => "<arena enter>",
            Builtin::ArenaExit => "<arena exit>",
            Builtin::CovHit => "<coverage hit>",
            Builtin::ArenaExitRescue => "<arena exit, rescuing the exception>",
            Builtin::RawArenaNew => "__raw_arena_new",
            Builtin::RawArenaFree => "__raw_arena_free",
            Builtin::ClockMs => "__clock_ms",
            Builtin::ParseF64 => "__parse_f64",
            Builtin::Math => "__math",
            Builtin::CatchPanic => "__catch_panic",
            Builtin::PanicTaken => "__panic_taken",
            Builtin::LoopWait => "__loop_wait",
            Builtin::WorkerOp => "__worker_op",
            Builtin::WorkerPost => "__worker_post",
            Builtin::WorkerError => "__worker_error",
            Builtin::BufOp => "__buf_op",
            Builtin::ZlibOp => "__zlib_op",
            Builtin::Io => "__io",
            Builtin::IoText => "__io_text",
            Builtin::ComptimeInfo => "__comptime_info",
            Builtin::ComptimeReadFile => "__comptime_read_file",
            Builtin::MetaEmit => "__meta_emit",
        }
    }

    pub fn from_name(name: &str) -> Option<Builtin> {
        Some(match name {
            "print" => Builtin::Print,
            "println" => Builtin::Println,
            "assert" => Builtin::Assert,
            "panic" => Builtin::Panic,
            "__gc_collect" => Builtin::GcCollect,
            "__gc_collect_young" => Builtin::GcCollectYoung,
            "__gc_pause" => Builtin::GcPause,
            "__gc_resume" => Builtin::GcResume,
            "__gc_dump_roots" => Builtin::GcDumpRoots,
            "__gc_stat" => Builtin::GcStat,
            "__ref_id" => Builtin::RefId,
            "__identical" => Builtin::Identical,
            "__thrown_tag" => Builtin::ThrownTag,
            "__thrown_raw" => Builtin::ThrownRaw,
            "__thrown_text" => Builtin::ThrownText,
            "__reactivity_on" => Builtin::ReactivityOn,
            "__raw_arena_new" => Builtin::RawArenaNew,
            "__raw_arena_free" => Builtin::RawArenaFree,
            "__clock_ms" => Builtin::ClockMs,
            "__parse_f64" => Builtin::ParseF64,
            "__math" => Builtin::Math,
            "__catch_panic" => Builtin::CatchPanic,
            "__loop_wait" => Builtin::LoopWait,
            "__worker_op" => Builtin::WorkerOp,
            "__worker_post" => Builtin::WorkerPost,
            "__worker_error" => Builtin::WorkerError,
            "__buf_op" => Builtin::BufOp,
            "__zlib_op" => Builtin::ZlibOp,
            "__io" => Builtin::Io,
            "__io_text" => Builtin::IoText,
            "__comptime_info" => Builtin::ComptimeInfo,
            "__comptime_read_file" => Builtin::ComptimeReadFile,
            "__meta_emit" => Builtin::MetaEmit,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub id: ExprId,
    pub kind: ExprKind,
    pub span: Span,
}

/// The target of an assignment or `++`/`--`.
#[derive(Debug, Clone)]
pub enum Target {
    Var(Var),
    /// `object.name = …`; `id` keys the field index in the type checker's results.
    Field {
        id: ExprId,
        object: Box<Expr>,
        name: String,
        name_span: Span,
    },
    /// `object[index] = …` (arrays, fixed arrays, tuples with a constant index).
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
}

#[derive(Debug, Clone)]
pub struct FieldInit {
    /// The field name, or a map literal's constant key (empty for computed keys and spreads).
    pub name: String,
    /// The name or key; the whole `[key]` or `...m` for the other kinds.
    pub name_span: Span,
    pub value: Expr,
    pub key: InitKey,
}

/// How an object literal entry names its key.
#[derive(Debug, Clone)]
pub enum InitKey {
    /// `x: v` or `x`: a struct field, or a `string` key of a map literal.
    Name,
    /// `"x": v`: only map literals.
    Str,
    /// `[k]: v`: only map literals.
    Computed(Expr),
    /// `...m` (`value` is `m`): only map literals.
    Spread,
}

impl FieldInit {
    /// The entry's expressions in evaluation order (key first).
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let key = match &self.key {
            InitKey::Computed(k) => Some(k),
            _ => None,
        };
        key.into_iter().chain(std::iter::once(&self.value))
    }
}

/// An argument of a variant constructor: `Circle(r: 1)` or `Rect(2, 3)`.
#[derive(Debug, Clone)]
pub struct VariantArg {
    pub name: Option<(String, Span)>,
    pub value: Expr,
}

#[derive(Debug, Clone)]
pub struct Pattern {
    /// Keys the type checker's results (shares the expression id space).
    pub id: ExprId,
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum LitPat {
    /// The value, already negated for `-1`.
    Int(i128),
    Float(f64),
    Str(String),
    Bool(bool),
    Null,
}

#[derive(Debug, Clone)]
pub enum VariantPatArgs {
    /// `Empty` (also matches a payload variant, ignoring its fields).
    None,
    Positional(Vec<Pattern>),
    /// `Circle { r }`, `Circle { r: 0 }`: unnamed fields are wildcards.
    Named(Vec<FieldPat>),
}

#[derive(Debug, Clone)]
pub struct FieldPat {
    pub name: String,
    pub name_span: Span,
    pub pat: Pattern,
}

#[derive(Debug, Clone)]
pub enum PatKind {
    Wild,
    Bind(LocalId),
    Lit(LitPat),
    /// An enum variant. `enum_` is `None` when unqualified (`Circle(r)`): the scrutinee's type
    /// says which enum.
    Variant {
        enum_: Option<EnumId>,
        name: String,
        name_span: Span,
        args: VariantPatArgs,
    },
    /// `Point { x: 0, y }`: unnamed fields are wildcards.
    Struct {
        sid: StructId,
        fields: Vec<FieldPat>,
    },
    /// `a | b`: every alternative binds the same names (to the same locals).
    Or(Vec<Pattern>),
    /// `300..400` (exclusive), over integers or chars.
    Range(LitPat, LitPat),
    /// `[a, b]`, `[first, ...rest]`, `[...init, last]`: tuples, fixed and growable arrays.
    /// `rest` is `None` without `...`, `Some(None)` for an unnamed `...`.
    Slice {
        prefix: Vec<Pattern>,
        rest: Option<Option<LocalId>>,
        suffix: Vec<Pattern>,
    },
    /// `c as Rect { w, h }`: binds the whole value too.
    As(LocalId, Box<Pattern>),
    /// `s: string`, `p: Point { x }`, or a bare type name (`x is string`).
    Type {
        ty: Ty,
        bind: Option<LocalId>,
        fields: Option<Vec<FieldPat>>,
    },
}

impl Pattern {
    /// Whether matching a `T?` value tests that it isn't null and looks at the `T`: every
    /// pattern except `_`, bindings, `null`, or-patterns (each alternative decides) and type
    /// tests for the `T?` itself.
    pub fn looks_inside(&self, scrutinee: &Ty) -> bool {
        let Ty::Nullable(inner) = scrutinee else {
            return false;
        };
        match &self.kind {
            PatKind::Wild | PatKind::Bind(_) | PatKind::Lit(LitPat::Null) | PatKind::Or(_) => false,
            PatKind::As(_, p) => p.looks_inside(scrutinee),
            // A test for a non-nullable type never matches null.
            PatKind::Type { ty, .. } => {
                let _ = inner;
                !matches!(ty, Ty::Nullable(_))
            }
            _ => true,
        }
    }
}

/// `catch (e: IoError { path }) body`: the pattern matches the thrown error.
#[derive(Debug, Clone)]
pub struct CatchClause {
    pub pat: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub pat: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TemplatePart {
    pub expr: Expr,
    pub spec: Option<String>,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(u64, Option<NumSuffix>),
    Float(f64, Option<NumSuffix>),
    Str(String),
    Bool(bool),
    Null,
    Var(Var),
    Fn(FnId),
    /// A top-level function's address, as a C function pointer (`extern "C" (…) => R`; only
    /// as an argument of an extern function).
    FnAddr(FnId),
    Builtin(Builtin),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `target = value` / `target op= value`.
    Assign {
        op: Option<BinOp>,
        target: Target,
        value: Box<Expr>,
    },
    /// `++x`, `p.x--`, …
    IncDec {
        target: Target,
        inc: bool,
        prefix: bool,
    },
    /// `new C(args)`
    New {
        class: StructId,
        args: Vec<Expr>,
        /// `new Stack<i64>()`; empty to infer them.
        type_args: Vec<Ty>,
    },
    /// `super(args)` / `this(args)` at the start of a constructor: runs a constructor of
    /// `class` (the base, or this class) on `this`.
    CtorCall {
        class: StructId,
        args: Vec<Expr>,
    },
    /// `super.method(args)`: a static call of the base class's implementation on `this`.
    SuperCall {
        method: FnId,
        args: Vec<Expr>,
    },
    /// `expr instanceof C`
    InstanceOf {
        expr: Box<Expr>,
        /// The class, with its type arguments.
        class: Ty,
    },
    /// `const { a, ...rest } = object`: the fields of `object` (a struct or a class instance)
    /// other than `without`, as an anonymous object (#53).
    RestOf {
        object: Box<Expr>,
        without: Vec<String>,
    },
    /// `Point { x: 1, y }` (`ty` given) or `{ x: 1, y }` (struct taken from the expected type).
    Object {
        ty: Option<StructId>,
        /// For `{ … }` without a type whose keys are all names: the anonymous struct of those
        /// field names (#53), built when no struct, map or union is expected.
        anon: Option<StructId>,
        fields: Vec<FieldInit>,
        /// `Pair<i64, string> { … }`; empty to infer them.
        type_args: Vec<Ty>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        /// Explicit type arguments: `max<i32>(a, b)`.
        type_args: Vec<Ty>,
    },
    Member {
        object: Box<Expr>,
        name: String,
        name_span: Span,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    /// `[a, b, c]`: a growable array, fixed array or tuple, depending on the expected type.
    Array(Vec<Expr>),
    /// `[value; count]`: a fixed array.
    Repeat {
        value: Box<Expr>,
        count: u64,
    },
    /// `[value; N]` with `N` a `comptime` parameter (`Ty::Param`).
    RepeatN {
        value: Box<Expr>,
        count: Ty,
    },
    /// A `comptime` parameter used as a value (`Ty::Param` of the generic function; each
    /// instance sees its constant).
    ConstParam(Ty),
    /// `T.name`, `T.kind`, `T.fields`, `T.methods`: facts about a type (a type parameter's
    /// are known in each instance). `elem` is the element type of `fields`/`methods`
    /// (`FieldInfo`/`MethodInfo`), `string` otherwise.
    TypeInfo {
        ty: Ty,
        member: TypeMember,
        elem: Ty,
    },
    /// A type written where a value goes: only a `comptime T: type` argument.
    TypeValue(Ty),
    /// `start..end`
    Range {
        start: Box<Expr>,
        end: Box<Expr>,
    },
    /// `for (var of iter) body`; destructuring patterns become `let`s at the top of `body`.
    ForOf {
        var: LocalId,
        iter: Box<Expr>,
        body: Box<Expr>,
    },
    /// `Shape.Circle(r: 1)`, `Color.Red` (`args` is `None` without parentheses).
    Variant {
        enum_: EnumId,
        variant: u32,
        args: Option<Vec<VariantArg>>,
    },
    /// `match`, or a `switch`: `switch` is `Some(used)`, and a switch must be exhaustive only
    /// when its value is used.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
        switch: Option<bool>,
    },
    /// `expr is pattern`
    Is {
        expr: Box<Expr>,
        pat: Pattern,
    },
    /// `typeof e`: the name of `e`'s runtime type.
    TypeOf(Box<Expr>),
    /// `unsafe { … }` (spec §9.5): unsafe operations are allowed inside.
    Unsafe(Block),
    /// `__throw_unchecked(e)` (core library): throws an `Error` that the `throws` checking
    /// doesn't see (a promise rethrowing the error it was rejected with as its `E`).
    ThrowUnchecked(Box<Expr>),
    /// `__exit_uncaught(e)` (core library): ends the program as if `e` escaped the top level
    /// (an unhandled promise rejection).
    ExitUncaught(Box<Expr>),
    /// `__worker_take<T>(handle)` (core library): the next message of a worker channel, as a
    /// `T` (copied into this thread's heap).
    WorkerTake {
        ty: Ty,
        handle: Box<Expr>,
    },
    /// `ptr.of(place)`: a raw pointer (`ptr<T>`) to a place.
    PtrOf(Box<Expr>),
    /// `sizeof<T>()` (`align` false) / `alignof<T>()`: a `usize`.
    SizeOf {
        ty: Ty,
        align: bool,
    },
    /// `unsafe.cast<T>(x)`: `x`'s bits as a `T` of the same size (numbers).
    BitCast(Box<Expr>, Ty),
    /// `arena { … }` (spec §9.4): allocations inside go to an arena freed at the end. The
    /// locals `first..end` are the block's own.
    Arena {
        body: Block,
        first: u32,
        end: u32,
    },
    /// `__raw_arena_alloc<T>(arena, count)` (core library): `count` zeroed `T`s in an
    /// `Arena`'s memory, as a `ptr<T>`.
    RawArenaAlloc {
        ty: Ty,
        arena: Box<Expr>,
        count: Box<Expr>,
    },
    /// `e!`: panics if `e` is null.
    NonNull(Box<Expr>),
    /// `base?.rest`: `tmp` holds the non-null `base`, and `rest` (the chain after `?.`) uses it.
    /// The result is null when `base` is.
    OptChain {
        tmp: LocalId,
        base: Box<Expr>,
        rest: Box<Expr>,
    },
    /// `quasis.len() == parts.len() + 1`
    Template {
        quasis: Vec<String>,
        parts: Vec<TemplatePart>,
    },
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        else_: Option<Box<Expr>>,
    },
    Block(Block),
    Loop(Block),
    /// `while` (`test_first`) or `do … while`. `continue` runs `update`, then the test.
    While {
        cond: Box<Expr>,
        body: Box<Expr>,
        update: Option<Box<Expr>>,
        test_first: bool,
        /// `for (let i …)` variables that closures capture: each iteration gets a fresh box
        /// (before the update), as in JavaScript.
        rebox: Vec<LocalId>,
    },
    /// A closure value (the function is lifted; see `Function::closure`).
    Closure(FnId),
    /// `comptime e` (spec §11.1): the value of calling the capture-free closure `f` inside
    /// the compiler, at most `limit` evaluation steps (`@comptimeLimit`; default 10 million).
    Comptime {
        f: FnId,
        limit: Option<u64>,
    },
    /// `name: value` as a call argument.
    NamedArg {
        name: String,
        name_span: Span,
        value: Box<Expr>,
    },
    /// `...value` as a call argument (an array into a rest parameter, or a tuple's elements).
    Spread(Box<Expr>),
    /// A name that refers to several overloaded functions (resolved at the call).
    Overloaded(Vec<FnId>),
    /// `tailcall f(args)`: a call that must reuse the caller's stack frame.
    Tailcall(Box<Expr>),
    /// `throw e`
    Throw(Box<Expr>),
    /// `yield v` (in a generator's step function)
    Yield(Box<Expr>),
    /// `try? e`: the value, or `null` if it throws.
    TryOpt(Box<Expr>),
    /// `try! e`: the value; an error becomes a panic.
    TryBang(Box<Expr>),
    /// `try body catch (…) … finally { … }`
    Try {
        body: Box<Expr>,
        catches: Vec<CatchClause>,
        finally: Option<Box<Expr>>,
        /// `using`'s: an error from `finally` (`dispose()`) while one is on its way out
        /// becomes a `SuppressedError` of both (#381).
        disposing: bool,
    },
    Break(Option<Box<Expr>>),
    Continue,
    Return(Option<Box<Expr>>),
    As(Box<Expr>, Ty),
    Error,
}

impl Expr {
    /// Calls `f` on every expression directly inside this one (not recursively), including
    /// those in statements, blocks and assignment targets.
    pub fn for_each_child(&self, f: &mut dyn FnMut(&Expr)) {
        fn block(b: &Block, f: &mut dyn FnMut(&Expr)) {
            for s in &b.stmts {
                match s {
                    Stmt::Let { init, .. } => {
                        if let Some(i) = init {
                            f(i);
                        }
                    }
                    Stmt::Expr(e) => f(e),
                }
            }
            if let Some(t) = &b.tail {
                f(t);
            }
        }
        fn target(t: &Target, f: &mut dyn FnMut(&Expr)) {
            match t {
                Target::Var(_) => {}
                Target::Field { object, .. } => f(object),
                Target::Index { object, index, .. } => {
                    f(object);
                    f(index);
                }
            }
        }
        match &self.kind {
            ExprKind::Int(..)
            | ExprKind::Float(..)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Null
            | ExprKind::Var(_)
            | ExprKind::Fn(_)
            | ExprKind::FnAddr(_)
            | ExprKind::Builtin(_)
            | ExprKind::Continue
            | ExprKind::Closure(_)
            | ExprKind::Comptime { .. }
            | ExprKind::ConstParam(_)
            | ExprKind::TypeInfo { .. }
            | ExprKind::TypeValue(_)
            | ExprKind::Overloaded(_)
            | ExprKind::SizeOf { .. }
            | ExprKind::Error => {}
            ExprKind::NamedArg { value, .. } => f(value),
            ExprKind::RestOf { object, .. } => f(object),
            ExprKind::Spread(e)
            | ExprKind::Tailcall(e)
            | ExprKind::Throw(e)
            | ExprKind::ThrowUnchecked(e)
            | ExprKind::ExitUncaught(e)
            | ExprKind::Yield(e)
            | ExprKind::TryOpt(e)
            | ExprKind::TryBang(e) => f(e),
            ExprKind::Try {
                body,
                catches,
                finally,
                ..
            } => {
                f(body);
                for c in catches {
                    f(&c.body);
                }
                if let Some(x) = finally {
                    f(x);
                }
            }
            ExprKind::Unary(_, e)
            | ExprKind::As(e, _)
            | ExprKind::NonNull(e)
            | ExprKind::TypeOf(e)
            | ExprKind::PtrOf(e)
            | ExprKind::BitCast(e, _) => f(e),
            ExprKind::Binary(_, a, b) | ExprKind::Range { start: a, end: b } => {
                f(a);
                f(b);
            }
            ExprKind::Assign {
                target: t, value, ..
            } => {
                target(t, f);
                f(value);
            }
            ExprKind::IncDec { target: t, .. } => target(t, f),
            ExprKind::Object { fields, .. } => fields.iter().flat_map(|x| x.exprs()).for_each(f),
            ExprKind::New { args, .. }
            | ExprKind::CtorCall { args, .. }
            | ExprKind::SuperCall { args, .. } => args.iter().for_each(&mut *f),
            ExprKind::InstanceOf { expr, .. } => f(expr),
            ExprKind::Call { callee, args, .. } => {
                f(callee);
                args.iter().for_each(&mut *f);
            }
            ExprKind::Member { object, .. } => f(object),
            ExprKind::Index { object, index, .. } => {
                f(object);
                f(index);
            }
            ExprKind::Array(elems) => elems.iter().for_each(f),
            ExprKind::Repeat { value, .. } | ExprKind::RepeatN { value, .. } => f(value),
            ExprKind::ForOf { iter, body, .. } => {
                f(iter);
                f(body);
            }
            ExprKind::Variant { args, .. } => {
                for a in args.iter().flatten() {
                    f(&a.value);
                }
            }
            ExprKind::Is { expr, .. } => f(expr),
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                f(scrutinee);
                for a in arms {
                    if let Some(g) = &a.guard {
                        f(g);
                    }
                    f(&a.body);
                }
            }
            ExprKind::OptChain { base, rest, .. } => {
                f(base);
                f(rest);
            }
            ExprKind::Template { parts, .. } => parts.iter().for_each(|p| f(&p.expr)),
            ExprKind::If { cond, then, else_ } => {
                f(cond);
                f(then);
                if let Some(e) = else_ {
                    f(e);
                }
            }
            ExprKind::Block(b)
            | ExprKind::Loop(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Arena { body: b, .. } => block(b, f),
            ExprKind::WorkerTake { handle, .. } => f(handle),
            ExprKind::RawArenaAlloc { arena, count, .. } => {
                f(arena);
                f(count);
            }
            ExprKind::While {
                cond, body, update, ..
            } => {
                f(cond);
                f(body);
                if let Some(u) = update {
                    f(u);
                }
            }
            ExprKind::Break(v) | ExprKind::Return(v) => {
                if let Some(v) = v {
                    f(v);
                }
            }
        }
    }

    /// Variables assigned anywhere inside this expression (`x = …`, `x += …`, `x++`).
    pub fn assigned_vars(&self, out: &mut Vec<Var>) {
        match &self.kind {
            ExprKind::Assign {
                target: Target::Var(v),
                ..
            }
            | ExprKind::IncDec {
                target: Target::Var(v),
                ..
            } => out.push(*v),
            _ => {}
        }
        self.for_each_child(&mut |c| c.assigned_vars(out));
    }
}
