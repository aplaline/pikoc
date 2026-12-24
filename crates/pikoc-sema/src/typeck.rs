//! Type checking (spec §2.1–§2.2, §3.1, §5.1) over the HIR.
//!
//! Bidirectional: [`Checker::check`] pushes an expected type down (so `const x: u8 = 1` types
//! the literal as `u8`), [`Checker::infer`] computes a type bottom-up. Implicit conversions
//! happen only when lossless; they're recorded in [`Types::coercions`] for lowering.
//!
//! Return types are inferred on demand: a call to a function whose return type is still
//! unknown checks that function first. Reaching a function that is already being checked
//! means it's recursive, and recursive functions must declare their return type.

use crate::exhaust::{self, Ctor, Pat};
use crate::hir::*;
use crate::ty::{EnumId, FloatTy, IntTy, LitVal, Ty};
use pikoc_diag::{Diagnostic, Span, codes};
use pikoc_syntax::ast::{BinOp, UnOp};
use pikoc_syntax::token::NumSuffix;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq)]
pub struct FnSig {
    pub params: Vec<Ty>,
    pub ret: Ty,
}

/// The type checker's results.
#[derive(Debug, Default, Clone)]
pub struct Types {
    /// The type of every expression (indexed by `ExprId`).
    pub exprs: Vec<Ty>,
    /// Expressions whose value is implicitly widened to another type.
    pub coercions: HashMap<ExprId, Ty>,
    /// Local types, per function.
    pub locals: Vec<Vec<Ty>>,
    pub globals: Vec<Ty>,
    pub sigs: Vec<FnSig>,
    /// Parsed format specs of template parts, keyed by the part's expression.
    pub formats: HashMap<ExprId, crate::format::FormatSpec>,
    /// Field index of each `object.field` (member expressions and assignment targets).
    pub fields: HashMap<ExprId, u32>,
    /// Each `...rest` of an object pattern (#53): the source fields its anonymous object
    /// takes, in that object's field order.
    pub rest_fields: HashMap<ExprId, Vec<u32>>,
    /// Anonymous object types `...rest` patterns need but the program doesn't have yet (their
    /// sorted field names): the driver resolves again with them (`Modules::anon_shapes`).
    pub anon_requests: Vec<Vec<String>>,
    /// For each struct literal, the field index of each initializer, in source order.
    pub objects: HashMap<ExprId, (StructId, Vec<u32>)>,
    /// Map literals (`{ a: 1, [k]: v, ...m }` where a `Map<K, V>` is expected): the map type.
    pub map_literals: HashMap<ExprId, Ty>,
    /// Method calls: the call expression and the method it calls.
    pub methods: HashMap<ExprId, FnId>,
    /// A type's method implementing an interface's (type, interface method): among the
    /// type's overloads of the name, the one with the interface method's parameters.
    pub impl_methods: HashMap<(StructId, FnId), FnId>,
    /// An enum's method implementing an interface's (#51): (enum, interface method) → method.
    pub enum_impl_methods: HashMap<(EnumId, FnId), FnId>,
    /// Bound methods (`obj.m` used as a value, #151): the member expression and the method.
    pub bound_methods: HashMap<ExprId, FnId>,
    /// Variable reads of a `T?` binding that narrowing typed as `T` (lowering unwraps them).
    pub narrowed: HashSet<ExprId>,
    /// Variant patterns: the enum and variant index.
    pub variants: HashMap<ExprId, (EnumId, u32)>,
    /// Named field patterns (`Circle { r }`, `Point { x, y }`): each field's index, in order.
    pub pat_fields: HashMap<ExprId, Vec<u32>>,
    /// Variant constructors: the field index of each argument, in source order.
    pub variant_args: HashMap<ExprId, Vec<u32>>,
    /// `obj.name` that calls a getter.
    pub getters: HashMap<ExprId, FnId>,
    /// Assignment targets (by target id) that call a setter.
    pub setters: HashMap<ExprId, FnId>,
    /// `obj[i] op= v` and `obj[i]++` through `operator []` (if there is one: checked where it's
    /// read) and `operator []=`, by the index expression.
    pub element_ops: HashMap<ExprId, (Option<FnId>, FnId)>,
    /// `rec.name` reads and assignment targets on a record (`Map<string, V>`): its entry for
    /// `"name"` (`get`/`set`), as JavaScript reads an object's property (#383).
    pub records: std::collections::HashSet<ExprId>,
    /// The constructor each `new` / `super(…)` / `this(…)` calls.
    pub ctor_calls: HashMap<ExprId, FnId>,
    /// Method calls that dispatch through the vtable, with their slot.
    pub virtual_calls: HashMap<ExprId, u32>,
    /// Type-test and class patterns that check the runtime class (downcasts).
    pub downcasts: HashMap<ExprId, Ty>,
    /// Method calls on interface values, with the method's slot in the interface.
    pub iface_calls: HashMap<ExprId, u32>,
    /// Member reads on discriminated unions: the variant and field they read.
    pub variant_fields: HashMap<ExprId, (u32, u32)>,
    /// Object literals that build a discriminated union's variant: enum, variant, and the
    /// field index of each initializer.
    pub object_variants: HashMap<ExprId, (EnumId, u32, Vec<u32>)>,
    /// Patterns that test which member a union value holds (by member index).
    pub union_tests: HashMap<ExprId, u32>,
    /// The patterns of `match` arms that can never match (earlier arms without guards cover
    /// them; #53): the `unreachableArm` lint warns about them.
    pub unreachable_arms: Vec<Span>,
    /// Top-level calls that can use a top-level binding before its declaration runs (#439):
    /// the `earlyUse` lint warns about them.
    pub early_uses: Vec<crate::early::EarlyUse>,
    /// Patterns that test what an `unknown` value holds (#53): a type pattern (its type) or
    /// `null`.
    pub unknown_tests: HashMap<ExprId, Ty>,
    /// Calls of generic functions: the type arguments (may mention the caller's own type
    /// parameters; monomorphization substitutes them).
    pub instances: HashMap<ExprId, Vec<Ty>>,
    /// Calls of methods and constructors of generic types (and `new` of a generic class):
    /// the type's arguments.
    pub recv_args: HashMap<ExprId, Vec<Ty>>,
    /// How each call's arguments fill the callee's parameters.
    pub arg_slots: HashMap<ExprId, Vec<Slot>>,
    /// A call of a C variadic extern (spec §12.1): the indices of the arguments after the
    /// fixed parameters (`printf(fmt, a, b)`: `[1, 2]`).
    pub c_varargs: HashMap<ExprId, Vec<usize>>,
    /// The overload each call of an overloaded name picked.
    pub overloads: HashMap<ExprId, FnId>,
    /// Assignments and `++`/`--` that write a reactive cell (spec §16.2): lowering calls
    /// `__set`.
    pub reactive_writes: HashSet<ExprId>,
    /// Names of reactive bindings read as their value (spec §16.2), with the cell's type: the
    /// expression's type is the value's, and lowering reads the cell with `__get`. (Other
    /// expressions of type `Reactive<T>` where a `T` is expected are coercions.)
    pub cell_reads: HashMap<ExprId, Ty>,
    /// The program's own code (outside the core library) reads or writes reactive state:
    /// lowering emits the deep-reactivity hooks (spec §16.6) and `__reactivity_on()` is true.
    pub uses_reactivity: bool,
    /// Operators and protocol uses that call a user method (`operator +`, `equals`,
    /// `compareTo`, `[]`, `[]=`), by the operator/assignment expression.
    pub op_calls: HashMap<ExprId, FnId>,
    /// Uses of a derived protocol (field by field): comparisons and `equals`/`compareTo`/
    /// `hashCode` calls on structs, enums, tuples and `@derive` classes.
    pub derived: HashMap<ExprId, Derived>,
    /// Method calls on a value whose type is a type parameter: the method's name.
    pub param_calls: HashMap<ExprId, String>,
    /// `a.wrappingAdd(b)` and the other explicit integer arithmetic methods (spec §2.2): the
    /// method's name.
    pub int_ariths: HashMap<ExprId, String>,
    /// What each function may throw: its `throws` clause, or what was inferred for it.
    pub fn_throws: Vec<Vec<Ty>>,
    /// Whether each function may raise an unchecked error (`__throw_unchecked`, #363), itself
    /// or through what it calls: calls to it check for a pending exception too.
    pub unwinds: Vec<bool>,
    /// Method calls on built-in types that call a pikoc extension function (`xs.map(f)` →
    /// `__Array_map(xs, f)`); the type arguments are in `instances`.
    pub extensions: HashMap<ExprId, FnId>,
    /// `for-of` over a value with an `iterator()` method: the iterated expression and the
    /// method.
    pub iterables: HashMap<ExprId, FnId>,
    /// Template parts whose value implements `Formattable`: the part's expression and its
    /// `format(spec: string): string` method.
    pub formattables: HashMap<ExprId, FnId>,
}

/// A protocol implemented field by field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Derived {
    Equals,
    Compare,
    Hash,
}

/// Where a parameter's value comes from at a call.
#[derive(Clone, Debug, PartialEq)]
pub enum Slot {
    /// Argument `i` (its value, if it's `name: value`).
    Arg(usize),
    /// Left out: the callee evaluates the default.
    Default,
    /// The rest parameter: these arguments, collected into an array.
    Rest(Vec<usize>),
    /// The rest parameter: argument `i` is `...array`.
    RestSpread(usize),
    /// Element `k` of argument `i`, which spreads a tuple (`...pair`).
    TupleElem(usize, u32),
}

impl Types {
    /// Removes `immutable` from every recorded type.
    fn strip_immutable(&mut self) {
        let s = |t: &mut Ty| *t = t.strip_immutable();
        self.exprs.iter_mut().for_each(s);
        self.coercions.values_mut().for_each(s);
        self.locals.iter_mut().flatten().for_each(s);
        self.globals.iter_mut().for_each(s);
        for sig in &mut self.sigs {
            sig.params.iter_mut().for_each(s);
            s(&mut sig.ret);
        }
        for ts in self
            .instances
            .values_mut()
            .chain(self.recv_args.values_mut())
        {
            ts.iter_mut().for_each(s);
        }
    }
}

impl Types {
    pub fn expr(&self, id: ExprId) -> &Ty {
        &self.exprs[id.0 as usize]
    }

    /// The type an expression's value has after coercion.
    pub fn final_ty(&self, id: ExprId) -> &Ty {
        self.coercions
            .get(&id)
            .unwrap_or(&self.exprs[id.0 as usize])
    }
}

pub fn check(program: &Program) -> (Types, Vec<Diagnostic>) {
    let mut c = Checker {
        program,
        types: Types {
            exprs: vec![Ty::Error; program.expr_count()],
            coercions: HashMap::new(),
            locals: program
                .fns
                .iter()
                .map(|f| vec![Ty::Error; f.locals.len()])
                .collect(),
            globals: vec![Ty::Error; program.globals.len()],
            sigs: Vec::new(),
            formats: HashMap::new(),
            fields: HashMap::new(),
            rest_fields: HashMap::new(),
            anon_requests: Vec::new(),
            objects: HashMap::new(),
            map_literals: HashMap::new(),
            methods: HashMap::new(),
            narrowed: HashSet::new(),
            variants: HashMap::new(),
            pat_fields: HashMap::new(),
            variant_args: HashMap::new(),
            getters: HashMap::new(),
            records: Default::default(),
            setters: HashMap::new(),
            element_ops: HashMap::new(),
            ctor_calls: HashMap::new(),
            virtual_calls: HashMap::new(),
            downcasts: HashMap::new(),
            iface_calls: HashMap::new(),
            variant_fields: HashMap::new(),
            object_variants: HashMap::new(),
            union_tests: HashMap::new(),
            unreachable_arms: Vec::new(),
            early_uses: Vec::new(),
            unknown_tests: HashMap::new(),
            instances: HashMap::new(),
            recv_args: HashMap::new(),
            arg_slots: HashMap::new(),
            c_varargs: HashMap::new(),
            overloads: HashMap::new(),
            reactive_writes: HashSet::new(),
            cell_reads: HashMap::new(),
            uses_reactivity: false,
            op_calls: HashMap::new(),
            derived: HashMap::new(),
            param_calls: HashMap::new(),
            int_ariths: HashMap::new(),
            fn_throws: program.fns.iter().map(|f| f.throws.clone()).collect(),
            unwinds: vec![false; program.fns.len()],
            extensions: HashMap::new(),
            impl_methods: HashMap::new(),
            enum_impl_methods: HashMap::new(),
            bound_methods: HashMap::new(),
            iterables: HashMap::new(),
            formattables: HashMap::new(),
        },
        narrow: Vec::new(),
        shared: crate::shared::shared_vars(program),
        readonly_cells: HashSet::new(),
        unsafe_depth: 0,
        inherit_unsafe: false,
        method_type_args: Vec::new(),
        checked_thunks: HashSet::new(),
        arenas: Vec::new(),
        recv_args: Vec::new(),
        pre_inferred: None,
        reuse: None,
        tail_position: false,
        tail_body: false,
        discard_tail: false,
        ret_hints: HashMap::new(),
        lenient_closures: false,
        diags: Vec::new(),
        state: vec![FnState::Unchecked; program.fns.len()],
        global_known: vec![false; program.globals.len()],
        stack: Vec::new(),
    };
    for (i, g) in program.globals.iter().enumerate() {
        if let Some(t) = &g.ty {
            c.types.globals[i] = t.clone();
            c.global_known[i] = true;
        }
    }
    c.types.sigs = program
        .fns
        .iter()
        .map(|f| FnSig {
            params: f
                .params
                .iter()
                .map(|p| f.local(*p).ty.clone().unwrap_or(Ty::Error))
                .collect(),
            ret: f.ret.clone().unwrap_or(Ty::Error),
        })
        .collect();
    // Static initializers and the entry body first (they give globals their types), then
    // everything else.
    for id in &program.static_inits {
        c.check_fn(*id);
    }
    c.check_fn(program.entry);
    for i in 0..program.fns.len() {
        c.check_fn(FnId(i as u32));
    }
    c.check_overrides();
    c.check_enum_impls();
    c.types.early_uses = crate::early::early_uses(program);
    c.diags.extend(crate::expansive::check(program));
    if !c
        .diags
        .iter()
        .any(|d| d.is_error() && d.code != Some(codes::UNHANDLED_ERROR))
    {
        c.diags.extend(crate::unassigned::check(program, &c.types));
        c.diags.extend(crate::escape::check(program, &c.types));
        c.diags
            .extend(crate::unassigned::during_super(program, &c.types));
        let more = crate::throws::check(program, &mut c.types);
        c.diags.extend(more);
    }
    // `immutable` only matters to the checks above.
    let mut types = c.types;
    types.strip_immutable();
    (types, c.diags)
}

#[derive(Clone, Copy, PartialEq)]
enum FnState {
    Unchecked,
    InProgress,
    Done,
}

/// An expected type, with the span that imposed it (for "expected because of this" labels).
#[derive(Clone)]
struct Expect {
    ty: Ty,
    origin: Option<Span>,
}

impl Expect {
    fn new(ty: Ty) -> Expect {
        Expect { ty, origin: None }
    }

    fn from(ty: Ty, origin: Option<Span>) -> Expect {
        Expect { ty, origin }
    }
}

enum Ret {
    Declared(Ty, Option<Span>),
    /// Return types seen so far, for inference (with the returned expression, which is
    /// converted to the joined type).
    Infer(Vec<(Ty, Span, Option<ExprId>)>),
}

struct LoopCtx {
    /// `loop { }` (can produce a value) as opposed to `while`/`for`.
    produces_value: bool,
    want: Option<Expect>,
    breaks: Vec<(Ty, Span, Option<ExprId>)>,
}

struct FnCtx {
    id: FnId,
    ret: Ret,
    loops: Vec<LoopCtx>,
    /// A `readonly` method's `this` (immutable inside it).
    readonly_this: Option<LocalId>,
}

struct Checker<'p> {
    program: &'p Program,
    types: Types,
    diags: Vec<Diagnostic>,
    state: Vec<FnState>,
    global_known: Vec<bool>,
    stack: Vec<FnCtx>,
    /// The type arguments of the receiver whose field `field` looks up.
    recv_args: Vec<Ty>,
    /// A binary operator's left operand, already inferred while looking for a user operator.
    pre_inferred: Option<ExprId>,
    /// An expression already inferred that's checked again (an extension call's receiver).
    reuse: Option<ExprId>,
    /// The expression being checked is the function's result (where `tailcall` may be).
    tail_position: bool,
    /// The next block checked is a function body (its tail is the result).
    tail_body: bool,
    /// The next block checked is a body whose last expression's value is discarded (a `void`
    /// function, the program's top level): a `try` there is a statement (#200).
    discard_tail: bool,
    /// Lambdas' result types taken from the expected function type.
    ret_hints: HashMap<FnId, Ty>,
    /// While `pick_overload` retries: a plain lambda fits promise-returning function types too.
    lenient_closures: bool,
    /// Flow-sensitive narrowing: scopes mapping variables to the type they're known to have
    /// (`T` for a `T?` binding after `x != null`).
    narrow: Vec<HashMap<Var, Ty>>,
    /// Per function, the variables that calls can change (see `shared`).
    shared: Vec<HashSet<Var>>,
    /// `const`s initialized with a read-only `computed(getter)`: assigning them is E0357.
    readonly_cells: HashSet<Var>,
    /// Inside `unsafe { }` blocks or an `unsafe function` (spec §9.5) when non-zero.
    unsafe_depth: u32,
    /// The next function checked is a closure (it inherits the unsafe context).
    inherit_unsafe: bool,
    /// Explicit type arguments of the method call being checked (`b.map<string>(…)`).
    method_type_args: Vec<Ty>,
    /// Comptime thunks already checked (a local `comptime const` used by later comptime
    /// code refers to its thunk again).
    checked_thunks: HashSet<FnId>,
    /// The enclosing `arena { }` blocks: their function and own locals (`first..end`).
    arenas: Vec<(FnId, u32, u32)>,
}

/// Variables and the types they're known to have.
type Known = Vec<(Var, Ty)>;

/// What a condition tells about variables when it's true and when it's false.
#[derive(Default)]
struct Facts {
    when_true: Vec<(Var, Ty)>,
    when_false: Vec<(Var, Ty)>,
}

/// `int` for `1 | 2`.
fn base_of_lits(t: &Ty) -> Ty {
    match t {
        Ty::Lits(base, _) => (**base).clone(),
        t => t.clone(),
    }
}

/// An integer literal without a suffix (possibly negated) adapts to its context.
fn untyped_lit(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_, None) | ExprKind::Float(_, None) => true,
        ExprKind::Unary(UnOp::Neg | UnOp::Plus, inner) => untyped_lit(inner),
        _ => false,
    }
}

const NULL_HELP: &str = "the value may be null: check it first (`if (x != null) …`), give a default with `??`, or assert with `!`";

/// In `Types::objects`' field order: a spread (`{ ...p }`), which sets every field.
pub const SPREAD_SLOT: u32 = u32::MAX - 1;

/// Whether `e` is an `if` with a branch that [`needs_context`].
fn branch_needs_context(e: &Expr) -> bool {
    let deep = |x: &Expr| match &x.kind {
        ExprKind::Block(b) if b.stmts.is_empty() => b
            .tail
            .as_deref()
            .is_some_and(|t| needs_context(t) || branch_needs_context(t)),
        _ => needs_context(x) || branch_needs_context(x),
    };
    match &e.kind {
        ExprKind::If { then, else_, .. } => deep(then) || else_.as_deref().is_some_and(deep),
        _ => false,
    }
}

/// A literal's kind (string, number, bool), for telling tuples and anonymous objects from
/// arrays and maps.
fn literal_kind(x: &Expr) -> Option<u8> {
    match &x.kind {
        ExprKind::Str(_) => Some(0),
        ExprKind::Int(..) | ExprKind::Float(..) => Some(1),
        ExprKind::Unary(UnOp::Neg, inner) => literal_kind(inner),
        ExprKind::Bool(_) => Some(2),
        _ => None,
    }
}

/// Whether `xs` has literals of two kinds.
fn mixes_literal_kinds<'a>(xs: impl Iterator<Item = &'a Expr>) -> bool {
    let ks: Vec<u8> = xs.filter_map(literal_kind).collect();
    ks.windows(2).any(|w| w[0] != w[1])
}

/// Whether `e` is an array literal of equal-length array literals at least one of which mixes
/// literal kinds (`[["a", 1], ["b", 2]]`): rows that can only be tuples, typed by what's
/// expected (#377).
fn tuple_rows(e: &Expr) -> Option<usize> {
    let ExprKind::Array(rows) = &e.kind else {
        return None;
    };
    let n = match &rows.first()?.kind {
        ExprKind::Array(xs) if xs.len() >= 2 => xs.len(),
        _ => return None,
    };
    let mut mixed = false;
    for r in rows {
        let ExprKind::Array(xs) = &r.kind else {
            return None;
        };
        if xs.len() != n {
            return None;
        }
        mixed |= mixes_literal_kinds(xs.iter());
    }
    mixed.then_some(n)
}

/// Whether a `from` that upcasts to `to` is the same bits as a `to`: nothing converts what a
/// function returns.
fn same_form(from: &Ty, to: &Ty) -> bool {
    match (from, to) {
        (Ty::Nullable(a), Ty::Nullable(b)) => same_form(a, b),
        (Ty::Class(..), Ty::Nullable(b)) => matches!(**b, Ty::Class(..)),
        (Ty::Class(..), Ty::Class(..)) | (Ty::Iface(..), Ty::Iface(..)) => true,
        (Ty::Fn(p1, ..), Ty::Fn(p2, ..)) => p1.len() == p2.len(),
        _ => from == to,
    }
}

/// Expressions whose type comes from what's expected (literals, `[]`, `null`, `{ … }`):
/// generic inference looks at the other arguments first.
fn needs_context(e: &Expr) -> bool {
    tuple_rows(e).is_some()
        || untyped_lit(e)
        || matches!(&e.kind, ExprKind::Null | ExprKind::Object { ty: None, .. })
        || matches!(&e.kind, ExprKind::Array(xs) if xs.is_empty())
}

/// The constant a `comptime` argument stands for, as a literal type (or a `comptime`
/// parameter of the code around it).
fn const_of(e: &Expr) -> Option<Ty> {
    let lit = |v: LitVal| {
        let base = match v {
            LitVal::Int(_) => Ty::INT,
            LitVal::Str(_) => Ty::Str,
            LitVal::Bool(_) => Ty::Bool,
        };
        Some(Ty::Lits(Box::new(base), vec![v].into()))
    };
    match &e.kind {
        ExprKind::Int(v, _) => lit(LitVal::Int(*v as i128)),
        ExprKind::Unary(UnOp::Neg, inner) => match &inner.kind {
            ExprKind::Int(v, _) => lit(LitVal::Int(-(*v as i128))),
            _ => None,
        },
        ExprKind::Bool(b) => lit(LitVal::Bool(*b)),
        ExprKind::Str(s) => lit(LitVal::Str(s.as_str().into())),
        ExprKind::ConstParam(t) => Some(t.clone()),
        _ => None,
    }
}

/// Whether every type parameter of `owner` in `p` already has a value.
fn subst_complete(p: &Ty, owner: u32, subst: &[Option<Ty>]) -> bool {
    match p {
        Ty::Param(o, i, _) if *o == owner => subst[*i as usize].is_some(),
        Ty::Array(t) | Ty::Fixed(t, _) | Ty::Nullable(t) | Ty::Ref(t) => {
            subst_complete(t, owner, subst)
        }
        Ty::FixedN(t, n) => subst_complete(t, owner, subst) && subst_complete(n, owner, subst),
        Ty::Tuple(ts) => ts.iter().all(|t| subst_complete(t, owner, subst)),
        Ty::Fn(ps, r, ts) => {
            ps.iter()
                .chain(ts.iter())
                .all(|t| subst_complete(t, owner, subst))
                && subst_complete(r, owner, subst)
        }
        Ty::Struct(_, _, a) | Ty::Class(_, _, a) | Ty::Iface(_, _, a) | Ty::Enum(_, _, a) => {
            a.iter().all(|t| subst_complete(t, owner, subst))
        }
        _ => true,
    }
}

fn is_float_lit(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Float(..) => true,
        ExprKind::Unary(UnOp::Neg | UnOp::Plus, inner) => is_float_lit(inner),
        _ => false,
    }
}

fn suffix_ty(s: NumSuffix) -> Ty {
    match s {
        NumSuffix::I8 => Ty::Int(IntTy::I8),
        NumSuffix::I16 => Ty::Int(IntTy::I16),
        NumSuffix::I32 => Ty::Int(IntTy::I32),
        NumSuffix::I64 => Ty::Int(IntTy::I64),
        NumSuffix::U8 => Ty::Int(IntTy::U8),
        NumSuffix::U16 => Ty::Int(IntTy::U16),
        NumSuffix::U32 => Ty::Int(IntTy::U32),
        NumSuffix::U64 => Ty::Int(IntTy::U64),
        NumSuffix::Isize => Ty::Int(IntTy::Isize),
        NumSuffix::Usize => Ty::Int(IntTy::Usize),
        NumSuffix::F32 => Ty::Float(FloatTy::F32),
        NumSuffix::F64 => Ty::Float(FloatTy::F64),
    }
}

/// Whether values of `t` can be read from and written as JSON (spec §11.4; `Err`: the first
/// type that can't). `seen` holds the structs and classes being checked (recursive types).
pub fn json_ok(p: &Program, t: &Ty, seen: &mut Vec<Ty>) -> Result<(), Ty> {
    match t {
        Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Error => Ok(()),
        // Any JSON, as a tree: objects `Map<string, unknown>`, arrays `unknown[]` (#382).
        Ty::Unknown => Ok(()),
        Ty::Nullable(e) | Ty::Array(e) => json_ok(p, e, seen),
        // `Map<string, V>` is a JSON object.
        t if let Some((k, v)) = p.map_args(t) => {
            if *k != Ty::Str {
                return Err(t.clone());
            }
            json_ok(p, v, seen)
        }
        Ty::Struct(..) | Ty::Class(..) | Ty::Enum(..) if seen.contains(t) => Ok(()),
        // An enum whose payloads are JSON (#58: externally tagged).
        Ty::Enum(eid, _, args) => {
            seen.push(t.clone());
            let owner = Ty::enum_owner(*eid);
            for v in &p.enum_def(*eid).variants {
                for f in &v.fields {
                    json_ok(p, &f.ty.subst(owner, args), seen)?;
                }
            }
            Ok(())
        }
        Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
            seen.push(t.clone());
            let owner = Ty::type_owner(*sid);
            for f in &p.struct_def(*sid).fields {
                json_ok(p, &f.ty.subst(owner, args), seen)?;
            }
            Ok(())
        }
        other => Err(other.clone()),
    }
}

/// The error for `JSON.parse<t>`/`JSON.stringify` when `bad` (in `t`) has no JSON form.
pub fn json_error(t: &Ty, bad: &Ty, span: Span) -> Diagnostic {
    let what = if bad == t {
        format!("`{bad}`")
    } else {
        format!("`{t}` (it holds a `{bad}`)")
    };
    Diagnostic::error(
        codes::INVALID_OPERANDS,
        format!("{what} can't be converted to or from JSON"),
    )
    .primary(span, "no JSON form")
    .note("JSON supports numbers, `bool`, `char`, `string`, arrays, nullable values, `Map<string, V>`, structs, classes and enums")
}

/// Whether an argument of type `t` can instantiate generic parameter type `p` by shape:
/// a bare type parameter takes anything; otherwise the type constructors must match.
fn shape_fits(p: &Ty, t: &Ty) -> bool {
    if !p.has_any_params() {
        return p == t || t.widens_to(p) || t.is_error();
    }
    match (p, t) {
        (Ty::Param(..), _) => true,
        (_, Ty::Error | Ty::Never) => true,
        (Ty::Array(a), Ty::Array(b)) => shape_fits(a, b),
        (Ty::Nullable(a), Ty::Nullable(b)) => shape_fits(a, b),
        (Ty::Nullable(a), b) => shape_fits(a, b),
        (Ty::Fixed(a, _), Ty::Fixed(b, _)) => shape_fits(a, b),
        (Ty::Tuple(a), Ty::Tuple(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| shape_fits(x, y))
        }
        (Ty::Class(s1, _, a1), Ty::Class(s2, _, a2))
        | (Ty::Struct(s1, _, a1), Ty::Struct(s2, _, a2)) => {
            s1 == s2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| shape_fits(x, y))
        }
        (Ty::Enum(e1, _, a1), Ty::Enum(e2, _, a2)) => {
            e1 == e2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| shape_fits(x, y))
        }
        // (A known result type must fit too: `(c: T) => Promise<…>` isn't a lambda returning
        // `void`; a `void` one takes any, which it drops. #70)
        (Ty::Fn(p1, r1, _), Ty::Fn(p2, r2, _)) => {
            p1.len() == p2.len()
                && (r1.has_any_params()
                    || **r1 == Ty::Void
                    || matches!(**r2, Ty::Never | Ty::Error)
                    || shape_fits(r1, r2)
                    || matches!((&**r1, &**r2), (Ty::Class(a, _, _), Ty::Class(b, _, _)) if a == b))
        }
        // Other generic shapes (interfaces, maps…) are left to the full check.
        (Ty::Array(_) | Ty::Fixed(..) | Ty::Tuple(_) | Ty::Fn(..), _) => false,
        (Ty::Class(..) | Ty::Struct(..), Ty::Param(..)) => true,
        (Ty::Class(..) | Ty::Struct(..), _) => false,
        _ => true,
    }
}

/// Overload ranking: whether parameter type `x` is at least as specific as `y` (equal, a
/// widening, concrete over generic, or the same shape with more specific parts; a bare type
/// parameter is the most general).
/// Whether `t` is an integer type (or literals of one).
fn is_integer(t: &Ty) -> bool {
    match t {
        Ty::Int(_) => true,
        Ty::Lits(base, _) => is_integer(base),
        _ => false,
    }
}

fn at_least_as_specific(x: &Ty, y: &Ty) -> bool {
    if x == y || x.widens_to(y) {
        return true;
    }
    match (x, y) {
        // (`unknown` takes anything too, and says nothing of it.)
        (Ty::Unknown, Ty::Param(..)) => false,
        (Ty::Param(..), Ty::Unknown) => true,
        (_, Ty::Param(..)) => true,
        (Ty::Param(..), _) => false,
        _ if y.has_any_params() && !x.has_any_params() => true,
        (Ty::Array(a), Ty::Array(b)) | (Ty::Nullable(a), Ty::Nullable(b)) => {
            at_least_as_specific(a, b)
        }
        (Ty::Class(s1, _, a1), Ty::Class(s2, _, a2))
        | (Ty::Struct(s1, _, a1), Ty::Struct(s2, _, a2)) => {
            s1 == s2
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(p, q)| at_least_as_specific(p, q))
        }
        (Ty::Enum(e1, _, a1), Ty::Enum(e2, _, a2)) => {
            e1 == e2
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(p, q)| at_least_as_specific(p, q))
        }
        (Ty::Tuple(a), Ty::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|(p, q)| at_least_as_specific(p, q))
        }
        _ => false,
    }
}

fn is_printable(t: &Ty) -> bool {
    match t {
        Ty::Nullable(inner)
        | Ty::Lits(inner, _)
        | Ty::Distinct(_, _, inner)
        | Ty::Immutable(inner) => is_printable(inner),
        Ty::Union(_, ms) => ms.iter().all(is_printable),
        // `xs.join(",")`, as JavaScript's `String(xs)` (#379); a tuple is one too.
        Ty::Array(e) => is_printable(e),
        Ty::Tuple(ts) => ts.iter().all(is_printable),
        _ => matches!(
            t,
            Ty::Int(_)
                | Ty::Float(_)
                | Ty::Bool
                | Ty::Char
                | Ty::Str
                | Ty::Error
                | Ty::Never
                // An instance shows its value (compound ones in the debug format).
                | Ty::Param(..)
                // Its `toString()`, or `Name (field = value, …)` (spec §6.1).
                | Ty::Class(..)
        ),
    }
}

impl<'p> Checker<'p> {
    fn ctx(&mut self) -> &mut FnCtx {
        self.stack.last_mut().expect("inside a function")
    }

    fn func(&self) -> &'p Function {
        self.program
            .func(self.stack.last().expect("inside a function").id)
    }

    fn set(&mut self, e: &Expr, t: Ty) -> Ty {
        self.types.exprs[e.id.0 as usize] = t.clone();
        t
    }

    fn mismatch(&mut self, span: Span, want: &Expect, found: &Ty) {
        if want.ty.is_error() || found.is_error() {
            return;
        }
        let mut d = Diagnostic::error(codes::MISMATCHED_TYPES, "mismatched types")
            .primary(span, format!("expected `{}`, found `{found}`", want.ty));
        if let Some(o) = want.origin {
            d = d.secondary(o, "expected because of this");
        }
        if want.ty.is_numeric() && found.is_numeric() {
            d = d.help(format!(
                "`{found}` doesn't convert to `{}` without possible loss; convert explicitly with `as {}`",
                want.ty, want.ty
            ));
        }
        if let (Ty::Fn(p1, r1, _), Ty::Fn(p2, r2, _)) = (found, &want.ty)
            && p1.len() <= p2.len()
            && (self.upcasts(r1, r2) || r1.widens_to(r2))
        {
            d = d.help(format!(
                "a function's result isn't converted from `{r1}` to `{r2}`: wrap it, `(…) => f(…)`"
            ));
        }
        if let Ty::Nullable(inner) = found
            && inner.widens_to(&want.ty)
        {
            d = d.help(NULL_HELP);
        }
        self.diags.push(d);
    }

    /// Whether a `from` reference converts to `to` as an upcast (a subclass to a base class,
    /// possibly into a nullable).
    fn upcasts(&self, from: &Ty, to: &Ty) -> bool {
        if self.builtin_iterable(from, to) {
            return true;
        }
        match (from, to) {
            // A function throwing less (or subclasses) fits where one throwing more is expected.
            // So does one returning a subclass (same representation: a reference), such as
            // `Promise<T, never>` where `Promise<T, Error>` is expected.
            // A function taking fewer parameters than expected fits too, as in TypeScript: an
            // adapter ignores the rest (#361).
            (Ty::Fn(p1, r1, t1), Ty::Fn(p2, r2, t2))
                if p1.len() <= p2.len()
                    && p1[..] == p2[..p1.len()]
                    && (r1 == r2 || (self.upcasts(r1, r2) && same_form(r1, r2))) =>
            {
                t1.iter().all(|t| {
                    t2.iter().any(|d| match (t, d) {
                        (Ty::Class(a, ..), Ty::Class(b, ..)) => self.program.is_subclass(*a, *b),
                        (t, d) => t == d,
                    })
                })
            }
            // The same class: the same type arguments (`Map<string, Dog>` isn't a `Map<string,
            // Animal>`, which any animal can be put into), or `never` (`Promise<T, never>` where
            // `Promise<T, Error>` is expected). What only hands out its `T`s may hand out
            // subclasses: `Promise<Dog>` is a `Promise<Animal>`.
            (Ty::Class(a, _, xs), Ty::Class(b, _, ys)) if a == b => {
                let gives = self.program.only_gives(*a);
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| x == y || *x == Ty::Never || (gives && self.upcasts(x, y)))
            }
            // (A generic base with the arguments the subclass gives it, #51.)
            (Ty::Class(a, _, xs), Ty::Class(b, _, ys)) => {
                self.program.is_subclass(*a, *b)
                    && (ys.is_empty()
                        || self.program.base_args_of(*a, *b).is_some_and(|args| {
                            args.iter()
                                .map(|t| t.subst(Ty::type_owner(*a), xs))
                                .eq(ys.iter().cloned())
                        }))
            }
            // To an interface the type implements (nominally).
            // (A generic interface with the type arguments it's implemented with, #51.)
            (Ty::Class(a, _, xs) | Ty::Struct(a, _, xs), Ty::Iface(i, _, ys)) => {
                self.program.implements(*a, *i) && self.iface_args_fit(*a, xs, *i, ys)
            }
            // An enum to an interface it implements (#51).
            (Ty::Enum(e, _, xs), Ty::Iface(i, _, ys)) => {
                match self.program.enum_iface_args(*e, *i) {
                    Some(args) => {
                        let args: Vec<Ty> = args
                            .iter()
                            .map(|t| t.subst(Ty::enum_owner(*e), xs))
                            .collect();
                        ys.is_empty() || args[..] == ys[..]
                    }
                    None => false,
                }
            }
            // Interface inheritance: only along first parents, whose methods are a prefix.
            (Ty::Iface(a, _, xs), Ty::Iface(b, _, ys)) => {
                self.iface_prefix(*a, *b) && self.iface_args_fit(*a, xs, *b, ys)
            }
            (Ty::Class(..) | Ty::Struct(..) | Ty::Iface(..), Ty::Nullable(t)) => {
                self.upcasts(from, t)
            }
            (Ty::Nullable(a), Ty::Nullable(b)) => self.upcasts(a, b),
            _ => false,
        }
    }

    /// Whether interface `b` is `a` or reached from it through first parents.
    fn iface_prefix(&self, a: StructId, b: StructId) -> bool {
        a == b
            || self
                .program
                .struct_def(a)
                .implements
                .first()
                .is_some_and(|p| self.iface_prefix(*p, b))
    }

    /// Accepts `found` where `want` is expected, recording a widening if needed.
    fn coerce(&mut self, e: &Expr, found: Ty, want: &Expect) -> Ty {
        if found == want.ty || found == Ty::Never || found.is_error() || want.ty.is_error() {
            return want.ty.clone();
        }
        // Anything goes into `unknown` (#53), boxed with its type's tag.
        if want.ty == Ty::Unknown {
            self.types.coercions.insert(e.id, Ty::Unknown);
            return Ty::Unknown;
        }
        let into_union = match &want.ty {
            Ty::Union(_, ms) => self.union_member(&found, ms).is_some(),
            Ty::Nullable(inner) => match &**inner {
                Ty::Union(_, ms) => self.union_member(&found, ms).is_some(),
                _ => false,
            },
            _ => false,
        } || self.union_widens(&found, &want.ty);
        if found.widens_to(&want.ty) || self.upcasts(&found, &want.ty) || into_union {
            self.types.coercions.insert(e.id, want.ty.clone());
            return want.ty.clone();
        }
        // A cell where its value is expected: a read (then the value's own widening).
        if let Some(inner) = self.reactive_arg(&found, e.span)
            && self.reactive_arg(&want.ty, e.span).is_none()
            && (inner == want.ty || inner.widens_to(&want.ty) || self.upcasts(&inner, &want.ty))
        {
            self.types.uses_reactivity = true;
            self.types.coercions.insert(e.id, want.ty.clone());
            return want.ty.clone();
        }
        self.mismatch(e.span, want, &found);
        Ty::Error
    }

    fn check(&mut self, e: &Expr, want: &Expect) -> Ty {
        let found = self.infer_with(e, Some(want));
        self.coerce(e, found, want)
    }

    fn infer(&mut self, e: &Expr) -> Ty {
        self.infer_with(e, None)
    }

    /// `x.name += v` and `x.name++` of a property read it first: it needs a getter, of the type
    /// (`ty`) the setter takes.
    fn check_readable(&mut self, target: &Target, ty: &Ty) {
        if let Target::Index { object, index } = target {
            let Some((get, _)) = self.types.element_ops.get(&index.id).copied() else {
                return;
            };
            let ot = self.types.expr(object.id).strip_immutable();
            let Some(get) = get else {
                self.diags.push(
                    Diagnostic::error(
                        codes::INVALID_OPERANDS,
                        format!("`{ot}` has a `[]=` operator but no `[]`"),
                    )
                    .primary(object.span, "its element is read first"),
                );
                return;
            };
            let ret = self.method_ret(get, &ot);
            if ret != *ty && !ret.is_error() {
                self.mismatch(object.span, &Expect::new(ty.clone()), &ret);
            }
            return;
        }
        let Target::Field {
            id,
            object,
            name,
            name_span,
        } = target
        else {
            return;
        };
        if !self.types.setters.contains_key(id) {
            return;
        }
        let ot = self.types.expr(object.id).strip_immutable();
        let Ty::Class(sid, ..) = &ot else {
            return;
        };
        let Some(g) = self.program.struct_def(*sid).getter(name) else {
            self.diags.push(
                Diagnostic::error(
                    codes::UNKNOWN_MEMBER,
                    format!("`{name}` has a setter but no getter"),
                )
                .primary(*name_span, "its value is read first"),
            );
            return;
        };
        let owner = self.program.func(g).owner.unwrap_or(*sid);
        let ret = self.types.sigs[g.0 as usize]
            .ret
            .subst(Ty::type_owner(owner), &self.program.owner_args(&ot, owner));
        if ret != *ty {
            self.mismatch(*name_span, &Expect::new(ty.clone()), &ret);
        }
    }

    /// What method `m` returns, called on a `recv`.
    fn method_ret(&mut self, m: FnId, recv: &Ty) -> Ty {
        if self.program.func(m).ret.is_none() && self.state[m.0 as usize] == FnState::Unchecked {
            self.check_fn(m);
        }
        let ret = self.types.sigs[m.0 as usize].ret.clone();
        match self.program.func(m).owner {
            Some(o) => ret.subst(Ty::type_owner(o), &self.program.owner_args(recv, o)),
            None => ret,
        }
    }

    // ------------------------------------------------------------ narrowing

    fn narrowed(&self, v: Var) -> Option<&Ty> {
        self.narrow.iter().rev().find_map(|s| s.get(&v))
    }

    /// Runs `f` with `facts` known.
    fn with_facts<T>(&mut self, facts: Vec<(Var, Ty)>, f: impl FnOnce(&mut Self) -> T) -> T {
        self.narrow.push(facts.into_iter().collect());
        let r = f(self);
        self.narrow.pop();
        r
    }

    /// An assignment ends every narrowing of `v`.
    fn forget(&mut self, v: Var) {
        for s in &mut self.narrow {
            s.remove(&v);
        }
    }

    /// The current function's variables that a call can change.
    fn shared(&self) -> &HashSet<Var> {
        &self.shared[self.stack.last().expect("inside a function").id.0 as usize]
    }

    /// After a call: other code may have assigned the variables it shares with this function.
    fn forget_shared(&mut self) {
        let (narrow, shared) = (
            &mut self.narrow,
            &self.shared[self.stack.last().expect("inside a function").id.0 as usize],
        );
        for s in narrow {
            s.retain(|v, _| !shared.contains(v));
        }
    }

    /// Leaves out what `e`, evaluated after these facts were established, may have changed.
    fn still_true(&self, mut facts: Known, e: &Expr) -> Known {
        if facts.is_empty() {
            return facts;
        }
        let mut vars = Vec::new();
        e.assigned_vars(&mut vars);
        let shared = self.shared();
        let runs = facts.iter().any(|(v, _)| shared.contains(v)) && self.runs_code_within(e);
        facts.retain(|(v, _)| !vars.contains(v) && !(runs && shared.contains(v)));
        facts
    }

    fn runs_code_within(&self, e: &Expr) -> bool {
        let mut any = self.runs_code(e);
        e.for_each_child(&mut |c| any = any || self.runs_code_within(c));
        any
    }

    /// Whether evaluating `e` itself (checked already; not its parts) can run code of the program
    /// that assigns variables: calls, and what calls a method without looking like it. Not the
    /// built-in functions and methods that only look at plain values.
    fn runs_code(&self, e: &Expr) -> bool {
        let core = |f: Span| self.program.prelude_files.contains(&f.file);
        let calls_back = |args: &[Expr]| args.iter().any(|a| !self.plain(self.types.expr(a.id)));
        match &e.kind {
            ExprKind::Call { callee, args, .. } => match &callee.kind {
                ExprKind::Builtin(_) => calls_back(args),
                ExprKind::Fn(f) => !core(self.program.func(*f).span) || calls_back(args),
                ExprKind::Overloaded(fs) => {
                    !fs.iter().all(|f| core(self.program.func(*f).span)) || calls_back(args)
                }
                ExprKind::Member { object, name, .. } => match self.types.expr(object.id) {
                    Ty::Array(_) if matches!(&**name, "push" | "pop" | "shift" | "unshift") => {
                        false
                    }
                    t if self.plain(t) => calls_back(args),
                    Ty::Array(t) | Ty::Fixed(t, _) => !self.plain(t) || calls_back(args),
                    // (Its keys are hashed and compared.)
                    Ty::Class(c, _, ts) if self.program.is_core_map(*c) => {
                        !ts.first().is_some_and(|k| self.plain(k))
                            || args.iter().any(|a| {
                                matches!(self.types.expr(a.id), Ty::Fn(..))
                                    || matches!(a.kind, ExprKind::Closure(_))
                            })
                    }
                    _ => true,
                },
                _ => true,
            },
            ExprKind::New { class, args, .. } => {
                !core(self.program.struct_def(*class).name_span) || calls_back(args)
            }
            ExprKind::CtorCall { .. } | ExprKind::SuperCall { .. } | ExprKind::Yield(_) => true,
            ExprKind::Var(_) => self.types.cell_reads.contains_key(&e.id),
            ExprKind::Member { .. } => {
                self.types.getters.contains_key(&e.id) || self.types.cell_reads.contains_key(&e.id)
            }
            ExprKind::Assign { target, .. } | ExprKind::IncDec { target, .. } => {
                self.types.op_calls.contains_key(&e.id)
                    || self.types.reactive_writes.contains(&e.id)
                    || matches!(target, Target::Field { id, .. }
                        if self.types.setters.contains_key(id))
                    || matches!(target, Target::Index { index, .. }
                        if self.types.element_ops.contains_key(&index.id))
            }
            ExprKind::Unary(..) | ExprKind::Index { .. } => self.types.op_calls.contains_key(&e.id),
            ExprKind::Binary(_, l, r) => {
                let (l, r) = (self.types.expr(l.id), self.types.expr(r.id));
                self.types.op_calls.contains_key(&e.id)
                    || (*l != Ty::Null && *r != Ty::Null && !(self.plain(l) && self.plain(r)))
            }
            ExprKind::Template { parts, .. } => parts
                .iter()
                .any(|p| !self.plain(self.types.expr(p.expr.id))),
            ExprKind::ForOf { iter, .. } => !matches!(
                self.types.expr(iter.id),
                Ty::Range(_) | Ty::Array(_) | Ty::Fixed(..) | Ty::FixedN(..) | Ty::Str
            ),
            _ => false,
        }
    }

    /// Whether values of `t` have no methods of their own: numbers, strings and such.
    #[allow(clippy::only_used_in_recursion)]
    fn plain(&self, t: &Ty) -> bool {
        match t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Null | Ty::Range(_) => {
                true
            }
            Ty::Lits(b, _) | Ty::Nullable(b) | Ty::Immutable(b) => self.plain(b),
            Ty::Union(_, ms) => ms.iter().all(|m| self.plain(m)),
            _ => false,
        }
    }

    /// Before a loop: narrowings of variables the loop assigns don't hold on later iterations,
    /// nor do those of variables a call in it can change (whether it has one isn't known yet).
    fn forget_assigned(&mut self, exprs: &[&Expr]) {
        self.forget_shared();
        let mut vars = Vec::new();
        for e in exprs {
            e.assigned_vars(&mut vars);
        }
        for v in vars {
            self.forget(v);
        }
    }

    /// What `typeof v == lit` / `v.kind == lit` says about `v`: when true, and when false
    /// (only if a single other case remains).
    fn tag_facts(&self, probe: &Expr, lit: &str) -> (Known, Known) {
        let none = (Vec::new(), Vec::new());
        match &probe.kind {
            ExprKind::TypeOf(inner) => {
                let ExprKind::Var(v) = inner.kind else {
                    return none;
                };
                let Ty::Union(_, ms) = self.types.expr(inner.id) else {
                    return none;
                };
                let Some(i) = ms.iter().position(|m| m.erase().to_string() == lit) else {
                    return none;
                };
                let rest: Vec<&Ty> = ms
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, t)| t)
                    .collect();
                let no = match rest.as_slice() {
                    [one] => vec![(v, (*one).clone())],
                    _ => Vec::new(),
                };
                (vec![(v, ms[i].clone())], no)
            }
            ExprKind::Member { object, name, .. } => {
                let ExprKind::Var(v) = object.kind else {
                    return none;
                };
                let Ty::Enum(eid, ename, _) = self.types.expr(object.id) else {
                    return none;
                };
                let def = self.program.enum_def(*eid);
                if !matches!(&def.origin, crate::hir::EnumOrigin::Discriminated(d) if d == name) {
                    return none;
                }
                let Some((vi, _)) = def.variant(lit) else {
                    return none;
                };
                let variant = |i: u32| (v, Ty::Variant(*eid, i, ename.clone()));
                let no = if def.variants.len() == 2 {
                    vec![variant(1 - vi)]
                } else {
                    Vec::new()
                };
                (vec![variant(vi)], no)
            }
            _ => none,
        }
    }

    /// The type of a simple expression without checking it (variables and fields), to pick
    /// a code path before checking.
    fn peek_type(&self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::Var(Var::Local(l)) => {
                let f = self.stack.last()?.id;
                Some(self.types.locals[f.0 as usize][l.0 as usize].clone())
            }
            ExprKind::Var(Var::Global(g)) => Some(self.types.globals[g.0 as usize].clone()),
            // An element (`vs[1][0] = v` through `operator []=`, #431) and a field of a
            // non-generic struct or class (`o.v[0] = x`).
            ExprKind::Index { object, .. } => match self.peek_type(object)?.strip_immutable() {
                Ty::Array(t) | Ty::Fixed(t, _) | Ty::FixedN(t, _) => Some(*t),
                _ => None,
            },
            ExprKind::Member { object, name, .. } => {
                match self.peek_type(object)?.strip_immutable() {
                    Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) if args.is_empty() => self
                        .program
                        .struct_def(sid)
                        .fields
                        .iter()
                        .find(|f| f.name == *name)
                        .map(|f| f.ty.clone()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The facts of an already checked condition. (None about reactive variables: each read of one
    /// can give something else.)
    fn facts(&self, cond: &Expr) -> Facts {
        let mut f = self.all_facts(cond);
        for known in [&mut f.when_true, &mut f.when_false] {
            known.retain(|(v, _)| !self.is_cell(*v, cond.span));
        }
        f
    }

    /// Whether `v` holds a reactive cell, which naming `v` reads.
    fn is_cell(&self, v: Var, at: Span) -> bool {
        let t = match v {
            Var::Local(l) => {
                let f = self.stack.last().expect("inside a function").id;
                &self.types.locals[f.0 as usize][l.0 as usize]
            }
            Var::Global(g) => &self.types.globals[g.0 as usize],
        };
        self.reactive_arg(t, at).is_some()
    }

    /// What to do about using `.name` of an `object` that may be null (or another member of its
    /// union).
    fn check_first(&self, object: &Expr, t: &Ty, name: &str) -> Option<String> {
        if let ExprKind::Var(v) = object.kind
            && matches!(t, Ty::Nullable(_) | Ty::Union(..) | Ty::Enum(..))
            && self.is_cell(v, object.span)
        {
            let n = &self.var_binding(v).name;
            return Some(format!(
                "`{n}` is reactive, so each use reads it again: check a copy (`const value = {n}`) and use that"
            ));
        }
        matches!(t, Ty::Nullable(_)).then(|| {
            format!("the value may be null: use `?.{name}`, or check it with `!= null` first")
        })
    }

    fn all_facts(&self, cond: &Expr) -> Facts {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => {
                let f = self.facts(inner);
                Facts {
                    when_true: f.when_false,
                    when_false: f.when_true,
                }
            }
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), l, r)
                if matches!(
                    (&l.kind, &r.kind),
                    (ExprKind::Var(_), ExprKind::Null) | (ExprKind::Null, ExprKind::Var(_))
                ) =>
            {
                let var = match (&l.kind, &r.kind) {
                    (ExprKind::Var(v), ExprKind::Null) => Some((*v, l)),
                    (ExprKind::Null, ExprKind::Var(v)) => Some((*v, r)),
                    _ => None,
                };
                let Some((v, ve)) = var else {
                    return Facts::default();
                };
                let Ty::Nullable(inner) = self.types.expr(ve.id) else {
                    return Facts::default();
                };
                let fact = vec![(v, (**inner).clone())];
                if *op == BinOp::Ne {
                    Facts {
                        when_true: fact,
                        when_false: Vec::new(),
                    }
                } else {
                    Facts {
                        when_true: Vec::new(),
                        when_false: fact,
                    }
                }
            }
            // `typeof x == "string"` on a union; `e.kind == "click"` on a discriminated union.
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), l, r)
                if matches!(
                    (&l.kind, &r.kind),
                    (_, ExprKind::Str(_)) | (ExprKind::Str(_), _)
                ) =>
            {
                let (probe, lit) = match (&l.kind, &r.kind) {
                    (_, ExprKind::Str(s)) => (l, s),
                    (ExprKind::Str(s), _) => (r, s),
                    _ => unreachable!(),
                };
                let (yes, no) = self.tag_facts(probe, lit);
                if *op == BinOp::Eq {
                    Facts {
                        when_true: yes,
                        when_false: no,
                    }
                } else {
                    Facts {
                        when_true: no,
                        when_false: yes,
                    }
                }
            }
            // `x instanceof Dog` narrows `x` to `Dog`.
            ExprKind::InstanceOf { expr, class } => match expr.kind {
                ExprKind::Var(v) => Facts {
                    when_true: vec![(v, class.clone())],
                    when_false: Vec::new(),
                },
                _ => Facts::default(),
            },
            // `x is Circle { .. }` on a `Shape?` says `x` isn't null; `x is null` the opposite.
            ExprKind::Is { expr, pat } => {
                let ExprKind::Var(v) = expr.kind else {
                    return Facts::default();
                };
                let vt = self.types.expr(expr.id).clone();
                // `v is T` on a union (`v is int[]`, `v is string`, #159): `v` is that member when
                // it's true, the other one (of two) when it's false, as with `typeof`.
                if let (
                    Ty::Union(_, ms),
                    PatKind::Type {
                        ty,
                        bind: None,
                        fields: None,
                    },
                ) = (&vt, &pat.kind)
                    && let Some(i) = ms.iter().position(|m| m == ty)
                {
                    let rest: Vec<&Ty> = ms
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, t)| t)
                        .collect();
                    return Facts {
                        when_true: vec![(v, ms[i].clone())],
                        when_false: match rest.as_slice() {
                            [one] => vec![(v, (*one).clone())],
                            _ => Vec::new(),
                        },
                    };
                }
                // `v is T` on an `unknown`: `v` is a `T` when it's true (nothing is known when
                // it's false).
                if let (
                    Ty::Unknown,
                    PatKind::Type {
                        ty,
                        bind: None,
                        fields: None,
                    },
                ) = (&vt, &pat.kind)
                    && !matches!(ty, Ty::Unknown | Ty::Null | Ty::Error)
                {
                    return Facts {
                        when_true: vec![(v, ty.clone())],
                        when_false: Vec::new(),
                    };
                }
                let Ty::Nullable(inner) = &vt else {
                    return Facts::default();
                };
                let fact = vec![(v, (**inner).clone())];
                if pat.looks_inside(&vt) {
                    Facts {
                        when_true: fact,
                        when_false: Vec::new(),
                    }
                } else if matches!(pat.kind, PatKind::Lit(LitPat::Null)) {
                    Facts {
                        when_true: Vec::new(),
                        when_false: fact,
                    }
                } else {
                    Facts::default()
                }
            }
            ExprKind::Binary(BinOp::And, l, r) => {
                let (a, b) = (self.facts(l), self.facts(r));
                Facts {
                    when_true: self
                        .still_true(a.when_true, r)
                        .into_iter()
                        .chain(b.when_true)
                        .collect(),
                    when_false: Vec::new(),
                }
            }
            ExprKind::Binary(BinOp::Or, l, r) => {
                let (a, b) = (self.facts(l), self.facts(r));
                Facts {
                    when_true: Vec::new(),
                    when_false: self
                        .still_true(a.when_false, r)
                        .into_iter()
                        .chain(b.when_false)
                        .collect(),
                }
            }
            _ => Facts::default(),
        }
    }

    // ------------------------------------------------------------ functions

    fn check_fn(&mut self, id: FnId) {
        let saved = self.unsafe_depth;
        let inherit = std::mem::take(&mut self.inherit_unsafe);
        self.unsafe_depth = if self.program.func(id).is_unsafe {
            1
        } else if inherit {
            saved
        } else {
            0
        };
        self.check_fn_body(id);
        self.unsafe_depth = saved;
    }

    /// Whether values of `t` may hold references (what the collector traces).
    fn holds_refs(&self, t: &Ty) -> bool {
        self.program.holds_refs(t)
    }

    /// Whether values of `t` can be sent to a worker (spec §10.3): primitives, strings and
    /// what's built from Sendable parts (structs, enums, tuples, arrays, classes by their
    /// fields, so `Map`/`Set` too); not functions, interfaces, pointers or type parameters
    /// without the bound.
    fn sendable(&self, t: &Ty, seen: &mut Vec<StructId>) -> bool {
        match t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Void | Ty::Null => true,
            Ty::Never | Ty::Error | Ty::Range(_) => true,
            // (Its value isn't known until it's narrowed: maybe a function.)
            Ty::Unknown => false,
            Ty::Array(e) | Ty::Fixed(e, _) | Ty::FixedN(e, _) | Ty::Nullable(e) => {
                self.sendable(e, seen)
            }
            Ty::Tuple(ts) => ts.iter().all(|t| self.sendable(t, seen)),
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                if seen.contains(sid) {
                    return true;
                }
                seen.push(*sid);
                let def = self.program.struct_def(*sid);
                let owner = Ty::type_owner(*sid);
                def.fields
                    .iter()
                    .all(|f| f.weak || self.sendable(&f.ty.subst(owner, args), seen))
            }
            Ty::Enum(eid, _, _) | Ty::Union(eid, _) | Ty::Variant(eid, _, _) => {
                let args = t.type_args();
                self.program.enums[eid.0 as usize].variants.iter().all(|v| {
                    v.fields
                        .iter()
                        .all(|f| self.sendable(&f.ty.subst(Ty::enum_owner(*eid), args), seen))
                })
            }
            Ty::Lits(b, _) | Ty::Distinct(_, _, b) | Ty::Immutable(b) => self.sendable(b, seen),
            Ty::Param(..) => self.bounds_of(t).contains(&Bound::Sendable),
            Ty::Fn(..) | Ty::Iface(..) | Ty::Ref(_) => false,
        }
    }

    /// Whether `v` lives outside the innermost enclosing `arena` block of this function
    /// (globals always do; inside a lambda nothing is known).
    fn outside_arena(&self, v: Var) -> bool {
        let f = self.stack.last().expect("inside a function").id;
        match v {
            Var::Global(_) => true,
            Var::Local(l) => self
                .arenas
                .iter()
                .rev()
                .find(|a| a.0 == f)
                .is_some_and(|a| l.0 < a.1 || l.0 >= a.2),
        }
    }

    fn arena_escape(&mut self, span: Span, what: &str) {
        // (A function's result may be checked twice.)
        if self.diags.iter().any(|d| {
            d.code == Some(codes::ARENA_ESCAPE)
                && d.labels.iter().any(|l| l.primary && l.span == span)
        }) {
            return;
        }
        self.diags.push(
            Diagnostic::error(codes::ARENA_ESCAPE, "an arena reference escapes the block")
                .primary(span, what.to_string())
                .note("only values without references (numbers, plain structs, …) can leave an `arena` block"),
        );
    }

    /// An unsafe operation (spec §9.5) outside `unsafe` code is an error.
    fn require_unsafe(&mut self, span: Span, what: &str) {
        if self.unsafe_depth == 0 {
            self.diags.push(
                Diagnostic::error(codes::UNSAFE_NEEDED, format!("{what} needs `unsafe`"))
                    .primary(span, "outside an `unsafe` block or function")
                    .help("wrap it in `unsafe { … }`, or declare the function `unsafe`"),
            );
        }
    }

    fn check_fn_body(&mut self, id: FnId) {
        match self.state[id.0 as usize] {
            FnState::Done => return,
            FnState::InProgress => return,
            FnState::Unchecked => {}
        }
        self.state[id.0 as usize] = FnState::InProgress;
        let f = self.program.func(id);
        for (i, l) in f.locals.iter().enumerate() {
            if let Some(t) = &l.ty {
                self.types.locals[id.0 as usize][i] = t.clone();
            }
        }
        // A generator's step function returns through `yield`; `return` ends it.
        let hint = self.ret_hints.get(&id).cloned();
        let declared = f.ret.clone().or(hint);
        let ret = match &declared {
            _ if f.generator => Ret::Declared(Ty::Void, None),
            Some(t) => Ret::Declared(t.clone(), f.ret_span),
            None => Ret::Infer(Vec::new()),
        };
        let readonly_this = f.this.and_then(|(this, sid)| {
            let short = f.name.rsplit('.').next().unwrap_or(&f.name);
            self.program
                .struct_def(sid)
                .readonly_methods
                .contains(short)
                .then_some(this)
        });
        self.stack.push(FnCtx {
            id,
            ret,
            loops: Vec::new(),
            readonly_this,
        });
        let body_ty = match (&declared, f.is_entry) {
            _ if f.generator => self.block(&f.body, None),
            (_, true) | (Some(Ty::Void), _) => {
                // The value of the last expression is discarded.
                self.check_defaults(f);
                self.discard_tail = true;
                self.block(&f.body, None)
            }
            (Some(t), false) => {
                let want = Expect::from(t.clone(), f.ret_span);
                self.check_defaults(f);
                self.tail_body = true;
                let bt = self.block(&f.body, Some(&want));
                if f.body.tail.is_none() && bt != Ty::Never && *t != Ty::Void && !t.is_error() {
                    self.diags.push(
                        Diagnostic::error(codes::MISMATCHED_TYPES, "mismatched types")
                            .primary(
                                f.body.span,
                                format!("expected `{t}`, but the body ends without a value"),
                            )
                            .secondary(
                                f.ret_span.unwrap_or(f.name_span),
                                "the return type is declared here",
                            )
                            .help("make the last expression the result, or add a `return`"),
                    );
                }
                bt
            }
            (None, false) => {
                self.check_defaults(f);
                self.tail_body = true;
                self.block(&f.body, None)
            }
        };
        if let Some((this, sid)) = f.this
            && f.name.ends_with(".constructor")
            && self.program.struct_def(sid).is_class
        {
            self.definite_assignment(f, this, sid);
        }
        let ctx = self.stack.pop().unwrap();
        if let Ret::Infer(mut rets) = ctx.ret {
            rets.push((
                body_ty,
                f.body.tail.as_ref().map_or(f.body.span, |t| t.span),
                f.body.tail.as_ref().map(|t| t.id),
            ));
            let ret = self.join_values(&rets, "the function returns values of different types");
            self.types.sigs[id.0 as usize].ret = ret;
        }
        self.state[id.0 as usize] = FnState::Done;
        if f.infer_throws {
            // What it throws: what its body lets escape (callees with inferred clauses first).
            for c in crate::throws::callees(self.program, &self.types, id) {
                self.check_fn(c);
            }
            self.types.fn_throws[id.0 as usize] =
                crate::throws::uncaught(self.program, &self.types, id);
        }
    }

    /// An enum's methods implementing its interfaces' (#51): each abstract one needs a
    /// method of its name with the interface's parameter and result types (after `this`).
    fn check_enum_impls(&mut self) {
        for (e, def) in self.program.enums.iter().enumerate() {
            let eid = EnumId(e as u32);
            if def.implements.is_empty() {
                continue;
            }
            for (j, idef) in self.program.structs.iter().enumerate() {
                let iface = StructId(j as u32);
                if !idef.is_interface || self.program.enum_iface_args(eid, iface).is_none() {
                    continue;
                }
                for (name, ifn) in &idef.methods {
                    // The interface method's types as this enum implements it.
                    let decl = self.program.func(*ifn);
                    let k = decl.this.map(|t| t.1).or(decl.owner).unwrap_or(iface);
                    let kargs = self.program.enum_iface_args(eid, k).unwrap_or_default();
                    let owner = Ty::type_owner(k);
                    let isig = &self.types.sigs[ifn.0 as usize];
                    let iparams: Vec<Ty> =
                        isig.params.iter().map(|p| p.subst(owner, &kargs)).collect();
                    let iret = isig.ret.subst(owner, &kargs);
                    // (A generic enum's methods own its parameters, first: `T` of the enum is
                    // the method's `T`.)
                    let as_method = |f: FnId, t: &Ty| -> Ty {
                        let ps: Vec<Ty> = def
                            .generics
                            .iter()
                            .enumerate()
                            .map(|(i, g)| Ty::Param(f.0, i as u32, g.name.as_str().into()))
                            .collect();
                        t.subst(Ty::enum_owner(eid), &ps)
                    };
                    let fits =
                        |f: FnId| -> Vec<Ty> { iparams.iter().map(|p| as_method(f, p)).collect() };
                    let found = def
                        .methods
                        .iter()
                        .filter(|(n, _)| n == name)
                        .map(|(_, f)| *f)
                        .find(|f| {
                            self.types.sigs[f.0 as usize].params.get(1..) == Some(&fits(*f)[..])
                        })
                        .or_else(|| {
                            let named: Vec<FnId> = def
                                .methods
                                .iter()
                                .filter(|(n, _)| n == name)
                                .map(|(_, f)| *f)
                                .collect();
                            (named.len() == 1).then(|| named[0])
                        });
                    match found {
                        Some(f) => {
                            let iparams = fits(f);
                            let iret = as_method(f, &iret);
                            let sig = &self.types.sigs[f.0 as usize];
                            let ok = sig.params.get(1..) == Some(&iparams[..])
                                && (sig.ret == iret || sig.ret.is_error() || iret.is_error());
                            if !ok {
                                let show = |ps: &[Ty], r: &Ty| {
                                    let ps: Vec<String> =
                                        ps.iter().map(|p| p.to_string()).collect();
                                    format!("({}): {r}", ps.join(", "))
                                };
                                let fun = self.program.func(f);
                                self.diags.push(
                                    Diagnostic::error(
                                        codes::OVERRIDE_SIGNATURE,
                                        format!(
                                            "`{}` doesn't match the method it implements",
                                            fun.name
                                        ),
                                    )
                                    .primary(
                                        fun.name_span,
                                        format!(
                                            "has type `{}`",
                                            show(sig.params.get(1..).unwrap_or(&[]), &sig.ret)
                                        ),
                                    )
                                    .secondary(
                                        decl.name_span,
                                        format!("`{}` is `{}`", decl.name, show(&iparams, &iret)),
                                    ),
                                );
                            }
                            self.types.enum_impl_methods.insert((eid, *ifn), f);
                        }
                        None if idef.abstract_fns.contains(ifn) => {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::MISSING_IMPL,
                                    format!(
                                        "`{}` doesn't implement `{}.{name}`",
                                        def.name, idef.name
                                    ),
                                )
                                .primary(def.name_span, "declared here")
                                .secondary(decl.name_span, "the interface method"),
                            );
                        }
                        None => {}
                    }
                }
            }
        }
    }

    /// An override (or an interface method's implementation) must take and return the same
    /// types as the method it overrides.
    fn check_overrides(&mut self) {
        let mut pairs = Vec::new();
        for (i, def) in self.program.structs.iter().enumerate() {
            if let Some(base) = def.base {
                let bdef = self.program.struct_def(base);
                for (slot, f) in def.vtable.iter().enumerate() {
                    if let Some(bf) = bdef.vtable.get(slot)
                        && f != bf
                    {
                        pairs.push((*f, *bf, None));
                    }
                }
            }
            if def.is_interface {
                continue;
            }
            for (j, idef) in self.program.structs.iter().enumerate() {
                if !idef.is_interface
                    || !self
                        .program
                        .implements(StructId(i as u32), StructId(j as u32))
                {
                    continue;
                }
                for (name, ifn) in &idef.methods {
                    // A generic interface's method, with the type arguments it's implemented
                    // with (`implements Box<int>`: `T` is `int`, #51).
                    let subst = self.program.method_subst(StructId(i as u32), &[], *ifn);
                    let overloads = def.methods_named(name);
                    let by_params = overloads.len() > 1 || idef.methods_named(name).len() > 1;
                    let iparams: Vec<Ty> = self.types.sigs[ifn.0 as usize]
                        .params
                        .iter()
                        .map(|p| match &subst {
                            Some((o, a)) => p.subst(*o, a),
                            None => p.clone(),
                        })
                        .collect();
                    let f = overloads
                        .iter()
                        .copied()
                        .find(|f| self.types.sigs[f.0 as usize].params == iparams)
                        // (A single method of the name implements it; with overloads, none
                        // with its parameters means the interface's default is used.)
                        .or_else(|| if by_params { None } else { def.method(name) });
                    if let Some(f) = f {
                        if by_params {
                            self.types
                                .impl_methods
                                .insert((StructId(i as u32), *ifn), f);
                        }
                        pairs.push((f, *ifn, subst.clone()));
                    }
                }
            }
        }
        for (f, bf, subst) in pairs {
            // A generic method can't stand in for a non-generic one (or one with other type
            // parameters): calls through the interface or base class pass none (#443).
            let (fun, bfun) = (self.program.func(f), self.program.func(bf));
            if fun.generics.len() != bfun.generics.len() {
                let count = |n: usize| match n {
                    0 => "no type parameters".to_string(),
                    1 => "1 type parameter".to_string(),
                    n => format!("{n} type parameters"),
                };
                self.diags.push(
                    Diagnostic::error(
                        codes::OVERRIDE_SIGNATURE,
                        format!("`{}` doesn't match the method it implements", fun.name),
                    )
                    .primary(fun.name_span, format!("has {}", count(fun.generics.len())))
                    .secondary(
                        bfun.name_span,
                        format!("`{}` has {}", bfun.name, count(bfun.generics.len())),
                    ),
                );
                continue;
            }
            let a = &self.types.sigs[f.0 as usize];
            let substituted;
            let b = match &subst {
                Some((o, args)) => {
                    let s = &self.types.sigs[bf.0 as usize];
                    substituted = FnSig {
                        params: s.params.iter().map(|p| p.subst(*o, args)).collect(),
                        ret: s.ret.subst(*o, args),
                    };
                    &substituted
                }
                None => &self.types.sigs[bf.0 as usize],
            };
            if a.params != b.params || (a.ret != b.ret && !a.ret.is_error() && !b.ret.is_error()) {
                let fun = self.program.func(f);
                let bfun = self.program.func(bf);
                let show = |s: &FnSig| {
                    let ps: Vec<String> = s.params.iter().map(|p| p.to_string()).collect();
                    format!("({}): {}", ps.join(", "), s.ret)
                };
                self.diags.push(
                    Diagnostic::error(
                        codes::OVERRIDE_SIGNATURE,
                        format!("`{}` doesn't match the method it implements", fun.name),
                    )
                    .primary(fun.name_span, format!("has type `{}`", show(a)))
                    .secondary(bfun.name_span, format!("`{}` is `{}`", bfun.name, show(b))),
                );
            }
        }
    }

    /// Parameter defaults, checked against the parameter types (an untyped parameter with a
    /// default takes the default's type).
    fn check_defaults(&mut self, f: &Function) {
        let id = self.stack.last().expect("inside a function").id;
        for (k, d) in f.defaults.iter().enumerate() {
            let Some(d) = d else { continue };
            let p = f.params[k];
            match &f.local(p).ty {
                Some(t) => {
                    self.check(d, &Expect::from(t.clone(), Some(f.local(p).span)));
                }
                None => {
                    let t = self.infer(d);
                    self.types.locals[id.0 as usize][p.0 as usize] = t.clone();
                    self.types.sigs[id.0 as usize].params[k] = t;
                }
            }
        }
    }

    /// Every field must be assigned on every path through a constructor (spec §6.1).
    fn definite_assignment(&mut self, f: &Function, this: LocalId, sid: StructId) {
        let def = self.program.struct_def(sid);
        // (Its own fields: `super(…)` assigned the inherited ones. The initializers are part of the
        // constructor here, in order.)
        let inherited = (def.base).map_or(0, |b| self.program.struct_def(b).fields.len() as u32);
        let unassigned =
            (inherited..def.fields.len() as u32).filter(|i| !def.fields[*i as usize].ty.is_error());
        let id = self.stack.last().expect("inside a function").id;
        let found = crate::unassigned::constructor(
            self.program,
            &self.types,
            (id, f),
            this,
            sid,
            unassigned,
        );
        for (span, i) in found.reads {
            let fd = &def.fields[i as usize];
            self.diags.push(
                Diagnostic::error(
                    codes::UNASSIGNED_FIELD,
                    format!("field `{}` is used before it's assigned", fd.name),
                )
                .primary(span, "it may have no value here")
                .secondary(fd.span, "declared here")
                .help("assign it on every path to here, or give it an initializer"),
            );
        }
        if let Some((span, i)) = found.this {
            let fd = &def.fields[i as usize];
            self.diags.push(
                Diagnostic::error(
                    codes::UNASSIGNED_FIELD,
                    "`this` is used before every field is assigned",
                )
                .primary(span, format!("`{}` may have no value here", fd.name))
                .secondary(fd.span, "declared here")
                .help("assign every field first, then call methods or pass `this` on"),
            );
        }
        for (span, missing) in found.exits {
            let mut names: Vec<&str> = missing
                .iter()
                .filter(|i| !def.fields[**i as usize].preassigned)
                .map(|i| def.fields[*i as usize].name.as_str())
                .collect();
            names.dedup();
            if names.is_empty() {
                continue;
            }
            let list: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
            let first = def.field(names[0]).map(|(_, fd)| fd.span);
            let mut d = Diagnostic::error(
                codes::UNASSIGNED_FIELD,
                format!(
                    "field{} {} not assigned by the constructor",
                    if names.len() == 1 { "" } else { "s" },
                    list.join(", ")
                ),
            )
            .primary(span, "the constructor can finish here");
            if let Some(fs) = first {
                d = d.secondary(fs, "declared here");
            }
            d = d.help("assign every field in each constructor, or give it an initializer");
            self.diags.push(d);
        }
    }

    /// Joins several types: identical, or all widening to one of them. `never` disappears.
    /// The join of returned or `break` values (`unify_all`), each value converted to it
    /// (`return 1` and `return null`: both `int?`, #7).
    fn join_values(&mut self, vals: &[(Ty, Span, Option<ExprId>)], msg: &str) -> Ty {
        let tys: Vec<(Ty, Span)> = vals.iter().map(|(t, s, _)| (t.clone(), *s)).collect();
        let joined = self.unify_all(&tys, msg);
        if !joined.is_error() {
            for (t, _, e) in vals {
                if let Some(e) = e
                    && *t != joined
                    && *t != Ty::Never
                    && !self.types.coercions.contains_key(e)
                {
                    self.types.coercions.insert(*e, joined.clone());
                }
            }
        }
        joined
    }

    fn unify_all(&mut self, tys: &[(Ty, Span)], msg: &str) -> Ty {
        let live: Vec<&(Ty, Span)> = tys.iter().filter(|(t, _)| *t != Ty::Never).collect();
        let Some(first) = live.first() else {
            return Ty::Never;
        };
        let mut acc = first.0.clone();
        for (t, _) in &live[1..] {
            if t.widens_to(&acc) {
                continue;
            }
            if acc.widens_to(t) {
                acc = t.clone();
                continue;
            }
            if t.is_error() || acc.is_error() {
                return Ty::Error;
            }
            // `T` and `null` join to `T?`.
            if *t == Ty::Null && acc != Ty::Void {
                acc = acc.nullable();
                continue;
            }
            if acc == Ty::Null && *t != Ty::Void {
                acc = t.clone().nullable();
                continue;
            }
            let mut d = Diagnostic::error(codes::MISMATCHED_TYPES, msg.to_string());
            for (t, s) in &live {
                d = d.secondary(*s, format!("`{t}`"));
            }
            d.labels[0].primary = true;
            self.diags.push(d);
            return Ty::Error;
        }
        acc
    }

    // ------------------------------------------------------------ blocks and statements

    fn block(&mut self, b: &Block, want: Option<&Expect>) -> Ty {
        // Only the function body's own tail is in tail position.
        let tail_body = std::mem::take(&mut self.tail_body);
        let discard_tail = std::mem::take(&mut self.discard_tail);
        self.narrow.push(HashMap::new());
        let mut diverges = false;
        for s in &b.stmts {
            match s {
                Stmt::Let { var, init, span } => self.let_stmt(*var, init.as_ref(), *span),
                Stmt::Expr(e) => {
                    let t = self.discarded(e);
                    if t == Ty::Never {
                        diverges = true;
                    }
                    self.early_exit_facts(e);
                }
            }
        }
        let t = match &b.tail {
            Some(t) => {
                self.tail_position = tail_body && matches!(t.kind, ExprKind::Tailcall(_));
                match want {
                    Some(w) => self.check(t, w),
                    // An unused value: its branches needn't agree, as for a statement.
                    None if discard_tail => self.discarded(t),
                    None => self.infer(t),
                }
            }
            None if diverges => Ty::Never,
            None => Ty::Void,
        };
        self.narrow.pop();
        t
    }

    /// Checks an expression whose value is unused (a statement, a loop body, the tail of a `void`
    /// function): the branches of an `if` or `try` in it needn't agree, as in TypeScript.
    fn discarded(&mut self, e: &Expr) -> Ty {
        match &e.kind {
            ExprKind::If { .. } | ExprKind::Try { .. } => self.check(e, &Expect::new(Ty::Void)),
            ExprKind::Block(_) => {
                self.discard_tail = true;
                self.infer(e)
            }
            _ => self.infer(e),
        }
    }

    /// `if (x == null) return` narrows `x` for the rest of the block (and `if (c) … else
    /// return` keeps what `c` says).
    fn early_exit_facts(&mut self, e: &Expr) {
        let ExprKind::If { cond, then, else_ } = &e.kind else {
            return;
        };
        let then_exits = *self.types.expr(then.id) == Ty::Never;
        let else_exits = else_
            .as_ref()
            .is_some_and(|x| *self.types.expr(x.id) == Ty::Never);
        let facts = self.facts(cond);
        // (The branch that goes on may have changed them again.)
        let known = match (then_exits, else_exits) {
            (true, false) => match else_ {
                Some(x) => self.still_true(facts.when_false, x),
                None => facts.when_false,
            },
            (false, true) => self.still_true(facts.when_true, then),
            _ => return,
        };
        let scope = self.narrow.last_mut().expect("block scope");
        scope.extend(known);
    }

    fn var_binding(&self, var: Var) -> &'p Binding {
        match var {
            Var::Local(l) => self.func().local(l),
            Var::Global(g) => self.program.global(g),
        }
    }

    fn var_ty(&mut self, var: Var, span: Span) -> Ty {
        match var {
            Var::Local(l) => {
                let f = self.stack.last().unwrap().id;
                self.types.locals[f.0 as usize][l.0 as usize].clone()
            }
            Var::Global(g) => {
                if !self.global_known[g.0 as usize] {
                    let b = self.program.global(g);
                    self.diags.push(
                        Diagnostic::error(
                            codes::MISMATCHED_TYPES,
                            format!("the type of `{}` isn't known here yet", b.name),
                        )
                        .primary(
                            span,
                            "used before the top-level code reaches its declaration",
                        )
                        .secondary(b.span, "declared here")
                        .help(format!("add a type annotation: `{}: T`", b.name)),
                    );
                    self.global_known[g.0 as usize] = true;
                }
                self.types.globals[g.0 as usize].clone()
            }
        }
    }

    fn set_var_ty(&mut self, var: Var, t: Ty) {
        match var {
            Var::Local(l) => {
                let f = self.stack.last().unwrap().id;
                self.types.locals[f.0 as usize][l.0 as usize] = t;
            }
            Var::Global(g) => {
                self.types.globals[g.0 as usize] = t;
                self.global_known[g.0 as usize] = true;
            }
        }
    }

    fn let_stmt(&mut self, var: Var, init: Option<&Expr>, span: Span) {
        let b = self.var_binding(var);
        let t = match (&b.ty, init) {
            (Some(ann), Some(init)) => {
                let origin = Some(b.span);
                self.check(init, &Expect::from(ann.clone(), origin));
                ann.clone()
            }
            (Some(ann), None) => ann.clone(),
            (None, Some(init)) => {
                let t = self.infer(init);
                match t {
                    Ty::Null => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::MISMATCHED_TYPES,
                                "can't infer a type from `null`",
                            )
                            .primary(init.span, "only `null`")
                            .help(format!("declare the type: `{}: T? = null`", b.name)),
                        );
                        Ty::Error
                    }
                    Ty::Void => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::MISMATCHED_TYPES,
                                "this expression has no value",
                            )
                            .primary(init.span, "has type `void`"),
                        );
                        Ty::Error
                    }
                    t => t,
                }
            }
            (None, None) => {
                self.diags.push(
                    Diagnostic::error(
                        codes::MISMATCHED_TYPES,
                        format!("`{}` needs a type or a value", b.name),
                    )
                    .primary(span, "neither a type annotation nor an initializer")
                    .help(format!("write `{}: T` or `{} = value`", b.name, b.name)),
                );
                Ty::Error
            }
        };
        if self.reactive_arg(&t, span).is_some() {
            if b.mutable {
                self.diags.push(
                    Diagnostic::error(codes::REACTIVE, format!("a `let` can't hold a `{t}`"))
                        .primary(b.span, "declared with `let`")
                        .help("declare it with `const`: assigning it writes the cell (spec §16.2)"),
                );
            }
            // `const c = computed(getter)`: assigning `c` would panic, so it's an error.
            if let Some(init) = init
                && let ExprKind::Call { callee, .. } = &init.kind
            {
                let f = match &callee.kind {
                    ExprKind::Fn(id) => Some(*id),
                    _ => self.types.overloads.get(&init.id).copied(),
                };
                if f.is_some() && f == self.program.readonly_computed {
                    self.readonly_cells.insert(var);
                }
            }
        }
        self.set_var_ty(var, t);
    }

    // ------------------------------------------------------------ expressions

    fn infer_with(&mut self, e: &Expr, want: Option<&Expect>) -> Ty {
        if self.reuse == Some(e.id) {
            self.reuse = None;
            let t = self.types.exprs[e.id.0 as usize].clone();
            return self.read_cell(e, t, want);
        }
        let t = self.expr_kind(e, want);
        // What's read through an `immutable` view is immutable too (deeply).
        let t = match &e.kind {
            ExprKind::Member { object, .. } | ExprKind::Index { object, .. }
                if self.through_immutable(object) =>
            {
                self.immutable(t)
            }
            _ => t,
        };
        let t = self.set(e, t);
        let t = self.read_cell(e, t, want);
        if !self.shared().is_empty() && self.runs_code(e) {
            self.forget_shared();
        }
        t
    }

    /// `T` for a `Reactive<T>` (spec §16), outside the core library (where it's an ordinary
    /// class).
    fn reactive_arg(&self, t: &Ty, span: Span) -> Option<Ty> {
        match t {
            Ty::Class(sid, _, args)
                if Some(*sid) == self.program.reactive_class
                    && !self.program.prelude_files.contains(&span.file) =>
            {
                args.first().cloned()
            }
            _ => None,
        }
    }

    /// Naming a reactive binding (a variable or a field holding a `Reactive<T>`) reads its
    /// value, unless a `Reactive<T>` is expected (spec §16.2): lowering turns it into a
    /// tracked `__get()`.
    fn read_cell(&mut self, e: &Expr, t: Ty, want: Option<&Expect>) -> Ty {
        if !matches!(e.kind, ExprKind::Var(_) | ExprKind::Member { .. }) {
            return t;
        }
        let Some(inner) = self.reactive_arg(&t, e.span) else {
            return t;
        };
        if want.is_some_and(|w| self.reactive_arg(&w.ty, e.span).is_some()) {
            return t;
        }
        self.types.cell_reads.insert(e.id, t);
        self.types.uses_reactivity = true;
        self.types.exprs[e.id.0 as usize] = inner.clone();
        inner
    }

    /// `immutable t`, or just `t` when it holds no references (a copy can't reach anything).
    fn immutable(&self, t: Ty) -> Ty {
        match t {
            Ty::Immutable(_) | Ty::Error => t,
            t if self.pure_value(&t) => t,
            t => Ty::Immutable(Box::new(t)),
        }
    }

    /// Whether values of `t` contain no references (copies are fully independent).
    fn pure_value(&self, t: &Ty) -> bool {
        match t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Null | Ty::Range(_) => {
                true
            }
            Ty::Lits(b, _) | Ty::Distinct(_, _, b) | Ty::Nullable(b) | Ty::Fixed(b, _) => {
                self.pure_value(b)
            }
            Ty::Tuple(ts) => ts.iter().all(|t| self.pure_value(t)),
            Ty::Struct(sid, _, args) => self
                .program
                .struct_def(*sid)
                .fields
                .iter()
                .all(|f| self.pure_value(&f.ty.subst(Ty::type_owner(*sid), args))),
            Ty::Enum(eid, _, args) => self.program.enum_def(*eid).variants.iter().all(|v| {
                v.fields
                    .iter()
                    .all(|f| self.pure_value(&f.ty.subst(Ty::enum_owner(*eid), args)))
            }),
            Ty::Union(_, ms) => ms.iter().all(|m| self.pure_value(m)),
            _ => false,
        }
    }

    /// Whether `e` reaches its value through an `immutable` view (or the `this` of a
    /// `readonly` method), so it mustn't be mutated.
    fn through_immutable(&self, e: &Expr) -> bool {
        if matches!(self.types.expr(e.id), Ty::Immutable(_)) {
            return true;
        }
        match &e.kind {
            ExprKind::Var(Var::Local(l)) => self
                .stack
                .last()
                .is_some_and(|c| c.readonly_this == Some(*l)),
            ExprKind::Member { object, .. } | ExprKind::Index { object, .. } => {
                self.through_immutable(object)
            }
            _ => false,
        }
    }

    /// A `readonly` field can only be assigned by its type's constructors.
    fn check_readonly_field(&mut self, ot: &Ty, name: &str, span: Span) {
        let (Ty::Struct(sid, _, _) | Ty::Class(sid, _, _)) = ot else {
            return;
        };
        let def = self.program.struct_def(*sid);
        let Some((_, fd)) = def.field(name) else {
            return;
        };
        if !fd.readonly {
            return;
        }
        let f = self.func();
        // (The hidden `__initFields` runs a constructor's field initializers, #58.)
        let in_ctor = (f.name.ends_with(".constructor") || f.name.ends_with(".__initFields"))
            && f.owner == Some(*sid);
        if !in_ctor {
            self.diags.push(
                Diagnostic::error(codes::READONLY_FIELD, format!("`{name}` is `readonly`"))
                    .primary(span, "assigned outside a constructor")
                    .secondary(fd.span, "declared `readonly` here"),
            );
        }
    }

    fn immutable_mutation(&mut self, span: Span, what: &str) {
        self.diags.push(
            Diagnostic::error(codes::IMMUTABLE_MUTATION, format!("can't {what} through an `immutable` view"))
                .primary(span, "the value is immutable here")
                .note("`immutable T` is deep: nothing reachable through it can change, and only `readonly` methods can be called"),
        );
    }

    fn expr_kind(&mut self, e: &Expr, want: Option<&Expect>) -> Ty {
        // A literal checked against literal types or a union (`T?` of one too) picks the
        // member it fits.
        fn lit_target(t: &Ty) -> bool {
            match t {
                Ty::Lits(..) | Ty::Union(..) => true,
                Ty::Nullable(inner) => matches!(**inner, Ty::Lits(..) | Ty::Union(..)),
                _ => false,
            }
        }
        match &e.kind {
            ExprKind::Int(v, None) if want.is_some_and(|w| lit_target(&w.ty)) => {
                let w = want.expect("checked");
                self.lit_in(e, &LitVal::Int(*v as i128), &w.ty)
            }
            ExprKind::Int(v, suffix) => self.int_lit(e, *v as i128, *suffix, want),
            ExprKind::Float(_, suffix) => match (suffix, want.map(|w| &w.ty)) {
                (Some(s), _) => suffix_ty(*s),
                (None, Some(d @ Ty::Distinct(_, _, b))) if matches!(**b, Ty::Float(_)) => d.clone(),
                (None, Some(Ty::Float(f))) => Ty::Float(*f),
                (None, Some(Ty::Nullable(inner))) if matches!(**inner, Ty::Float(_)) => {
                    (**inner).clone()
                }
                _ => Ty::NUMBER,
            },
            ExprKind::Str(s) if want.is_some_and(|w| lit_target(&w.ty)) => {
                let w = want.expect("checked");
                self.lit_in(e, &LitVal::Str(s.as_str().into()), &w.ty)
            }
            ExprKind::Bool(b) if want.is_some_and(|w| lit_target(&w.ty)) => {
                let w = want.expect("checked");
                self.lit_in(e, &LitVal::Bool(*b), &w.ty)
            }
            ExprKind::TypeOf(inner) => {
                self.infer(inner);
                Ty::Str
            }
            ExprKind::Arena { body, first, end } => {
                let f = self.stack.last().expect("inside a function").id;
                self.arenas.push((f, *first, *end));
                let t = self.block(body, want);
                self.arenas.pop();
                if self.holds_refs(&t) {
                    let at = body.tail.as_ref().map_or(body.span, |t| t.span);
                    self.arena_escape(at, &format!("the block's value (`{t}`) holds references"));
                }
                t
            }
            ExprKind::RawArenaAlloc { ty, arena, count } => {
                self.require_unsafe(e.span, "arena allocation");
                self.check(arena, &Expect::new(Ty::INT));
                self.check(count, &Expect::new(Ty::INT));
                // (Generic code is unchecked: `Arena.alloc<T>`.)
                if self.holds_refs(ty) && !matches!(ty, Ty::Param(..)) {
                    self.diags.push(
                        Diagnostic::error(
                            codes::POD_REFERENCE,
                            format!("`{ty}` holds references, which arena memory doesn't trace"),
                        )
                        .primary(e.span, "allocate plain data here"),
                    );
                }
                Ty::Ref(Box::new(ty.clone()))
            }
            ExprKind::Unsafe(b) => {
                self.unsafe_depth += 1;
                let t = self.block(b, want);
                self.unsafe_depth -= 1;
                t
            }
            ExprKind::WorkerTake { ty, handle } => {
                self.check(handle, &Expect::new(Ty::INT));
                ty.clone()
            }
            ExprKind::ThrowUnchecked(inner) | ExprKind::ExitUncaught(inner) => {
                if let Some(err) = self.program.error_class {
                    let et = Ty::Class(err, "Error".into(), std::sync::Arc::from([]));
                    self.check(inner, &Expect::new(et));
                }
                Ty::Never
            }
            ExprKind::PtrOf(inner) => {
                self.require_unsafe(e.span, "`ptr.of`");
                let t = self.infer(inner);
                let place = matches!(
                    inner.kind,
                    ExprKind::Var(_) | ExprKind::Member { .. } | ExprKind::Index { .. }
                );
                if !place && !t.is_error() {
                    self.diags.push(
                        Diagnostic::error(
                            codes::MISMATCHED_TYPES,
                            "`ptr.of` needs a variable, a field or an element",
                        )
                        .primary(inner.span, "not a place in memory"),
                    );
                    return Ty::Error;
                }
                if t.is_error() {
                    return Ty::Error;
                }
                // A class value is a reference to a GC object: its address is never the data C
                // wants (#83).
                if let Ty::Class(_, name, _) = t.erase() {
                    let bytes = matches!(&*name, "ArrayBuffer" | "Uint8Array");
                    let mut d = Diagnostic::error(
                        codes::MISMATCHED_TYPES,
                        format!("`ptr.of` can't take a `{name}`: a class value is a reference to a managed object"),
                    )
                    .primary(inner.span, "a class reference");
                    if bytes {
                        d = d.help("`ptr.bytes(view)` points at a buffer's or a view's bytes");
                    }
                    self.diags.push(d);
                    return Ty::Error;
                }
                Ty::Ref(Box::new(t.erase()))
            }
            ExprKind::SizeOf { align, .. } => {
                self.require_unsafe(e.span, if *align { "`alignof`" } else { "`sizeof`" });
                Ty::Int(IntTy::Usize)
            }
            ExprKind::BitCast(inner, to) => {
                self.require_unsafe(e.span, "`unsafe.cast`");
                let from = self.infer(inner);
                let bits = |t: &Ty| match t.erase() {
                    Ty::Int(it) => Some(it.bits()),
                    Ty::Float(FloatTy::F32) => Some(32),
                    Ty::Float(FloatTy::F64) => Some(64),
                    _ => None,
                };
                match (bits(&from), bits(to)) {
                    (Some(a), Some(b)) if a == b => {}
                    _ if from.is_error() || to.is_error() => {}
                    _ => self.diags.push(
                        Diagnostic::error(
                            codes::INVALID_CAST,
                            format!("`unsafe.cast` from `{from}` to `{to}`"),
                        )
                        .primary(e.span, "not two number types of the same size"),
                    ),
                }
                to.clone()
            }
            ExprKind::Str(s) => {
                let wants_char = matches!(want.map(|w| &w.ty), Some(Ty::Char));
                if wants_char {
                    if s.chars().count() == 1 {
                        return Ty::Char;
                    }
                    self.diags.push(
                        Diagnostic::error(codes::MISMATCHED_TYPES, "mismatched types")
                            .primary(
                                e.span,
                                format!(
                                    "expected `char`, found a string of {} characters",
                                    s.chars().count()
                                ),
                            )
                            .note(
                                "a `char` literal is a string literal with exactly one character",
                            ),
                    );
                    return Ty::Error;
                }
                Ty::Str
            }
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Null => Ty::Null,
            ExprKind::Var(v) => {
                if let Some(t) = self.narrowed(*v).cloned() {
                    self.types.narrowed.insert(e.id);
                    return t;
                }
                self.var_ty(*v, e.span)
            }
            ExprKind::Fn(id) if self.program.func(*id).generics.is_empty() => self.fn_value(e, *id),
            ExprKind::FnAddr(id) if self.program.func(*id).generics.is_empty() => {
                // A C function pointer to a top-level function (spec §12.1).
                let g = self.program.func(*id);
                if (g.ret.is_none() || g.infer_throws)
                    && self.state[id.0 as usize] == FnState::Unchecked
                {
                    self.check_fn(*id);
                }
                let sig = self.types.sigs[id.0 as usize].clone();
                let ts = self.types.fn_throws[id.0 as usize].clone();
                if !ts.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNHANDLED_ERROR,
                            "a function C calls back can't throw",
                        )
                        .primary(e.span, "this function throws")
                        .help("catch its errors inside it"),
                    );
                }
                Ty::Ref(Box::new(Ty::Fn(
                    sig.params.into(),
                    Box::new(sig.ret),
                    Vec::new().into(),
                )))
            }
            ExprKind::Fn(_) | ExprKind::FnAddr(_) | ExprKind::Builtin(_) => {
                self.diags.push(
                    Diagnostic::error(
                        codes::NOT_IMPLEMENTED,
                        "generic and built-in functions as values aren't implemented yet",
                    )
                    .primary(e.span, "call it instead, or wrap it in a closure"),
                );
                Ty::Error
            }
            ExprKind::Closure(id) => self.closure(e, *id, want),
            ExprKind::Comptime { f, .. } => {
                // Checked as a lambda of no parameters returning what's wanted; what it
                // throws is inferred (`{error}` in the throws list) and fails the build.
                let want = want.map(|w| {
                    Expect::from(
                        Ty::Fn(
                            std::sync::Arc::from([]),
                            Box::new(w.ty.clone()),
                            std::sync::Arc::from([Ty::Error]),
                        ),
                        w.origin,
                    )
                });
                if self.checked_thunks.insert(*f) {
                    self.closure(e, *f, want.as_ref());
                }
                self.types.sigs[f.0 as usize].ret.clone()
            }
            ExprKind::Overloaded(cands) => {
                let cands = cands.clone();
                self.overload_value(e, &cands, want)
            }
            ExprKind::NamedArg { value, .. } | ExprKind::Spread(value) => {
                self.infer(value);
                self.diags.push(
                    Diagnostic::error(
                        codes::INVALID_OPERANDS,
                        "named and spread arguments only work in calls",
                    )
                    .primary(e.span, "not a call argument"),
                );
                Ty::Error
            }
            ExprKind::Tailcall(inner) => self.tailcall(e, inner, want),
            ExprKind::TryOpt(inner) => match self.infer(inner) {
                t @ (Ty::Void | Ty::Never | Ty::Error | Ty::Nullable(_)) => t,
                t => t.nullable(),
            },
            ExprKind::TryBang(inner) => match want {
                Some(w) => self.check(inner, w),
                None => self.infer(inner),
            },
            ExprKind::Yield(inner) => {
                let id = self.stack.last().expect("inside a function").id;
                let elem = match &self.types.sigs[id.0 as usize].ret {
                    Ty::Nullable(t) => (**t).clone(),
                    t => t.clone(),
                };
                self.check(inner, &Expect::new(elem));
                Ty::Void
            }
            ExprKind::Throw(inner) => {
                let t = self.infer(inner);
                let ok = match (&t, self.program.error_class) {
                    (Ty::Class(sid, ..), Some(err)) => self.program.is_subclass(*sid, err),
                    // `E extends Throwable` (or `Error`): its instance's type is thrown (#52).
                    (Ty::Param(..), _) => self.bounds_of(&t).iter().any(|b| {
                        *b == Bound::Error
                            || matches!(b, Bound::Iface(i) if Some(*i) == self.program.throwable_iface)
                    }),
                    _ => t.is_error() || self.program.throw_tag(&t).is_some(),
                };
                if !ok {
                    self.diags.push(
                        Diagnostic::error(codes::NOT_THROWABLE, format!("`{t}` can't be thrown"))
                            .primary(inner.span, "not an `Error`")
                            .help("throw an `Error` (or subclass) instance, or a value of a struct or enum that implements `Throwable`"),
                    );
                }
                Ty::Never
            }
            ExprKind::Try {
                body,
                catches,
                finally,
                ..
            } => {
                let statement = want.is_some_and(|w| w.ty == Ty::Void);
                let want = want.filter(|w| w.ty != Ty::Void);
                let mut results: Vec<(&Expr, Ty)> = Vec::new();
                let t = match want {
                    Some(w) => self.check(body, w),
                    None if statement => self.discarded(body),
                    None => self.infer(body),
                };
                results.push((body, t));
                let err = match self.program.error_class {
                    Some(sid) => self.program.struct_def(sid).self_ty(sid),
                    None => Ty::Error,
                };
                for c in catches {
                    // `catch (e: ParseFail)` catches a lightweight throwable; other clauses
                    // look at an `Error`.
                    match &c.pat.kind {
                        PatKind::Type { ty, .. } if self.program.throw_tag(ty).is_some() => {
                            let ty = ty.clone();
                            self.check_pattern(&c.pat, &ty)
                        }
                        // `catch (e: E)` with `E extends Throwable` (or `Error`): whatever the
                        // instance's `E` is, struct, enum or class (#52).
                        PatKind::Type { ty: ty @ Ty::Param(..), .. }
                            if self.bounds_of(ty).iter().any(|b| {
                                *b == Bound::Error
                                    || matches!(b, Bound::Iface(i) if Some(*i) == self.program.throwable_iface)
                            }) =>
                        {
                            let ty = ty.clone();
                            self.check_pattern(&c.pat, &ty)
                        }
                        _ => self.check_pattern(&c.pat, &err),
                    }
                    let t = match want {
                        Some(w) => self.check(&c.body, w),
                        None if statement => self.discarded(&c.body),
                        None => self.infer(&c.body),
                    };
                    results.push((&c.body, t));
                }
                if let Some(f) = finally {
                    self.infer(f);
                }
                match want {
                    _ if statement => Ty::Void,
                    Some(w) => w.ty.clone(),
                    None => self.unify_exprs(&results, "`try` and `catch` have different types"),
                }
            }
            ExprKind::Unary(op, inner) => self.unary(e, *op, inner, want),
            ExprKind::Binary(op, l, r) => self.binary(e, *op, l, r, want),
            ExprKind::Assign {
                op: None,
                target: Target::Index { object, index, .. },
                value,
            } if {
                let ot = self.peek_type(object);
                matches!(ot, Some(Ty::Struct(..) | Ty::Class(..)))
            } =>
            {
                // `obj[i] = v` through `operator []=`.
                let ot = self.infer(object);
                match self.operator_for(&ot, "op[]=", Some(index)) {
                    Some(m) => {
                        self.types.op_calls.insert(e.id, m);
                        let args = [index, value];
                        let sig = self.types.sigs[m.0 as usize].clone();
                        if sig.params.len() == 2 {
                            self.check(args[0], &Expect::new(sig.params[0].clone()));
                            self.check(args[1], &Expect::new(sig.params[1].clone()));
                        }
                    }
                    None => {
                        self.infer(index);
                        self.infer(value);
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{ot}` has no `[]=` operator"),
                            )
                            .primary(e.span, "can't assign to an element"),
                        );
                    }
                }
                Ty::Void
            }
            ExprKind::Assign { op, target, value }
                if !(op.is_none() && self.gives_cell(e, target, value))
                    && self.reactive_target(target, e.span).is_some() =>
            {
                let inner = self.reactive_target(target, e.span).expect("checked");
                self.write_cell(e, target);
                match op {
                    None => {
                        self.check(value, &Expect::new(inner));
                    }
                    // (`&&=`, `||=` and `??=` too, #71: lowering writes only when they would.)
                    Some(op) => {
                        self.compound(e, *op, inner, value);
                    }
                }
                Ty::Void
            }
            ExprKind::Assign { op, target, value } => {
                let (vt, origin) = self.target_ty(target);
                self.check_assignable(target, e.span);
                if !self.arenas.is_empty() && self.holds_refs(&vt) {
                    let root = match target {
                        Target::Var(v) => Some(*v),
                        Target::Field { object, .. } | Target::Index { object, .. } => {
                            root_var(object)
                        }
                    };
                    if let Some(v) = root
                        && self.outside_arena(v)
                    {
                        self.arena_escape(e.span, "a reference is stored outside the block");
                    }
                }
                match op {
                    None => {
                        self.check(value, &Expect::from(vt, origin));
                    }
                    // `counts.x ??= 0`: a record may not have the key.
                    Some(BinOp::Nullish)
                        if matches!(target, Target::Field { id, .. }
                            if self.types.records.contains(id)) =>
                    {
                        self.check(value, &Expect::from(vt, origin));
                    }
                    Some(op) => {
                        self.check_readable(target, &vt);
                        self.compound(e, *op, vt, value);
                    }
                }
                // The value is checked first: `cur = cur.next` reads the narrowed `cur`.
                if let Target::Var(v) = target {
                    self.forget(*v);
                }
                Ty::Void
            }
            ExprKind::Object {
                ty,
                anon,
                fields,
                type_args,
            } => self.object(e, *ty, *anon, fields, type_args, want),
            ExprKind::RestOf { object, without } => self.rest_of(e, object, without),
            ExprKind::IncDec { target, .. } => {
                if let Target::Var(v) = target {
                    self.forget(*v);
                }
                if let Some(inner) = self.reactive_target(target, e.span) {
                    self.write_cell(e, target);
                    if !inner.is_int() && !inner.is_error() {
                        self.invalid_operand(e.span, "`++`/`--`", &inner, "an integer");
                        return Ty::Error;
                    }
                    self.steps_literal(e, &inner);
                    return inner;
                }
                self.check_assignable(target, e.span);
                let (t, _) = self.target_ty(target);
                self.check_readable(target, &t);
                if !t.is_int() && !t.is_error() {
                    self.invalid_operand(e.span, "`++`/`--`", &t, "an integer");
                    return Ty::Error;
                }
                self.steps_literal(e, &t);
                t
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if let ExprKind::Overloaded(cands) = &callee.kind {
                    self.set(callee, Ty::Void);
                    let Some(id) = self.pick_overload(e, cands, args) else {
                        return Ty::Error;
                    };
                    self.types.overloads.insert(e.id, id);
                    // (An overloaded or generic `unsafe function` needs `unsafe` too.)
                    if self.program.func(id).is_unsafe {
                        self.require_unsafe(e.span, "calling an `unsafe function`");
                    }
                    if !self.program.func(id).generics.is_empty() {
                        return self.call_generic(e, id, args, type_args);
                    }
                    return self.call_fn(e, id, args);
                }
                if let ExprKind::Fn(id) = callee.kind
                    && !self.program.func(id).generics.is_empty()
                {
                    self.set(callee, Ty::Void);
                    if self.program.func(id).is_unsafe {
                        self.require_unsafe(e.span, "calling an `unsafe function`");
                    }
                    return self.call_generic(e, id, args, type_args);
                }
                if !type_args.is_empty() && matches!(callee.kind, ExprKind::Member { .. }) {
                    self.method_type_args = type_args.clone();
                } else if let Some(t) = type_args.first() {
                    let _ = t;
                    self.diags.push(
                        Diagnostic::error(
                            codes::WRONG_ARG_COUNT,
                            "type arguments for a function that isn't generic",
                        )
                        .primary(callee.span, "takes no type arguments"),
                    );
                }
                self.call(e, callee, args)
            }
            ExprKind::Member {
                object,
                name,
                name_span,
            } => {
                let ot = self.infer(object).strip_immutable();
                match (&ot, name.as_str()) {
                    (Ty::Str | Ty::Array(_) | Ty::Fixed(..) | Ty::FixedN(..), "length") => Ty::INT,
                    (Ty::Range(it), "start" | "end") => Ty::Int(*it),
                    (Ty::Error, _) => Ty::Error,
                    (Ty::Struct(sid, _, args), _) => {
                        self.recv_args = args.to_vec();
                        self.field(e.id, *sid, name, *name_span)
                    }
                    (Ty::Class(sid, _, args), _) => {
                        self.recv_args = args.to_vec();
                        self.class_member(e.id, *sid, name, *name_span, want)
                    }
                    (Ty::Variant(eid, v, _), _) => {
                        let var = &self.program.enum_def(*eid).variants[*v as usize];
                        match var.field(name) {
                            Some((i, f)) => {
                                self.types.variant_fields.insert(e.id, (*v, i as u32));
                                f.ty.clone()
                            }
                            None => {
                                self.diags.push(
                                    Diagnostic::error(
                                        codes::UNKNOWN_MEMBER,
                                        format!("`{ot}` with `{}` has no field `{name}`", var.name),
                                    )
                                    .primary(*name_span, "unknown field"),
                                );
                                Ty::Error
                            }
                        }
                    }
                    (Ty::Enum(eid, _, _), _)
                        if matches!(&self.program.enum_def(*eid).origin,
                            crate::hir::EnumOrigin::Discriminated(d) if d == name) =>
                    {
                        // The discriminant is field 0 of every variant.
                        let def = self.program.enum_def(*eid);
                        let ty = def
                            .variants
                            .first()
                            .map_or(Ty::Error, |v| v.fields[0].ty.clone());
                        let all: Vec<LitVal> = def
                            .variants
                            .iter()
                            .filter_map(|v| match &v.fields[0].ty {
                                Ty::Lits(_, ls) => ls.first().cloned(),
                                _ => None,
                            })
                            .collect();
                        self.types.variant_fields.insert(e.id, (0, 0));
                        match ty {
                            Ty::Lits(b, _) => Ty::Lits(b, all.into()),
                            t => t,
                        }
                    }
                    (Ty::Enum(eid, _, _), _)
                        if matches!(
                            self.program.enum_def(*eid).origin,
                            crate::hir::EnumOrigin::Discriminated(_)
                        ) =>
                    {
                        self.diags.push(
                            Diagnostic::error(
                                codes::UNKNOWN_MEMBER,
                                format!("`{ot}` has no member `{name}` in every case"),
                            )
                            .primary(*name_span, "check the discriminant first")
                            .help(match object.kind {
                                ExprKind::Var(v) if self.is_cell(v, object.span) => self
                                    .check_first(object, &ot, name)
                                    .expect("help for a cell"),
                                _ => "narrow it, e.g. `if (e.kind == \"click\") e.x`".into(),
                            }),
                        );
                        Ty::Error
                    }
                    _ => {
                        let mut d = Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("`{ot}` has no member `{name}`"),
                        )
                        .primary(*name_span, "unknown member");
                        if let Some(help) = self.check_first(object, &ot, name) {
                            d = d.help(help);
                        }
                        self.diags.push(d);
                        Ty::Error
                    }
                }
            }
            ExprKind::Index { object, index, .. } => {
                let ot = self.infer(object).strip_immutable();
                match ot {
                    Ty::Str => {
                        self.check(index, &Expect::new(Ty::INT));
                        Ty::Char
                    }
                    Ty::Array(t) | Ty::Fixed(t, _) | Ty::FixedN(t, _) => {
                        self.check(index, &Expect::new(Ty::INT));
                        *t
                    }
                    Ty::Tuple(ts) => self.tuple_index(&ts, index),
                    Ty::Error => {
                        self.infer(index);
                        Ty::Error
                    }
                    t @ (Ty::Struct(..) | Ty::Class(..))
                        if self.operator_for(&t, "op[]", None).is_some() =>
                    {
                        let m = self.operator_for(&t, "op[]", Some(index)).expect("checked");
                        self.types.op_calls.insert(e.id, m);
                        self.call_fn(e, m, std::slice::from_ref(index))
                    }
                    _ => {
                        self.infer(index);
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{ot}` can't be indexed"),
                            )
                            .primary(object.span, format!("has type `{ot}`")),
                        );
                        Ty::Error
                    }
                }
            }
            ExprKind::Template { parts, .. } => {
                for p in parts {
                    let t = self.infer(&p.expr);
                    // `Formattable` values format themselves (`${x}`, `${x:spec}`); `:?` stays
                    // the debug form.
                    // (A struct's `toString()` is its string form where there's no spec, #57.)
                    let plain = p.spec.as_deref().is_none_or(str::is_empty);
                    let m = if plain {
                        self.string_method(&t)
                    } else {
                        self.formattable_method(&t)
                    };
                    if !p.spec.as_deref().is_some_and(|s| s.ends_with('?'))
                        && let Some(m) = m
                    {
                        self.types.formattables.insert(p.expr.id, m);
                        continue;
                    }
                    let compound = crate::format::is_compound(&t);
                    let debug = compound && p.spec.as_deref().is_some_and(|s| s.ends_with('?'));
                    if !is_printable(&t) && !debug {
                        if compound {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::INVALID_OPERANDS,
                                    format!("`{t}` has no string form"),
                                )
                                .primary(p.expr.span, "a compound value in a template")
                                .help("show its fields with the debug format: `${value:?}`"),
                            );
                            continue;
                        }
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{t}` can't be put in a template"),
                            )
                            .primary(p.expr.span, "has no string form"),
                        );
                        continue;
                    }
                    if let Some(spec) = &p.spec {
                        self.format_spec(&p.expr, spec);
                    }
                }
                Ty::Str
            }
            ExprKind::If { cond, then, else_ } => self.if_expr(cond, then, else_.as_deref(), want),
            ExprKind::Block(b) => self.block(b, want),
            ExprKind::Loop(b) => {
                self.forget_assigned(&[e]);
                let want = want.filter(|w| w.ty != Ty::Void).cloned();
                self.ctx().loops.push(LoopCtx {
                    produces_value: true,
                    want: want.clone(),
                    breaks: Vec::new(),
                });
                self.discard_tail = true;
                self.block(b, None);
                let breaks = self.ctx().loops.pop().unwrap().breaks;
                if breaks.is_empty() {
                    return Ty::Never;
                }
                if let Some(w) = want {
                    // Break values were already checked against the expectation.
                    return w.ty;
                }
                self.join_values(&breaks, "`break` values have different types")
            }
            ExprKind::While {
                cond, body, update, ..
            } => {
                self.forget_assigned(&[e]);
                self.check(cond, &Expect::new(Ty::Bool));
                let facts = self.facts(cond);
                self.ctx().loops.push(LoopCtx {
                    produces_value: false,
                    want: None,
                    breaks: Vec::new(),
                });
                self.with_facts(facts.when_true, |c| {
                    c.discarded(body);
                    if let Some(u) = update {
                        c.infer(u);
                    }
                });
                self.ctx().loops.pop();
                Ty::Void
            }
            ExprKind::Break(value) => {
                // The innermost loop; `want` of an enclosing `loop` is passed via break types.
                let want = self.ctx().loops.last().and_then(|l| l.want.clone());
                let t = match (value, &want) {
                    (Some(v), Some(w)) => self.check(v, w),
                    (Some(v), None) => self.infer(v),
                    (None, _) => Ty::Void,
                };
                if let Some(l) = self.ctx().loops.last_mut()
                    && l.produces_value
                {
                    l.breaks.push((
                        t,
                        value.as_ref().map_or(e.span, |v| v.span),
                        value.as_ref().map(|v| v.id),
                    ));
                }
                Ty::Never
            }
            ExprKind::Continue => Ty::Never,
            ExprKind::Return(value) => {
                self.ret(e, value.as_deref());
                let f = self.stack.last().expect("inside a function").id;
                if let Some(v) = value
                    && self.arenas.iter().any(|a| a.0 == f)
                    && self.holds_refs(&self.types.expr(v.id).clone())
                {
                    self.arena_escape(e.span, "a reference is returned from inside the block");
                }
                Ty::Never
            }
            ExprKind::As(inner, to) => {
                // `[] as T[]`, `null as T?`, `{} as R`: TypeScript's way to type a value that
                // has no type of its own; the cast gives it the expected type.
                let typed_by_cast = tuple_rows(inner).is_some()
                    || matches!(
                        &inner.kind,
                        ExprKind::Null | ExprKind::Object { ty: None, .. }
                    )
                    || matches!(&inner.kind, ExprKind::Array(xs) if xs.is_empty());
                let from = if typed_by_cast {
                    self.check(inner, &Expect::new(to.clone()))
                } else {
                    self.infer(inner)
                };
                // Distinct types convert like their base types.
                let ok = match (&from.erase(), &to.erase()) {
                    (a, b) if a == b => true,
                    (Ty::Int(_) | Ty::Float(_), Ty::Int(_) | Ty::Float(_)) => true,
                    (Ty::Char, Ty::Int(_)) => true,
                    (Ty::Int(IntTy::U8 | IntTy::U32), Ty::Char) => true,
                    // Raw pointers to any other pointee (`ptr<void>` for C; spec §12.1).
                    (Ty::Ref(_), Ty::Ref(_)) => true,
                    // A checked conversion out of `unknown` (#53): panics if it holds another
                    // type.
                    (Ty::Unknown, _) | (_, Ty::Unknown) => true,
                    // Null pointers too (`ptr<T>?`, address 0).
                    (Ty::Ref(_), Ty::Nullable(b)) => matches!(**b, Ty::Ref(_)),
                    (Ty::Nullable(a), Ty::Nullable(b)) => {
                        matches!(**a, Ty::Ref(_)) && matches!(**b, Ty::Ref(_))
                    }
                    (Ty::Error, _) | (_, Ty::Error) => true,
                    _ => false,
                };
                if !ok {
                    self.diags.push(
                        Diagnostic::error(
                            codes::INVALID_CAST,
                            format!("can't convert `{from}` to `{to}` with `as`"),
                        )
                        .primary(e.span, "invalid conversion")
                        .note("`as` converts between numeric types (and `char` ↔ integer codes)"),
                    );
                    return Ty::Error;
                }
                to.clone()
            }
            ExprKind::Array(elems) => self.array_lit(e, elems, want),
            ExprKind::Repeat { value, count } => self.repeat_lit(e, value, *count, want),
            ExprKind::RepeatN { value, count } => {
                let want_elem = match want.map(|w| &w.ty) {
                    Some(Ty::FixedN(t, n)) if **n == *count => Some((**t).clone()),
                    _ => None,
                };
                let t = match want_elem {
                    Some(t) => {
                        self.check(value, &Expect::new(t.clone()));
                        t
                    }
                    None => self.infer(value),
                };
                if t.is_error() {
                    return Ty::Error;
                }
                Ty::FixedN(Box::new(t), Box::new(count.clone()))
            }
            ExprKind::ConstParam(t) => self.const_param_ty(t),
            ExprKind::TypeInfo { member, elem, .. } => match member {
                TypeMember::Name | TypeMember::Kind => Ty::Str,
                TypeMember::Fields | TypeMember::Methods => Ty::Array(Box::new(elem.clone())),
            },
            ExprKind::TypeValue(t) => {
                self.diags.push(
                    Diagnostic::error(codes::NOT_A_VALUE, format!("`{t}` is a type, not a value"))
                        .primary(e.span, "type used as a value"),
                );
                Ty::Error
            }
            ExprKind::Range { start, end } => self.range(e, start, end, want),
            ExprKind::ForOf { var, iter, body } => {
                self.forget_assigned(&[body]);
                let it = self.infer(iter);
                let elem = match &it {
                    Ty::Range(i) => Ty::Int(*i),
                    Ty::Array(t) | Ty::Fixed(t, _) | Ty::FixedN(t, _) => (**t).clone(),
                    Ty::Str => Ty::Char,
                    Ty::Error => Ty::Error,
                    Ty::Class(sid, _, args) if Some(*sid) == self.program.iterator_class => {
                        args.first().cloned().unwrap_or(Ty::Error)
                    }
                    other if self.iterable_elem(iter, other).is_some() => {
                        self.iterable_elem(iter, other).expect("checked")
                    }
                    other => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{other}` isn't iterable"),
                            )
                            .primary(iter.span, format!("has type `{other}`"))
                            .note("`for-of` works over arrays, fixed arrays, ranges, strings, iterators and types with an `iterator()` method"),
                        );
                        Ty::Error
                    }
                };
                self.set_var_ty(Var::Local(*var), elem);
                self.ctx().loops.push(LoopCtx {
                    produces_value: false,
                    want: None,
                    breaks: Vec::new(),
                });
                self.discarded(body);
                self.ctx().loops.pop();
                Ty::Void
            }
            ExprKind::Variant {
                enum_,
                variant,
                args,
            } => self.variant(e, *enum_, *variant, args.as_deref(), want),
            ExprKind::New {
                class,
                args,
                type_args,
                ..
            } if !self.program.struct_def(*class).generics.is_empty() => {
                // A generic class: its type arguments are given, expected, or inferred from
                // the constructor's arguments.
                let def = self.program.struct_def(*class);
                let Some(ctor) = self.pick_ctor(e, *class, args) else {
                    for a in args {
                        self.infer(a);
                    }
                    self.diags.push(
                        Diagnostic::error(
                            codes::WRONG_ARG_COUNT,
                            format!(
                                "`{}` has no constructor taking {} arguments",
                                def.name,
                                args.len()
                            ),
                        )
                        .primary(e.span, "no matching constructor"),
                    );
                    return Ty::Error;
                };
                let explicit = match (type_args.is_empty(), want.map(|w| &w.ty)) {
                    (false, _) => type_args.clone(),
                    // An async lambda's promise: its result type's arguments (#52).
                    (true, _) if self.program.async_promises.contains(&e.id) => {
                        match self.stack.last().map(|c| &c.ret) {
                            Some(Ret::Declared(Ty::Class(s, _, a), _)) if s == class => a.to_vec(),
                            Some(Ret::Declared(t, _)) if !t.is_error() => {
                                let t = t.clone();
                                self.diags.push(
                                    Diagnostic::error(
                                        codes::MISMATCHED_TYPES,
                                        format!("an async lambda returns a `Promise`, not `{t}`"),
                                    )
                                    .primary(e.span, format!("`{t}` is expected here")),
                                );
                                return Ty::Error;
                            }
                            _ => {
                                self.diags.push(
                                    Diagnostic::error(
                                        codes::MISSING_PARAM_TYPE,
                                        "an async lambda needs its result type here",
                                    )
                                    .primary(e.span, "its `Promise<T>` isn't known")
                                    .help("write `async (…): Promise<T> => …`, or pass it where a function returning a promise is expected"),
                                );
                                return Ty::Error;
                            }
                        }
                    }
                    (true, Some(Ty::Class(s, _, a))) if s == class => a.to_vec(),
                    _ => Vec::new(),
                };
                let generics = def.generics.clone();
                self.types.ctor_calls.insert(e.id, ctor);
                let (_, targs) = self.call_inferring(
                    e,
                    ctor,
                    &args.iter().collect::<Vec<_>>(),
                    &explicit,
                    Ty::type_owner(*class),
                    &generics,
                    None,
                );
                self.types.recv_args.insert(e.id, targs.clone());
                self.program
                    .struct_def(*class)
                    .ty_with(*class, targs.into())
            }
            ExprKind::CtorCall { class, args }
                if !self.program.struct_def(*class).generics.is_empty() =>
            {
                // Inside a generic class: the same type arguments as `this`.
                let def = self.program.struct_def(*class);
                let Some(ctor) = self.pick_ctor(e, *class, args) else {
                    for a in args {
                        self.infer(a);
                    }
                    return Ty::Void;
                };
                // (`super(…)` of a generic base: the arguments this class gives it, #51.)
                let recv = match self.cur_class().filter(|o| o != class) {
                    Some(o) => self.program.base_args_of(o, *class).unwrap_or_default(),
                    None => def.self_ty(*class).type_args().to_vec(),
                };
                self.types.ctor_calls.insert(e.id, ctor);
                let (_, _) = self.call_inferring(
                    e,
                    ctor,
                    &args.iter().collect::<Vec<_>>(),
                    &[],
                    ctor.0,
                    &[],
                    Some((Ty::type_owner(*class), &recv)),
                );
                self.types.recv_args.insert(e.id, recv);
                Ty::Void
            }
            ExprKind::New { class, args, .. } | ExprKind::CtorCall { class, args } => {
                let def = self.program.struct_def(*class);
                let reported = self.diags.len();
                match self.pick_ctor(e, *class, args) {
                    Some(ctor) => {
                        self.types.ctor_calls.insert(e.id, ctor);
                        self.call_fn(e, ctor, args);
                    }
                    // Several fit by count, and overload resolution said why none was chosen.
                    None if self.diags.len() > reported => {
                        for a in args {
                            self.infer(a);
                        }
                    }
                    None => {
                        let mut counts: Vec<usize> =
                            def.ctors.iter().map(|(_, p)| p.len()).collect();
                        counts.sort_unstable();
                        counts.dedup();
                        let arities: Vec<String> = counts.iter().map(|n| n.to_string()).collect();
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                format!(
                                    "`{}` has no constructor taking {} argument{}",
                                    def.name,
                                    args.len(),
                                    if args.len() == 1 { "" } else { "s" }
                                ),
                            )
                            .primary(e.span, "no matching constructor")
                            .note(format!(
                                "its constructors take {} arguments",
                                arities.join(" or ")
                            )),
                        );
                        for a in args {
                            self.infer(a);
                        }
                    }
                }
                match e.kind {
                    ExprKind::New { .. } => self.program.struct_ty(*class),
                    _ => Ty::Void,
                }
            }
            ExprKind::SuperCall { method, args } => {
                // A generic base's method (#51): with the arguments this class gives the base.
                let decl = self.program.func(*method).owner;
                match (decl, self.cur_class()) {
                    (Some(b), Some(o)) if !self.program.struct_def(b).generics.is_empty() => {
                        let recv = self.program.base_args_of(o, b).unwrap_or_default();
                        let (ret, _) = self.call_inferring(
                            e,
                            *method,
                            &args.iter().collect::<Vec<_>>(),
                            &[],
                            method.0,
                            &[],
                            Some((Ty::type_owner(b), &recv)),
                        );
                        self.types.recv_args.insert(e.id, recv);
                        ret
                    }
                    _ => self.call_fn(e, *method, args),
                }
            }
            ExprKind::InstanceOf { expr, class } => {
                let t = self.infer(expr);
                let ok = match &t {
                    Ty::Class(..) | Ty::Error => true,
                    Ty::Nullable(inner) => matches!(**inner, Ty::Class(..)),
                    _ => false,
                };
                if !ok {
                    self.invalid_operand(expr.span, "`instanceof`", &t, "a class instance");
                }
                let t = match t.strip_immutable() {
                    Ty::Nullable(inner) => *inner,
                    t => t,
                };
                self.testable_class(e.span, class, &t);
                Ty::Bool
            }
            ExprKind::Match {
                scrutinee,
                arms,
                switch,
            } => self.match_expr(e, scrutinee, arms, *switch, want),
            ExprKind::Is { expr, pat } => {
                let t = self.infer(expr);
                self.check_pattern(pat, &t);
                Ty::Bool
            }
            ExprKind::NonNull(inner) => match self.infer(inner) {
                Ty::Nullable(t) => *t,
                Ty::Null => {
                    self.diags.push(
                        Diagnostic::error(codes::INVALID_OPERANDS, "`null!` always panics")
                            .primary(e.span, "this value is always null"),
                    );
                    Ty::Error
                }
                t => t,
            },
            ExprKind::OptChain { tmp, base, rest } => {
                let bt = self.infer(base);
                let (inner, nullable) = match bt {
                    Ty::Nullable(t) => (*t, true),
                    t => (t, false),
                };
                self.set_var_ty(Var::Local(*tmp), inner);
                let rt = self.infer(rest);
                match rt {
                    Ty::Void | Ty::Never | Ty::Error => rt,
                    t if nullable => t.nullable(),
                    t => t,
                }
            }
            ExprKind::Error => Ty::Error,
        }
    }

    /// `Shape.Circle(r: 1)`, `Shape.Rect(2, 3)`, `Color.Red`.
    fn variant(
        &mut self,
        e: &Expr,
        eid: EnumId,
        vi: u32,
        args: Option<&[VariantArg]>,
        want: Option<&Expect>,
    ) -> Ty {
        let def = self.program.enum_def(eid);
        let v = &def.variants[vi as usize];
        let mut ty = self.program.enum_ty(eid);
        // A generic enum's type arguments (#51): the expected type's, else inferred from the
        // fields given (`Opt.Some(5)` is an `Opt<int>`).
        let owner = Ty::enum_owner(eid);
        let generic = !def.generics.is_empty();
        let wanted: Option<Vec<Ty>> = match want.map(|w| match &w.ty {
            Ty::Nullable(t) => (**t).clone(),
            t => t.clone(),
        }) {
            Some(Ty::Enum(w, _, a))
                if w == eid && generic && !a.iter().any(|t| t.has_params(owner)) =>
            {
                Some(a.to_vec())
            }
            _ => None,
        };
        if let Some(a) = &wanted {
            ty = Ty::Enum(eid, def.name.as_str().into(), a.clone().into());
        }
        let mut subst: Vec<Option<Ty>> = vec![None; def.generics.len()];
        let mut inferred: Vec<(&Expr, Ty, u32)> = Vec::new();
        let Some(args) = args else {
            if generic && wanted.is_none() {
                self.diags.push(
                    Diagnostic::error(
                        codes::CANT_INFER,
                        format!("can't tell the type arguments of `{}.{}`", def.name, v.name),
                    )
                    .primary(e.span, "nothing here determines them")
                    .help(format!(
                        "give the expected type: `const x: {}<…> = …`",
                        def.name
                    )),
                );
                return Ty::Error;
            }
            if !v.fields.is_empty() || v.has_parens {
                let fields: Vec<String> = v
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name, f.ty))
                    .collect();
                self.diags.push(
                    Diagnostic::error(
                        codes::WRONG_ARG_COUNT,
                        format!("`{}.{}` needs its fields", def.name, v.name),
                    )
                    .primary(e.span, "no arguments given")
                    .secondary(
                        v.span,
                        format!("declared as `{}({})`", v.name, fields.join(", ")),
                    ),
                );
            }
            return ty;
        };
        if !v.has_parens {
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!("`{}.{}` has no fields", def.name, v.name),
                )
                .primary(e.span, "called with parentheses")
                .help(format!("write `{}.{}`", def.name, v.name)),
            );
            for a in args {
                self.infer(&a.value);
            }
            return ty;
        }
        let mut seen: Vec<Option<Span>> = vec![None; v.fields.len()];
        let mut order = Vec::new();
        let mut next_positional = 0;
        let mut named_seen = false;
        for a in args {
            let idx = match &a.name {
                None => {
                    if named_seen {
                        self.diags.push(
                            Diagnostic::error(
                                codes::POSITIONAL_AFTER_NAMED,
                                "positional argument after a named one",
                            )
                            .primary(a.value.span, "move it before the named arguments"),
                        );
                    }
                    let i = next_positional;
                    next_positional += 1;
                    if i >= v.fields.len() {
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                format!(
                                    "`{}.{}` takes {} argument{}",
                                    def.name,
                                    v.name,
                                    v.fields.len(),
                                    if v.fields.len() == 1 { "" } else { "s" }
                                ),
                            )
                            .primary(a.value.span, "extra argument"),
                        );
                        None
                    } else {
                        Some(i)
                    }
                }
                Some((name, span)) => {
                    named_seen = true;
                    match v.field(name) {
                        Some((i, _)) => Some(i),
                        None => {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::UNKNOWN_MEMBER,
                                    format!("`{}.{}` has no field `{name}`", def.name, v.name),
                                )
                                .primary(*span, "unknown field")
                                .secondary(v.span, "variant declared here"),
                            );
                            None
                        }
                    }
                }
            };
            match idx {
                Some(i) => {
                    let span = a.name.as_ref().map_or(a.value.span, |(_, s)| *s);
                    if let Some(prev) = seen[i] {
                        self.diags.push(
                            Diagnostic::error(
                                codes::DUPLICATE_FIELD,
                                format!("field `{}` is given twice", v.fields[i].name),
                            )
                            .primary(span, "given again here")
                            .secondary(prev, "first given here"),
                        );
                    }
                    seen[i] = Some(span);
                    order.push(i as u32);
                    let f = &v.fields[i];
                    if generic {
                        match &wanted {
                            Some(targs) => {
                                let t = f.ty.subst(owner, targs);
                                self.check(&a.value, &Expect::from(t, Some(f.span)));
                            }
                            None => {
                                let at = self.infer(&a.value);
                                self.unify(owner, &f.ty, &at, &mut subst);
                                inferred.push((&a.value, at, i as u32));
                            }
                        }
                    } else {
                        self.check(&a.value, &Expect::from(f.ty.clone(), Some(f.span)));
                    }
                }
                None => {
                    order.push(u32::MAX);
                    self.infer(&a.value);
                }
            }
        }
        let missing: Vec<String> = v
            .fields
            .iter()
            .zip(&seen)
            .filter(|(_, s)| s.is_none())
            .map(|(f, _)| format!("`{}`", f.name))
            .collect();
        if !missing.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    codes::MISSING_FIELDS,
                    format!(
                        "missing field{} {}",
                        if missing.len() == 1 { "" } else { "s" },
                        missing.join(", ")
                    ),
                )
                .primary(
                    e.span,
                    format!("`{}.{}` needs every field", def.name, v.name),
                )
                .secondary(v.span, "variant declared here"),
            );
        }
        self.types.variant_args.insert(e.id, order);
        if generic && wanted.is_none() {
            let Some(targs) = subst.iter().cloned().collect::<Option<Vec<Ty>>>() else {
                self.diags.push(
                    Diagnostic::error(
                        codes::CANT_INFER,
                        format!(
                            "can't infer the type arguments of `{}.{}`",
                            def.name, v.name
                        ),
                    )
                    .primary(e.span, "the fields given don't determine them all")
                    .help(format!(
                        "give the expected type: `const x: {}<…> = …`",
                        def.name
                    )),
                );
                return Ty::Error;
            };
            // Each field's value against its type with the inferred arguments.
            for (value, found, i) in inferred {
                let f = &v.fields[i as usize];
                let want = Expect::from(f.ty.subst(owner, &targs), Some(f.span));
                self.coerce(value, found, &want);
            }
            ty = Ty::Enum(eid, def.name.as_str().into(), targs.into());
        }
        ty
    }

    fn match_expr(
        &mut self,
        e: &Expr,
        scrutinee: &Expr,
        arms: &[Arm],
        switch: Option<bool>,
        want: Option<&Expect>,
    ) -> Ty {
        let st = self.infer(scrutinee);
        let want = want.filter(|w| w.ty != Ty::Void);
        // A switch statement needn't cover every case (and has no value).
        let statement = switch == Some(false) && want.is_none();
        let mut results: Vec<(&Expr, Ty)> = Vec::new();
        for arm in arms {
            self.check_pattern(&arm.pat, &st);
            if let Some(g) = &arm.guard {
                self.check(g, &Expect::new(Ty::Bool));
            }
            let facts = arm
                .guard
                .as_ref()
                .map(|g| self.facts(g).when_true)
                .unwrap_or_default();
            let t = self.with_facts(facts, |c| match want {
                Some(w) => c.check(&arm.body, w),
                None => c.infer(&arm.body),
            });
            results.push((&arm.body, t));
        }
        if !st.is_error() {
            // An arm none of whose alternatives is useful after the earlier unguarded arms can
            // never match (#53).
            let ex = exhaust::Checker {
                program: self.program,
            };
            let col = std::slice::from_ref(&st);
            let mut before: Vec<Vec<Pat>> = Vec::new();
            for arm in arms {
                let alts = self.to_pat(&arm.pat, &st);
                let dead = !before.is_empty()
                    && alts
                        .iter()
                        .all(|q| ex.useful(&before, std::slice::from_ref(q), col).is_none());
                if dead {
                    self.types.unreachable_arms.push(arm.pat.span);
                }
                if arm.guard.is_none() {
                    before.extend(alts.into_iter().map(|q| vec![q]));
                }
            }
        }
        if !st.is_error() && !statement {
            let rows: Vec<Pat> = arms
                .iter()
                .filter(|a| a.guard.is_none())
                .flat_map(|a| self.to_pat(&a.pat, &st))
                .collect();
            let ex = exhaust::Checker {
                program: self.program,
            };
            let missing = ex.missing(&st, &rows, 8);
            if !missing.is_empty() {
                let list: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
                self.diags.push(
                    Diagnostic::error(
                        codes::NON_EXHAUSTIVE,
                        format!("non-exhaustive match: missing {}", list.join(", ")),
                    )
                    .primary(
                        scrutinee.span,
                        format!("`{st}` isn't covered by every case"),
                    )
                    .help("add arms for the missing cases, or a wildcard arm `_ => …`")
                    .note("arms with an `if` guard don't count, since the guard can be false"),
                );
            }
        }
        let _ = e;
        if statement {
            return Ty::Void;
        }
        if let Some(w) = want {
            return w.ty.clone();
        }
        self.unify_exprs(&results, "`match` arms have different types")
    }

    /// Joins the types of several expressions (match arms), recording widenings, and turning
    /// `T` + `null` into `T?`.
    fn unify_exprs(&mut self, items: &[(&Expr, Ty)], msg: &str) -> Ty {
        let live: Vec<&(&Expr, Ty)> = items.iter().filter(|(_, t)| *t != Ty::Never).collect();
        let Some(first) = live.first() else {
            return Ty::Never;
        };
        if live.iter().any(|(_, t)| t.is_error()) {
            return Ty::Error;
        }
        let mut acc = first.1.clone();
        for (_, t) in &live[1..] {
            if t.widens_to(&acc) {
                continue;
            }
            if acc.widens_to(t) {
                acc = t.clone();
                continue;
            }
            if *t == Ty::Null && acc != Ty::Void {
                acc = acc.nullable();
                continue;
            }
            if acc == Ty::Null && *t != Ty::Void {
                acc = t.clone().nullable();
                continue;
            }
            let mut d = Diagnostic::error(codes::MISMATCHED_TYPES, msg.to_string());
            for (x, t) in &live {
                d = d.secondary(x.span, format!("`{t}`"));
            }
            d.labels[0].primary = true;
            self.diags.push(d);
            return Ty::Error;
        }
        for (x, t) in &live {
            if *t != acc {
                self.types.coercions.insert(x.id, acc.clone());
            }
        }
        acc
    }

    fn pattern_mismatch(&mut self, span: Span, ty: &Ty, what: &str) {
        if ty.is_error() {
            return;
        }
        self.diags.push(
            Diagnostic::error(
                codes::PATTERN_MISMATCH,
                format!("this pattern can't match a `{ty}`"),
            )
            .primary(span, format!("{what} pattern"))
            .note(format!("the matched value has type `{ty}`")),
        );
    }

    /// For a pattern on a union: the member it looks at (type tests, literals, variants,
    /// struct and array patterns), or `None` for `_`, bindings and the like.
    fn union_member_for(&mut self, p: &Pattern, ms: &[Ty]) -> Option<Option<usize>> {
        let pick = |pred: &dyn Fn(&Ty) -> bool| ms.iter().position(pred);
        Some(match &p.kind {
            PatKind::Wild | PatKind::Bind(_) | PatKind::Or(_) | PatKind::As(..) => return None,
            PatKind::Type { ty, .. } => pick(&|m| m == ty),
            PatKind::Lit(l) => {
                let lit = match l {
                    LitPat::Str(s) => Some(LitVal::Str(s.as_str().into())),
                    LitPat::Int(v) => Some(LitVal::Int(*v)),
                    LitPat::Bool(b) => Some(LitVal::Bool(*b)),
                    _ => None,
                };
                let in_lits =
                    |m: &Ty| matches!((m, &lit), (Ty::Lits(_, ls), Some(l)) if ls.contains(l));
                pick(&in_lits).or_else(|| {
                    pick(&|m: &Ty| {
                        matches!(
                            (l, m.erase()),
                            (LitPat::Str(_), Ty::Str | Ty::Char)
                                | (LitPat::Int(_), Ty::Int(_) | Ty::Float(_))
                                | (LitPat::Float(_), Ty::Float(_))
                                | (LitPat::Bool(_), Ty::Bool)
                        ) && !matches!(m, Ty::Lits(..))
                    })
                })
            }
            PatKind::Range(..) => pick(&|m| matches!(m, Ty::Int(_) | Ty::Char)),
            PatKind::Variant { enum_, name, .. } => pick(&|m| match m {
                Ty::Enum(e, _, _) => match enum_ {
                    Some(x) => x == e,
                    None => self.program.enum_def(*e).variant(name).is_some(),
                },
                _ => false,
            }),
            PatKind::Struct { sid, .. } => {
                pick(&|m| matches!(m, Ty::Struct(s, _, _) | Ty::Class(s, _, _) if s == sid))
            }
            PatKind::Slice { .. } => {
                pick(&|m| matches!(m, Ty::Array(_) | Ty::Tuple(_) | Ty::Fixed(..)))
            }
        })
    }

    /// Checks a pattern against the type of the value it matches, typing its bindings.
    fn check_pattern(&mut self, p: &Pattern, ty: &Ty) {
        // On `unknown` (#53): a type test (then the pattern on that type) or `null`.
        if *ty == Ty::Unknown {
            match &p.kind {
                PatKind::Type { ty: want, .. } => {
                    self.types.unknown_tests.insert(p.id, want.clone());
                    return self.check_pattern(p, &want.clone());
                }
                PatKind::Lit(LitPat::Null) => {
                    self.types.unknown_tests.insert(p.id, Ty::Null);
                    self.types.exprs[p.id.0 as usize] = Ty::Unknown;
                    return;
                }
                PatKind::Wild | PatKind::Bind(_) | PatKind::Or(_) | PatKind::As(..) => {}
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            codes::PATTERN_MISMATCH,
                            "an `unknown` value is matched by its type first",
                        )
                        .primary(p.span, "this pattern needs a known type")
                        .note("test the type: `n: int => …`, then match on `n`"),
                    );
                    return;
                }
            }
        }
        let union = match ty {
            Ty::Union(_, ms) => Some(ms.clone()),
            // A non-null pattern on `(A | B)?` tests the union inside (#2).
            Ty::Nullable(inner) if p.looks_inside(ty) => match &**inner {
                Ty::Union(_, ms) => Some(ms.clone()),
                _ => None,
            },
            _ => None,
        };
        if let Some(ms) = union
            && let Some(member) = self.union_member_for(p, &ms)
        {
            match member {
                Some(i) => {
                    self.types.union_tests.insert(p.id, i as u32);
                    let m = ms[i].clone();
                    return self.check_pattern(p, &m);
                }
                None => {
                    self.pattern_mismatch(p.span, ty, "this");
                    return;
                }
            }
        }
        self.types.exprs[p.id.0 as usize] = ty.clone();
        let inner = match ty {
            Ty::Nullable(t) if p.looks_inside(ty) => (**t).clone(),
            _ => ty.clone(),
        };
        match &p.kind {
            PatKind::Wild => {}
            PatKind::Bind(l) => self.bind_local(*l, ty, p.span),
            PatKind::Or(alts) => {
                for a in alts {
                    self.check_pattern(a, ty);
                }
            }
            PatKind::As(l, sub) => {
                self.bind_local(*l, &inner, p.span);
                self.check_pattern(sub, ty);
            }
            PatKind::Range(lo, hi) => {
                for l in [lo, hi] {
                    let ok = match (l, &inner) {
                        (LitPat::Int(v), Ty::Int(it)) => {
                            if !it.contains(*v) && *v != it.max() + 1 {
                                self.lit_out_of_range(p.span, *v, *it);
                            }
                            true
                        }
                        (LitPat::Str(s), Ty::Char) => s.chars().count() == 1,
                        (_, Ty::Error) => true,
                        _ => false,
                    };
                    if !ok {
                        self.pattern_mismatch(p.span, ty, "a range");
                        break;
                    }
                }
            }
            PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => self.slice_pattern(p, ty, &inner, prefix, *rest, suffix),
            PatKind::Type {
                ty: want,
                bind,
                fields,
            } => {
                // Until unions (P3.12), a type test holds, checks for null, or (for classes)
                // checks the runtime class.
                let downcast = matches!((want, &inner), (Ty::Class(a, _, _), Ty::Class(b, _, _))
                    if a != b && self.program.is_subclass(*a, *b));
                if downcast {
                    self.types.downcasts.insert(p.id, want.clone());
                }
                if downcast && !self.testable_class(p.span, want, &inner) {
                    if let Some(l) = bind {
                        self.bind_local(*l, &Ty::Error, p.span);
                    }
                    for f in fields.iter().flatten() {
                        self.check_pattern(&f.pat, &Ty::Error);
                    }
                    return;
                }
                let ok = *want == inner || downcast || want.is_error() || inner.is_error();
                if !ok {
                    self.diags.push(
                        Diagnostic::error(
                            codes::PATTERN_MISMATCH,
                            format!("a `{ty}` is never a `{want}`"),
                        )
                        .primary(p.span, "this type test can't succeed"),
                    );
                }
                let bt = if ok { want.clone() } else { Ty::Error };
                if let Some(l) = bind {
                    self.bind_local(*l, &bt, p.span);
                }
                if let Some(fps) = fields {
                    match &bt {
                        Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => {
                            let def = self.program.struct_def(*sid);
                            let field_tys: Vec<(String, Ty)> = def
                                .fields
                                .iter()
                                .map(|f| (f.name.clone(), f.ty.clone()))
                                .collect();
                            let what = format!("`{}`", def.name);
                            self.field_patterns(p, fps, &field_tys, &what);
                        }
                        _ => {
                            for f in fps {
                                self.check_pattern(&f.pat, &Ty::Error);
                            }
                            if !bt.is_error() {
                                self.pattern_mismatch(p.span, ty, "a field");
                            }
                        }
                    }
                }
            }
            PatKind::Lit(l) => {
                if let Ty::Lits(_, ls) = &inner {
                    let lit = match l {
                        LitPat::Str(s) => Some(LitVal::Str(s.as_str().into())),
                        LitPat::Int(v) => Some(LitVal::Int(*v)),
                        LitPat::Bool(b) => Some(LitVal::Bool(*b)),
                        _ => None,
                    };
                    if !lit.is_some_and(|x| ls.contains(&x)) {
                        self.pattern_mismatch(p.span, ty, "a literal");
                    }
                    return;
                }
                let ok = match (l, &inner) {
                    (LitPat::Int(v), Ty::Int(it)) => {
                        if !it.contains(*v) {
                            self.lit_out_of_range(p.span, *v, *it);
                        }
                        true
                    }
                    (LitPat::Int(_) | LitPat::Float(_), Ty::Float(_)) => true,
                    (LitPat::Str(_), Ty::Str) => true,
                    (LitPat::Str(s), Ty::Char) => s.chars().count() == 1,
                    (LitPat::Bool(_), Ty::Bool) => true,
                    (LitPat::Null, Ty::Nullable(_)) => true,
                    (_, Ty::Error) => true,
                    _ => false,
                };
                if !ok {
                    self.pattern_mismatch(p.span, ty, "a literal");
                }
            }
            PatKind::Variant {
                enum_,
                name,
                name_span,
                args,
            } => {
                let eid = match &inner {
                    Ty::Enum(id, _, _) => *id,
                    Ty::Error => return self.wild_subpatterns(args),
                    _ => {
                        self.pattern_mismatch(p.span, ty, "a variant");
                        return self.wild_subpatterns(args);
                    }
                };
                if let Some(named) = enum_
                    && *named != eid
                {
                    self.pattern_mismatch(
                        p.span,
                        ty,
                        &format!("a `{}`", self.program.enum_def(*named).name),
                    );
                    return self.wild_subpatterns(args);
                }
                let def = self.program.enum_def(eid);
                let Some((vi, v)) = def.variant(name) else {
                    let names: Vec<&str> = def.variants.iter().map(|v| v.name.as_str()).collect();
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("enum `{}` has no variant `{name}`", def.name),
                        )
                        .primary(*name_span, "unknown variant")
                        .note(format!("its variants are: {}", names.join(", "))),
                    );
                    return self.wild_subpatterns(args);
                };
                self.types.variants.insert(p.id, (eid, vi));
                // (A generic enum's fields with the scrutinee's type arguments, #51.)
                let field_tys: Vec<(String, Ty)> = v
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            f.ty.subst(Ty::enum_owner(eid), inner.type_args()),
                        )
                    })
                    .collect();
                match args {
                    VariantPatArgs::None => {}
                    VariantPatArgs::Positional(ps) => {
                        if ps.len() != field_tys.len() {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_LENGTH,
                                    format!(
                                        "`{name}` has {} field{}, but the pattern has {}",
                                        field_tys.len(),
                                        if field_tys.len() == 1 { "" } else { "s" },
                                        ps.len()
                                    ),
                                )
                                .primary(p.span, "wrong number of fields")
                                .help("use `_` for fields you don't need"),
                            );
                        }
                        for (i, sub) in ps.iter().enumerate() {
                            match field_tys.get(i) {
                                Some((_, t)) => self.check_pattern(sub, t),
                                None => self.check_pattern(sub, &Ty::Error),
                            }
                        }
                    }
                    VariantPatArgs::Named(fps) => {
                        let what = format!("`{name}`");
                        self.field_patterns(p, fps, &field_tys, &what);
                    }
                }
            }
            PatKind::Struct { sid, fields } => {
                let mut st = self.program.struct_ty(*sid);
                if let (Ty::Class(a, name, _), Ty::Class(b, _, args)) = (&st, &inner)
                    && a != b
                    && self.program.is_subclass(*a, *b)
                {
                    // (Its type arguments are those that make its base the value's type.)
                    let def = self.program.struct_def(*a);
                    let mut given = vec![None; def.generics.len()];
                    let base = self.program.base_args_of(*a, *b).unwrap_or_default();
                    for (p, t) in base.iter().zip(args.iter()) {
                        self.unify(Ty::type_owner(*a), p, t, &mut given);
                    }
                    let given: Vec<Ty> = given
                        .into_iter()
                        .enumerate()
                        .map(|(i, t)| {
                            let name = def.generics[i].name.as_str().into();
                            t.unwrap_or(Ty::Param(Ty::type_owner(*a), i as u32, name))
                        })
                        .collect();
                    st = Ty::Class(*a, name.clone(), given.into());
                    if !self.testable_class(p.span, &st, &inner) {
                        for f in fields {
                            self.check_pattern(&f.pat, &Ty::Error);
                        }
                        return;
                    }
                    self.types.downcasts.insert(p.id, st.clone());
                } else if matches!((&st, &inner), (Ty::Class(a, ..), Ty::Class(b, ..)) if a == b) {
                    st = inner.clone();
                } else if inner != st && !inner.is_error() {
                    self.pattern_mismatch(p.span, ty, &format!("a `{st}`"));
                    for f in fields {
                        self.check_pattern(&f.pat, &Ty::Error);
                    }
                    return;
                }
                let def = self.program.struct_def(*sid);
                let field_tys: Vec<(String, Ty)> = def
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            f.ty.subst(Ty::type_owner(*sid), st.type_args()),
                        )
                    })
                    .collect();
                let what = format!("`{}`", def.name);
                self.field_patterns(p, fields, &field_tys, &what);
            }
        }
    }

    /// Whether looking at the class of a `from` object says if it's a `want`: an object doesn't
    /// know its type arguments, so they have to follow from `from`'s.
    fn testable_class(&mut self, span: Span, want: &Ty, from: &Ty) -> bool {
        let (Ty::Class(a, _, args), Ty::Class(b, _, known)) = (want, from) else {
            return true;
        };
        let never = if self.program.is_subclass(*b, *a) {
            self.program.owner_args(from, *a) != args.to_vec()
        } else if self.program.is_subclass(*a, *b) {
            let owner = Ty::type_owner(*a);
            let base = self.program.base_args_of(*a, *b).unwrap_or_default();
            let generics = &self.program.struct_def(*a).generics;
            if let Some(g) = generics.iter().enumerate().find_map(|(i, g)| {
                let p = Ty::Param(owner, i as u32, g.name.as_str().into());
                (!base.iter().any(|t| t.mentions(&p))).then_some(&g.name)
            }) {
                let name = &self.program.struct_def(*a).name;
                self.diags.push(
                    Diagnostic::error(
                        codes::PATTERN_MISMATCH,
                        format!("can't tell which `{name}<…>` a `{from}` is"),
                    )
                    .primary(span, format!("nothing says what its `{g}` is"))
                    .note("objects don't keep their type arguments at run time")
                    .help(format!(
                        "test for a class that isn't generic, or give `{from}` a method for it"
                    )),
                );
                return false;
            }
            base.iter()
                .map(|t| t.subst(owner, args))
                .ne(known.iter().cloned())
        } else {
            false
        };
        if never {
            self.diags.push(
                Diagnostic::error(
                    codes::PATTERN_MISMATCH,
                    format!("a `{from}` is never a `{want}`"),
                )
                .primary(span, "this type test can't succeed"),
            );
        }
        !never
    }

    /// `[a, b]`, `[first, ...rest]` on a tuple, fixed array or growable array.
    fn slice_pattern(
        &mut self,
        p: &Pattern,
        ty: &Ty,
        inner: &Ty,
        prefix: &[Pattern],
        rest: Option<Option<LocalId>>,
        suffix: &[Pattern],
    ) {
        let n = prefix.len() + suffix.len();
        let subs: Vec<&Pattern> = prefix.iter().chain(suffix).collect();
        let fail = |c: &mut Self| {
            for sub in &subs {
                c.check_pattern(sub, &Ty::Error);
            }
            if let Some(Some(l)) = rest {
                c.bind_local(l, &Ty::Error, p.span);
            }
        };
        match inner {
            Ty::Array(t) => {
                for sub in &subs {
                    self.check_pattern(sub, t);
                }
                if let Some(Some(l)) = rest {
                    self.bind_local(l, inner, p.span);
                }
            }
            Ty::Tuple(ts) if rest.is_none() && ts.len() == n => {
                for (sub, t) in subs.iter().zip(ts) {
                    self.check_pattern(sub, t);
                }
            }
            Ty::Fixed(t, len) if rest.is_none() && *len as usize == n => {
                for sub in &subs {
                    self.check_pattern(sub, t);
                }
            }
            Ty::Tuple(_) | Ty::Fixed(..) => {
                let len = match inner {
                    Ty::Tuple(ts) => ts.len(),
                    Ty::Fixed(_, n) => *n as usize,
                    _ => unreachable!(),
                };
                let msg = if rest.is_some() {
                    format!("`...rest` only works on growable arrays, not `{inner}`")
                } else {
                    format!("`{inner}` has {len} elements, but the pattern has {n}")
                };
                self.diags.push(
                    Diagnostic::error(codes::WRONG_LENGTH, msg)
                        .primary(p.span, "wrong number of elements"),
                );
                fail(self);
            }
            other => {
                if !other.is_error() {
                    self.pattern_mismatch(p.span, ty, "an array");
                }
                fail(self);
            }
        }
    }

    /// Types a pattern binding. In an or-pattern every alternative binds the same local, so
    /// they must agree.
    fn bind_local(&mut self, l: LocalId, t: &Ty, span: Span) {
        let f = self.stack.last().unwrap().id;
        let cur = &self.types.locals[f.0 as usize][l.0 as usize];
        if !cur.is_error() && cur != t && !t.is_error() {
            let prev = cur.clone();
            self.diags.push(
                Diagnostic::error(
                    codes::MISMATCHED_TYPES,
                    "a binding has different types in different alternatives",
                )
                .primary(
                    span,
                    format!("`{t}` here, `{prev}` in an earlier alternative"),
                ),
            );
            return;
        }
        self.set_var_ty(Var::Local(l), t.clone());
    }

    fn field_patterns(
        &mut self,
        p: &Pattern,
        fps: &[FieldPat],
        fields: &[(String, Ty)],
        what: &str,
    ) {
        let mut idx = Vec::new();
        for fp in fps {
            match fields.iter().position(|(n, _)| *n == fp.name) {
                Some(i) => {
                    idx.push(i as u32);
                    self.check_pattern(&fp.pat, &fields[i].1);
                }
                None => {
                    idx.push(u32::MAX);
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("{what} has no field `{}`", fp.name),
                        )
                        .primary(fp.name_span, "unknown field"),
                    );
                    self.check_pattern(&fp.pat, &Ty::Error);
                }
            }
        }
        self.types.pat_fields.insert(p.id, idx);
    }

    /// Types the bindings of sub-patterns of a pattern that failed to check.
    fn wild_subpatterns(&mut self, args: &VariantPatArgs) {
        match args {
            VariantPatArgs::None => {}
            VariantPatArgs::Positional(ps) => {
                for sub in ps {
                    self.check_pattern(sub, &Ty::Error);
                }
            }
            VariantPatArgs::Named(fps) => {
                for f in fps {
                    self.check_pattern(&f.pat, &Ty::Error);
                }
            }
        }
    }

    /// A checked pattern, reduced for the exhaustiveness checker: one entry per alternative
    /// of an or-pattern (expanded through nested patterns, capped).
    fn to_pat(&self, p: &Pattern, ty: &Ty) -> Vec<Pat> {
        const CAP: usize = 256;
        // A type test on `unknown` never covers it (there are infinitely many types, #53).
        if let (Some(want), Ty::Unknown) = (self.types.unknown_tests.get(&p.id), ty) {
            let c = if *want == Ty::Null {
                Ctor::Null
            } else {
                Ctor::Str(format!("{want}"))
            };
            return vec![Pat::Ctor(c, Vec::new())];
        }
        if let (Some(_), Ty::Nullable(inner)) = (self.types.union_tests.get(&p.id), ty)
            && matches!(**inner, Ty::Union(..))
        {
            return self
                .to_pat(p, inner)
                .into_iter()
                .map(|x| Pat::Ctor(Ctor::NonNull, vec![x]))
                .collect();
        }
        if let (Some(i), Ty::Union(_, ms)) = (self.types.union_tests.get(&p.id), ty) {
            let m = &ms[*i as usize];
            return self
                .to_pat(p, m)
                .into_iter()
                .map(|x| Pat::Ctor(Ctor::Variant(*i), vec![x]))
                .collect();
        }
        let inner = match ty {
            Ty::Nullable(t) if p.looks_inside(ty) => (**t).clone(),
            _ => ty.clone(),
        };
        let leaf = |c: Ctor| vec![Pat::Ctor(c, Vec::new())];
        // All combinations of the sub-patterns' alternatives.
        let product = |cols: Vec<Vec<Pat>>, c: Ctor| -> Vec<Pat> {
            let mut acc: Vec<Vec<Pat>> = vec![Vec::new()];
            for col in cols {
                let mut next = Vec::new();
                for prefix in &acc {
                    for alt in &col {
                        if next.len() >= CAP {
                            break;
                        }
                        let mut v = prefix.clone();
                        v.push(alt.clone());
                        next.push(v);
                    }
                }
                acc = next;
            }
            acc.into_iter()
                .map(|args| Pat::Ctor(c.clone(), args))
                .collect()
        };
        let struct_fields = |sid: StructId| -> Vec<Ty> {
            self.program
                .struct_def(sid)
                .fields
                .iter()
                .map(|f| f.ty.subst(Ty::type_owner(sid), inner.type_args()))
                .collect()
        };
        let pats = match &p.kind {
            // A runtime class check never covers the base type on its own.
            _ if self.types.downcasts.contains_key(&p.id) => {
                leaf(Ctor::Range(format!("downcast#{}", p.id.0)))
            }
            PatKind::Wild | PatKind::Bind(_) => return vec![Pat::Wild],
            PatKind::Or(alts) => {
                return alts
                    .iter()
                    .flat_map(|a| self.to_pat(a, ty))
                    .take(CAP)
                    .collect();
            }
            PatKind::As(_, sub) => return self.to_pat(sub, ty),
            PatKind::Lit(l) => match l {
                LitPat::Null => leaf(Ctor::Null),
                LitPat::Bool(b) => leaf(Ctor::Bool(*b)),
                LitPat::Int(v) if inner.is_int() => leaf(Ctor::Int(*v)),
                LitPat::Int(v) => leaf(Ctor::Float((*v as f64).to_bits())),
                LitPat::Float(f) => leaf(Ctor::Float(f.to_bits())),
                LitPat::Str(s) => leaf(Ctor::Str(s.clone())),
            },
            PatKind::Range(lo, hi) => leaf(Ctor::Range(format!("{lo:?}..{hi:?}"))),
            PatKind::Variant { args, .. } => {
                let Some(&(eid, vi)) = self.types.variants.get(&p.id) else {
                    return vec![Pat::Wild];
                };
                let tys: Vec<Ty> = self.program.enum_def(eid).variants[vi as usize]
                    .fields
                    .iter()
                    .map(|f| f.ty.subst(Ty::enum_owner(eid), inner.type_args()))
                    .collect();
                let mut cols: Vec<Vec<Pat>> = vec![vec![Pat::Wild]; tys.len()];
                match args {
                    VariantPatArgs::None => {}
                    VariantPatArgs::Positional(ps) => {
                        for (i, (sub, t)) in ps.iter().zip(&tys).enumerate() {
                            cols[i] = self.to_pat(sub, t);
                        }
                    }
                    VariantPatArgs::Named(fps) => self.named_subpats(p, fps, &tys, &mut cols),
                }
                product(cols, Ctor::Variant(vi))
            }
            PatKind::Struct { sid, fields: fps } => {
                let tys = struct_fields(*sid);
                let mut cols = vec![vec![Pat::Wild]; tys.len()];
                self.named_subpats(p, fps, &tys, &mut cols);
                product(cols, Ctor::Single)
            }
            PatKind::Type {
                ty: Ty::Struct(sid, _, _) | Ty::Class(sid, _, _),
                fields: Some(fps),
                ..
            } => {
                let tys = struct_fields(*sid);
                let mut cols = vec![vec![Pat::Wild]; tys.len()];
                self.named_subpats(p, fps, &tys, &mut cols);
                product(cols, Ctor::Single)
            }
            // (A downcast covers only the subclass's objects: never the whole type.)
            PatKind::Type { ty, .. } if self.types.downcasts.contains_key(&p.id) => {
                leaf(Ctor::Str(format!("{ty}")))
            }
            PatKind::Type { .. } => vec![Pat::Wild],
            PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let n = prefix.len() + suffix.len();
                let elem_tys: Vec<Ty> = match &inner {
                    Ty::Tuple(ts) if ts.len() == n && rest.is_none() => ts.clone(),
                    Ty::Fixed(t, len) if *len as usize == n && rest.is_none() => {
                        vec![(**t).clone(); n]
                    }
                    Ty::Array(t) => vec![(**t).clone(); prefix.len() + suffix.len()],
                    _ => return vec![Pat::Wild],
                };
                let cols: Vec<Vec<Pat>> = prefix
                    .iter()
                    .chain(suffix)
                    .zip(&elem_tys)
                    .map(|(sub, t)| self.to_pat(sub, t))
                    .collect();
                let c = match &inner {
                    Ty::Array(_) => Ctor::Slice {
                        prefix: prefix.len(),
                        suffix: suffix.len(),
                        rest: rest.is_some(),
                    },
                    _ => Ctor::Single,
                };
                product(cols, c)
            }
        };
        if p.looks_inside(ty) {
            pats.into_iter()
                .map(|x| Pat::Ctor(Ctor::NonNull, vec![x]))
                .collect()
        } else {
            pats
        }
    }

    fn named_subpats(&self, p: &Pattern, fps: &[FieldPat], tys: &[Ty], cols: &mut [Vec<Pat>]) {
        let Some(idx) = self.types.pat_fields.get(&p.id) else {
            return;
        };
        for (fp, i) in fps.iter().zip(idx) {
            if let Some(t) = tys.get(*i as usize) {
                cols[*i as usize] = self.to_pat(&fp.pat, t);
            }
        }
    }

    /// A closure: its captures take the enclosing function's types, untyped parameters the
    /// expected function type's, then the body is checked.
    fn closure(&mut self, e: &Expr, id: FnId, want: Option<&Expect>) -> Ty {
        let f = self.program.func(id);
        let info = f.closure.as_ref().expect("a closure");
        let outer = self.stack.last().expect("inside a function").id;
        for c in &info.captures {
            let t = self.types.locals[outer.0 as usize][c.outer.0 as usize].clone();
            self.types.locals[id.0 as usize][c.inner.0 as usize] = t;
        }
        // (Also where a nullable function is expected: `w.onmessage = (m) => …`.)
        let expected = match want.map(|w| match &w.ty {
            Ty::Nullable(t) => &**t,
            t => t,
        }) {
            Some(Ty::Fn(ps, r, ts)) if ps.len() == f.params.len() => {
                Some((ps.clone(), r.clone(), ts.clone()))
            }
            // Fewer parameters than expected, as in TypeScript (`delay(1).then(() => …)`, #88;
            // `xs.map((x) => …)` for an `(x, i, xs)` callback, #361): the closure takes the
            // rest and ignores them.
            Some(Ty::Fn(ps, r, ts)) if ps.len() > f.params.len() => {
                // (Checked again, e.g. once per overload tried: the ones added before go.)
                let sig = &mut self.types.sigs[id.0 as usize].params;
                sig.truncate(f.params.len());
                sig.extend(ps[f.params.len()..].iter().cloned());
                Some((ps.clone(), r.clone(), ts.clone()))
            }
            // A union with one function member of this arity (`string | (m: M) => string`).
            Some(Ty::Union(_, ms)) => {
                let fns: Vec<&Ty> = ms
                    .iter()
                    .filter(|m| matches!(m, Ty::Fn(ps, ..) if ps.len() == f.params.len()))
                    .collect();
                match fns.as_slice() {
                    [Ty::Fn(ps, r, ts)] => Some((ps.clone(), r.clone(), ts.clone())),
                    _ => None,
                }
            }
            _ => None,
        };
        for (i, p) in f.params.iter().enumerate() {
            if f.local(*p).ty.is_some() {
                continue;
            }
            let t = match &expected {
                Some((ps, _, _)) => ps[i].clone(),
                None => {
                    let b = f.local(*p);
                    self.diags.push(
                        Diagnostic::error(
                            codes::MISSING_PARAM_TYPE,
                            format!("parameter `{}` needs a type", b.name),
                        )
                        .primary(b.span, "add a type annotation, e.g. `: i32`")
                        .note("an arrow's parameter types can come from where it's passed, but nothing says here"),
                    );
                    Ty::Error
                }
            };
            self.types.locals[id.0 as usize][p.0 as usize] = t.clone();
            self.types.sigs[id.0 as usize].params[i] = t;
        }
        if f.generator {
            // `T?`: what each step yields, `null` at the end.
            self.types.sigs[id.0 as usize].ret = match &expected {
                Some((_, r, _)) => (**r).clone(),
                // An async function's step whose promise already failed to type (#52).
                None if f.name.starts_with("<async") => Ty::Error,
                None => {
                    self.diags.push(
                        Diagnostic::error(
                            codes::MISMATCHED_TYPES,
                            "a generator needs its `Iterator<T>` return type",
                        )
                        .primary(e.span, "declare `: Iterator<T>`"),
                    );
                    Ty::Error
                }
            };
        }
        // An untyped lambda's result type comes from the expected one, when that's known
        // (`void`: its value is discarded, as in TS).
        if f.ret.is_none()
            && !f.generator
            && let Some((_, r, _)) = &expected
            && !r.to_string().contains("{error}")
        {
            self.ret_hints.insert(id, (**r).clone());
            self.types.sigs[id.0 as usize].ret = (**r).clone();
        }
        // Checked right here. It keeps the narrowings of what can't change after the check
        // (#206): `const` globals, and the copies of captured `const`s (`let`s are shared
        // and may be assigned before the closure runs).
        let mut kept: HashMap<Var, Ty> = HashMap::new();
        for scope in &self.narrow {
            for (v, t) in scope {
                if let Var::Global(g) = v
                    && !self.program.global(*g).mutable
                {
                    kept.insert(*v, t.clone());
                }
            }
        }
        if let Some(c) = &self.program.func(id).closure {
            for cap in &c.captures {
                if !cap.by_ref
                    && let Some(t) = self.narrowed(Var::Local(cap.outer))
                {
                    kept.insert(Var::Local(cap.inner), t.clone());
                }
            }
        }
        let saved = std::mem::replace(&mut self.narrow, vec![kept]);
        self.inherit_unsafe = true;
        self.check_fn(id);
        self.narrow = saved;
        let sig = self.types.sigs[id.0 as usize].clone();
        let inferred = self.types.fn_throws[id.0 as usize].clone();
        let throws: std::sync::Arc<[Ty]> = match &expected {
            // Generic over what it throws (or not known yet): what it throws decides.
            Some((_, _, et)) if et.iter().any(|t| matches!(t, Ty::Param(..) | Ty::Error)) => {
                inferred.into()
            }
            Some((_, _, et)) => {
                for t in &inferred {
                    let ok = et.iter().any(|d| match (d, t) {
                        (Ty::Class(d, ..), Ty::Class(c, ..)) => self.program.is_subclass(*c, *d),
                        // A type parameter bounded by `Error` is some `Error` (#63).
                        (Ty::Class(d, ..), Ty::Param(..)) => {
                            Some(*d) == self.program.error_class
                                && self.program.param_bounds(t).contains(&Bound::Error)
                        }
                        (d, t) => d == t,
                    });
                    let name = &self.program.func(id).name;
                    if !ok
                        && let Some(f) = name
                            .strip_prefix("<async ")
                            .or_else(|| name.strip_prefix("<async* "))
                            .and_then(|n| n.strip_suffix('>'))
                    {
                        // An async function's body (spec §7.4): what it throws travels with
                        // its promise, so it must be declared.
                        self.diags.push(
                            Diagnostic::error(
                                codes::UNHANDLED_ERROR,
                                format!("unhandled error `{t}`"),
                            )
                            .primary(self.program.func(id).name_span, format!("`{f}` can throw `{t}`"))
                            .help(format!("catch it, or add `throws {t}` to `{f}` (its promise rejects with it)")),
                        );
                    } else if !ok && self.program.func(id).generator {
                        // A generator's body (#427): its `Iterator<T>` can't carry the error.
                        self.diags.push(
                            Diagnostic::error(
                                codes::UNHANDLED_ERROR,
                                format!("unhandled error `{t}`"),
                            )
                            .primary(e.span, format!("this generator can throw `{t}`"))
                            .note("a generator's `Iterator<T>` has no error type for `next()` to carry")
                            .help("catch the error inside the generator, or make it `async function*` (its `AsyncIterator<T, E>` carries it)"),
                        );
                    } else if !ok {
                        let want = want.map(|w| w.ty.to_string()).unwrap_or_default();
                        self.diags.push(
                            Diagnostic::error(
                                codes::UNHANDLED_ERROR,
                                format!("unhandled error `{t}`"),
                            )
                            .primary(e.span, format!("this lambda can throw `{t}`"))
                            .note(format!("it's used as `{want}`, which doesn't throw `{t}`"))
                            .help("catch the error inside the lambda"),
                        );
                    }
                }
                et.clone()
            }
            None => inferred.into(),
        };
        Ty::Fn(sig.params.into(), Box::new(sig.ret), throws)
    }

    /// `tailcall f(args)`: only as the result of the function, calling a function with the
    /// same parameter and return types (so the call can reuse the frame).
    fn tailcall(&mut self, e: &Expr, inner: &Expr, want: Option<&Expect>) -> Ty {
        let in_tail = std::mem::take(&mut self.tail_position);
        let t = self.infer_with(inner, want);
        let target = match &inner.kind {
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Fn(id) => Some(*id),
                ExprKind::Overloaded(_) => self.types.overloads.get(&inner.id).copied(),
                _ => None,
            },
            _ => None,
        };
        let me = self.stack.last().expect("inside a function").id;
        let problem = match target {
            _ if !in_tail => Some(
                "`tailcall` must be the function's result (`return tailcall f(…)`)".to_string(),
            ),
            None => Some("`tailcall` needs a direct call of a named function".to_string()),
            Some(id) if self.program.func(id).c_variadic => Some(format!(
                "`{}` is a C variadic function: call it without `tailcall`",
                self.program.func(id).name
            )),
            Some(id) => {
                let (a, b) = (
                    &self.types.sigs[id.0 as usize],
                    &self.types.sigs[me.0 as usize],
                );
                let f = self.program.func(id);
                let g = self.program.func(me);
                if a.params != b.params || a.ret != b.ret {
                    Some(format!(
                        "`{}` must take and return the same types as this function",
                        f.name
                    ))
                } else if !f.generics.is_empty()
                    || f.rest
                    || f.defaults.iter().any(Option::is_some)
                    || g.rest
                    || g.defaults.iter().any(Option::is_some)
                    || f.this.is_some()
                    || g.this.is_some()
                    || f.closure.is_some()
                    || g.closure.is_some()
                {
                    Some("`tailcall` works between plain functions without defaults or rest parameters".to_string())
                } else {
                    None
                }
            }
        };
        if let Some(msg) = problem {
            self.diags.push(
                Diagnostic::error(codes::BAD_TAILCALL, msg)
                    .primary(e.span, "can't be a guaranteed tail call"),
            );
        }
        t
    }

    /// `a ?? b`: `b` is used when `a` is null.
    fn nullish(&mut self, l: &Expr, r: &Expr, want: Option<&Expect>) -> Ty {
        let lt = match want {
            Some(w) if !matches!(w.ty, Ty::Void | Ty::Nullable(_)) => {
                self.infer_with(l, Some(&Expect::new(w.ty.clone().nullable())))
            }
            _ => self.infer(l),
        };
        match lt {
            Ty::Nullable(inner) => {
                // A literal outside `a`'s literal type: the base type (`mode ?? "none"` is a
                // `string`, as in TypeScript).
                if let Ty::Lits(base, _) = &*inner
                    && let Some(c) = const_of(r)
                    && !c.widens_to(&inner)
                    && c.widens_to(base)
                {
                    let base = (**base).clone();
                    self.infer_with(r, Some(&Expect::new(base.clone())));
                    return base;
                }
                // `a ?? b` with a nullable `b` stays nullable.
                let rt = self.infer_with(r, Some(&Expect::new((*inner).clone())));
                if rt == *inner || rt == Ty::Never || rt.is_error() {
                    return *inner;
                }
                if rt.widens_to(&inner) {
                    self.types.coercions.insert(r.id, (*inner).clone());
                    return *inner;
                }
                let n = Ty::Nullable(inner);
                if rt.widens_to(&n) {
                    if rt != n {
                        self.types.coercions.insert(r.id, n.clone());
                    }
                    return n;
                }
                let want = match &n {
                    Ty::Nullable(t) => (**t).clone(),
                    t => t.clone(),
                };
                self.mismatch(r.span, &Expect::new(want), &rt);
                Ty::Error
            }
            Ty::Error => {
                self.infer(r);
                Ty::Error
            }
            Ty::Null => self.infer(r),
            t => {
                // Not nullable: `b` is never used, but it still has to fit.
                self.check(r, &Expect::new(t.clone()));
                t
            }
        }
    }

    /// `t[i]` on a tuple: `i` must be an integer literal below the tuple's length.
    fn tuple_index(&mut self, ts: &[Ty], index: &Expr) -> Ty {
        match index.kind {
            ExprKind::Int(v, _) if (v as usize) < ts.len() => {
                self.set(index, Ty::INT);
                ts[v as usize].clone()
            }
            ExprKind::Int(v, _) => {
                self.set(index, Ty::INT);
                self.diags.push(
                    Diagnostic::error(
                        codes::TUPLE_INDEX,
                        format!("tuple index {v} is out of range"),
                    )
                    .primary(
                        index.span,
                        format!(
                            "the tuple has {} element{}",
                            ts.len(),
                            if ts.len() == 1 { "" } else { "s" }
                        ),
                    ),
                );
                Ty::Error
            }
            _ => {
                self.infer(index);
                self.diags.push(
                    Diagnostic::error(codes::TUPLE_INDEX, "tuple index must be a constant")
                        .primary(index.span, "not an integer literal")
                        .note("each tuple element has its own type, so the index must be known")
                        .help("use an integer literal, `t[0]`, or destructure: `const [a, b] = t`"),
                );
                Ty::Error
            }
        }
    }

    fn wrong_length(&mut self, e: &Expr, want: &Expect, expected: usize, found: usize) {
        let mut d = Diagnostic::error(
            codes::WRONG_LENGTH,
            format!(
                "expected {expected} element{}, found {found}",
                if expected == 1 { "" } else { "s" }
            ),
        )
        .primary(e.span, format!("this literal has {found}"));
        if let Some(o) = want.origin {
            d = d.secondary(o, format!("`{}` expected because of this", want.ty));
        }
        self.diags.push(d);
    }

    /// `[a, b, c]`: a tuple, fixed array or growable array as the expected type says;
    /// without one, a growable array whose element type comes from the elements.
    /// For an array literal of equal-length array literals `a` where parameter `p` takes tuples
    /// of that length (`[K, V][]`, `Iterable<[K, V]>`): the array of tuples whose element types
    /// are the columns' (each the first typed element's, as `[1, x]` takes `x`'s; #377).
    fn rows_as_tuples(&mut self, a: &Expr, p: &Ty) -> Option<Ty> {
        let ExprKind::Array(rows) = &a.kind else {
            return None;
        };
        let elem = match p {
            Ty::Array(t) => (**t).clone(),
            Ty::Iface(i, _, args) if Some(*i) == self.program.iterable_iface && args.len() == 1 => {
                args[0].clone()
            }
            _ => return None,
        };
        let Ty::Tuple(ts) = elem else {
            return None;
        };
        let n = ts.len();
        let cells: Vec<&[Expr]> = rows
            .iter()
            .map(|r| match &r.kind {
                ExprKind::Array(xs) if xs.len() == n => Some(xs.as_slice()),
                _ => None,
            })
            .collect::<Option<_>>()?;
        if cells.is_empty() {
            return None;
        }
        let mut cols = Vec::with_capacity(n);
        for j in 0..n {
            let col: Vec<&Expr> = cells.iter().map(|r| &r[j]).collect();
            let t = match col.iter().find(|x| !untyped_lit(x)) {
                Some(x) => self.infer(x),
                None if col.iter().any(|x| is_float_lit(x)) => Ty::NUMBER,
                None if col.iter().all(|x| matches!(x.kind, ExprKind::Null)) => return None,
                None => Ty::INT,
            };
            if t.is_error() {
                return None;
            }
            cols.push(t);
        }
        Some(Ty::Array(Box::new(Ty::Tuple(cols))))
    }

    fn array_lit(&mut self, e: &Expr, elems: &[Expr], want: Option<&Expect>) -> Ty {
        let want = want.map(|w| match &w.ty {
            Ty::Nullable(inner) => Expect::from((**inner).clone(), w.origin),
            _ => w.clone(),
        });
        // A union with one array-like member (`string | [string, string][]`): the literal
        // is that member.
        let want = want.map(|w| match &w.ty {
            Ty::Union(_, ms) => {
                let arrays: Vec<&Ty> = ms
                    .iter()
                    .filter(|m| matches!(m, Ty::Array(_) | Ty::Tuple(_) | Ty::Fixed(..)))
                    .collect();
                match arrays.as_slice() {
                    [one] => Expect::from((*one).clone(), w.origin),
                    _ => w,
                }
            }
            _ => w,
        });
        // An `Iterable<T>` (`new Set([1, 2])`, `new Map([["a", 1]])`: #377): an array of `T`.
        let want = want.map(|w| match &w.ty {
            Ty::Iface(i, _, args) if Some(*i) == self.program.iterable_iface && args.len() == 1 => {
                Expect::from(Ty::Array(Box::new(args[0].clone())), w.origin)
            }
            _ => w,
        });
        match want.as_ref().map(|w| (&w.ty, w)) {
            Some((Ty::Tuple(ts), w)) => {
                if ts.len() != elems.len() {
                    self.wrong_length(e, w, ts.len(), elems.len());
                    for x in elems {
                        self.infer(x);
                    }
                    return Ty::Error;
                }
                for (x, t) in elems.iter().zip(ts) {
                    self.check(x, &Expect::new(t.clone()));
                }
                w.ty.clone()
            }
            Some((Ty::Fixed(t, n), w)) => {
                if *n as usize != elems.len() {
                    self.wrong_length(e, w, *n as usize, elems.len());
                }
                for x in elems {
                    self.check(x, &Expect::new((**t).clone()));
                }
                w.ty.clone()
            }
            Some((Ty::Array(t), w)) => {
                for x in elems {
                    self.check(x, &Expect::new((**t).clone()));
                }
                w.ty.clone()
            }
            _ => {
                if elems.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_ELEMENT_TYPE,
                            "can't infer the element type of an empty array",
                        )
                        .primary(e.span, "no elements and no expected type")
                        .help("annotate the binding (`const xs: int[] = []`) or cast it (`[] as int[]`)"),
                    );
                    return Ty::Error;
                }
                // The first element that isn't an untyped literal decides the type, so
                // `[1, x]` takes `x`'s type; all literals: `int`, or `number` with a float.
                let mut elem = match elems.iter().find(|x| !untyped_lit(x)) {
                    Some(x) => self.infer(x),
                    None if elems.iter().any(is_float_lit) => Ty::NUMBER,
                    None => Ty::INT,
                };
                if elem.is_error() {
                    for x in elems {
                        self.infer(x);
                    }
                    return Ty::Error;
                }
                // (Of promises, one that may reject: it takes those that never do.)
                if matches!(&elem, Ty::Class(_, _, args) if args.contains(&Ty::Never)) {
                    for x in elems {
                        let t = self.infer(x);
                        if t != elem && self.upcasts(&elem, &t) {
                            elem = t;
                        }
                    }
                }
                let want = Expect::new(elem.clone());
                for x in elems {
                    self.check(x, &want);
                }
                Ty::Array(Box::new(elem))
            }
        }
    }

    /// `[value; count]`: a fixed array.
    fn repeat_lit(&mut self, e: &Expr, value: &Expr, count: u64, want: Option<&Expect>) -> Ty {
        match want.map(|w| (&w.ty, w)) {
            Some((Ty::Fixed(t, n), w)) => {
                if *n != count {
                    self.wrong_length(e, w, *n as usize, count as usize);
                }
                self.check(value, &Expect::new((**t).clone()));
                w.ty.clone()
            }
            _ => {
                let t = self.infer(value);
                if t.is_error() {
                    return Ty::Error;
                }
                Ty::Fixed(Box::new(t), count)
            }
        }
    }

    /// `start..end`: both bounds join to one integer type.
    fn range(&mut self, e: &Expr, start: &Expr, end: &Expr, want: Option<&Expect>) -> Ty {
        let hint = want.and_then(|w| match &w.ty {
            Ty::Range(it) => Some(Expect::new(Ty::Int(*it))),
            _ => None,
        });
        let (lt, rt) = self.operands(start, end, hint.as_ref(), true);
        let t = if lt == rt || rt.is_error() {
            lt
        } else if lt.is_error() {
            rt
        } else if rt.widens_to(&lt) {
            self.types.coercions.insert(end.id, lt.clone());
            lt
        } else if lt.widens_to(&rt) {
            self.types.coercions.insert(start.id, rt.clone());
            rt
        } else {
            let mut d = Diagnostic::error(
                codes::MISMATCHED_TYPES,
                "the bounds of a range have different types",
            )
            .secondary(start.span, format!("`{lt}`"))
            .secondary(end.span, format!("`{rt}`"))
            .help("convert one side explicitly with `as`");
            d.labels[1].primary = true;
            self.diags.push(d);
            return Ty::Error;
        };
        match t {
            Ty::Int(it) => Ty::Range(it),
            Ty::Error => Ty::Error,
            other => {
                self.invalid_operand(e.span, "`..`", &other, "integer bounds");
                Ty::Error
            }
        }
    }

    /// `T` when an assignment target holds a reactive cell (a write, spec §16.2). Looks at
    /// the target's type without checking it (`write_cell` and `target_ty` do).
    fn reactive_target(&mut self, t: &Target, span: Span) -> Option<Ty> {
        let ty = match t {
            Target::Var(v) => {
                let span = self.var_binding(*v).span;
                self.var_ty(*v, span)
            }
            Target::Field { object, name, .. } => {
                let ot = self.peek_type(object)?.strip_immutable();
                let sid = match ot {
                    Ty::Class(sid, _, _) | Ty::Struct(sid, _, _) => sid,
                    _ => return None,
                };
                let def = self.program.struct_def(sid);
                let (_, f) = def.field(name)?;
                let args = ot.type_args().to_vec();
                f.ty.subst(Ty::type_owner(sid), &args)
            }
            Target::Index { .. } => return None,
        };
        self.reactive_arg(&ty, span)
    }

    /// `__reactive(v)`: a field initializer storing a new cell (not a write of one).
    fn creates_cell(&self, value: &Expr) -> bool {
        let ExprKind::Call { callee, .. } = &value.kind else {
            return false;
        };
        matches!(&callee.kind, ExprKind::Fn(id)
            if self.program.func(*id).name == "__reactive"
                && self.program.prelude_files.contains(&self.program.func(*id).span.file))
    }

    /// Whether `target = value` gives a field its reactive cell instead of writing the one it has:
    /// a field's initializer, a parameter property, and a constructor's assignment of a
    /// `Reactive<T>` field that has neither.
    fn gives_cell(&self, e: &Expr, target: &Target, value: &Expr) -> bool {
        if self.creates_cell(value) {
            return true;
        }
        let Target::Field {
            object,
            name,
            name_span,
            ..
        } = target
        else {
            return false;
        };
        // (Made by the resolver: it has no more of a span than the name.)
        if e.span == *name_span {
            return true;
        }
        let f = self
            .program
            .func(self.stack.last().expect("inside a function").id);
        f.name.ends_with(".constructor")
            && f.this.is_some_and(|(this, sid)| {
                matches!(object.kind, ExprKind::Var(Var::Local(l)) if l == this)
                    && self
                        .program
                        .struct_def(sid)
                        .field(name)
                        .is_some_and(|(_, fd)| !fd.preassigned)
            })
    }

    /// Records a write of a reactive cell, checking the target (and that it isn't a read-only
    /// `computed`).
    fn write_cell(&mut self, e: &Expr, target: &Target) {
        self.target_ty(target);
        self.types.reactive_writes.insert(e.id);
        self.types.uses_reactivity = true;
        if let Target::Var(v) = target
            && self.readonly_cells.contains(v)
        {
            let b = self.var_binding(*v);
            let (name, decl) = (b.name.clone(), b.span);
            self.diags.push(
                Diagnostic::error(
                    codes::REACTIVE,
                    format!("`{name}` is a read-only `computed`"),
                )
                .primary(e.span, "can't be assigned")
                .secondary(decl, "declared with `computed(getter)` here")
                .help("pass `{ get, set }` to `computed` to make it writable"),
            );
        }
    }

    /// Assignments to a `const` binding (other than writes of a reactive cell, which the
    /// resolver can't tell apart).
    fn check_assignable(&mut self, t: &Target, span: Span) {
        let Target::Var(v) = t else {
            return;
        };
        let b = self.var_binding(*v);
        if b.mutable {
            return;
        }
        let (name, decl) = (b.name.clone(), b.span);
        self.diags.push(
            Diagnostic::error(codes::ASSIGN_TO_CONST, format!("cannot assign to `{name}`"))
                .primary(span, "assignment to a constant")
                .secondary(decl, "declared with `const` here")
                .help(format!(
                    "declare it with `let` to reassign it: `let {name} = …`"
                )),
        );
    }

    /// The type of an assignment target, and the span that declared it.
    fn target_ty(&mut self, t: &Target) -> (Ty, Option<Span>) {
        match t {
            Target::Var(v) => {
                let span = self.var_binding(*v).span;
                (self.var_ty(*v, span), Some(span))
            }
            Target::Field {
                id,
                object,
                name,
                name_span,
            } => {
                let ot = self.infer(object);
                if self.through_immutable(object) {
                    self.immutable_mutation(*name_span, "assign a field");
                }
                let ot = ot.strip_immutable();
                self.check_readonly_field(&ot, name, *name_span);
                self.recv_args = ot.type_args().to_vec();
                match ot {
                    Ty::Struct(sid, _, _) => {
                        let t = self.field(*id, sid, name, *name_span);
                        let span = self
                            .program
                            .struct_def(sid)
                            .field(name)
                            .map(|(_, f)| f.span);
                        (t, span)
                    }
                    Ty::Class(sid, _, ref args)
                        if self.is_core_map(&sid)
                            && args.first() == Some(&Ty::Str)
                            && (self.program.struct_def(sid).field(name).is_none()
                                || !self.program.struct_def(sid).is_public(name))
                            && self.program.struct_def(sid).methods_named(name).is_empty() =>
                    {
                        // `rec.name = v`: its entry (#383).
                        self.types.records.insert(*id);
                        (args.get(1).cloned().unwrap_or(Ty::Error), None)
                    }
                    Ty::Class(sid, ..) => {
                        let def = self.program.struct_def(sid);
                        if def.field(name).is_none()
                            && let Some(f) = def.setter(name)
                        {
                            self.check_access(sid, name, *name_span);
                            self.types.setters.insert(*id, f);
                            // (Of a generic class: with this object's type arguments.)
                            let owner = self.program.func(f).owner.unwrap_or(sid);
                            let args = self.program.owner_args(&ot, owner);
                            let t = self.types.sigs[f.0 as usize]
                                .params
                                .first()
                                .map_or(Ty::Error, |t| t.subst(Ty::type_owner(owner), &args));
                            return (t, None);
                        }
                        if def.field(name).is_none() && def.getter(name).is_some() {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::ASSIGN_TO_CONST,
                                    format!("`{name}` has a getter but no setter"),
                                )
                                .primary(*name_span, "can't be assigned"),
                            );
                            return (Ty::Error, None);
                        }
                        let t = self.field(*id, sid, name, *name_span);
                        let span = def.field(name).map(|(_, f)| f.span);
                        (t, span)
                    }
                    Ty::Error => (Ty::Error, None),
                    // JavaScript's `xs.length = n` (#429): arrays don't grow or shrink that way.
                    Ty::Array(_) if name == "length" => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::ASSIGN_TO_CONST,
                                "an array's `length` can't be assigned",
                            )
                            .primary(*name_span, "read-only")
                            .help("shorten it with `xs.splice(n)` (`xs.splice(0)` empties it); grow it with `push`"),
                        );
                        (Ty::Error, None)
                    }
                    other => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::UNKNOWN_MEMBER,
                                format!("`{other}` has no field `{name}`"),
                            )
                            .primary(*name_span, "unknown field"),
                        );
                        (Ty::Error, None)
                    }
                }
            }
            Target::Index { object, index, .. } => {
                let ot = self.infer(object);
                if self.through_immutable(object) {
                    self.immutable_mutation(object.span, "assign an element");
                }
                let ot = ot.strip_immutable();
                match ot {
                    Ty::Array(t) | Ty::Fixed(t, _) | Ty::FixedN(t, _) => {
                        self.check(index, &Expect::new(Ty::INT));
                        (*t, None)
                    }
                    Ty::Tuple(ts) => (self.tuple_index(&ts, index), None),
                    Ty::Error => {
                        self.infer(index);
                        (Ty::Error, None)
                    }
                    Ty::Str => {
                        self.infer(index);
                        self.diags.push(
                            Diagnostic::error(codes::INVALID_OPERANDS, "strings are immutable")
                                .primary(object.span, "can't assign to a character of a string")
                                .help("build a new string instead, e.g. with a template"),
                        );
                        (Ty::Error, None)
                    }
                    // `obj[i] op= v`: `operator []`, then `operator []=`.
                    t @ (Ty::Struct(..) | Ty::Class(..))
                        if self.operator_for(&t, "op[]=", None).is_some() =>
                    {
                        let set = self
                            .operator_for(&t, "op[]=", Some(index))
                            .expect("checked");
                        let get = self.operator_for(&t, "op[]", Some(index));
                        self.types.element_ops.insert(index.id, (get, set));
                        let params = self.types.sigs[set.0 as usize].params.clone();
                        let owner = self.program.func(set).owner;
                        let params: Vec<Ty> = params
                            .iter()
                            .map(|p| match owner {
                                Some(o) => {
                                    p.subst(Ty::type_owner(o), &self.program.owner_args(&t, o))
                                }
                                None => p.clone(),
                            })
                            .collect();
                        let [key, value] = &params[..] else {
                            self.infer(index);
                            return (Ty::Error, None);
                        };
                        self.check(index, &Expect::new(key.clone()));
                        (value.clone(), None)
                    }
                    other => {
                        self.infer(index);
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{other}` can't be indexed"),
                            )
                            .primary(object.span, format!("has type `{other}`")),
                        );
                        (Ty::Error, None)
                    }
                }
            }
        }
    }

    /// A class member read (`obj.name`): a field or a getter.
    fn class_member(
        &mut self,
        id: ExprId,
        sid: StructId,
        name: &str,
        span: Span,
        want: Option<&Expect>,
    ) -> Ty {
        let def = self.program.struct_def(sid);
        // A record's property: its entry, or `null` (#383).
        // (A private member, outside the class, is no member: `rec.count`.)
        if self.is_core_map(&sid)
            && (def.field(name).is_none() || !def.is_public(name))
            && def.getter(name).is_none()
            && def.methods_named(name).is_empty()
            && self.recv_args.first() == Some(&Ty::Str)
        {
            let args = std::mem::take(&mut self.recv_args);
            self.types.records.insert(id);
            return args.get(1).cloned().unwrap_or(Ty::Error).nullable();
        }
        if def.field(name).is_none()
            && let Some(g) = def.getter(name)
        {
            self.check_access(sid, name, span);
            self.types.getters.insert(id, g);
            let f = self.program.func(g);
            if f.ret.is_none() && self.state[g.0 as usize] == FnState::Unchecked {
                self.check_fn(g);
            }
            // A generic class's getter (or its generic base's): its result in the receiver's type
            // arguments.
            let args = std::mem::take(&mut self.recv_args);
            let owner = f.owner.unwrap_or(sid);
            let args: Vec<Ty> = if owner == sid {
                args
            } else {
                let base = self.program.base_args_of(sid, owner).unwrap_or_default();
                base.iter()
                    .map(|t| t.subst(Ty::type_owner(sid), &args))
                    .collect()
            };
            return self.types.sigs[g.0 as usize]
                .ret
                .subst(Ty::type_owner(owner), &args);
        }
        if def.field(name).is_none() && !def.methods_named(name).is_empty() {
            return self.bound_method(id, sid, name, span, want);
        }
        self.field(id, sid, name, span)
    }

    /// `obj.m` used as a value: a function calling `m` on `obj` (#151). Of overloads, the one
    /// whose parameter types are the expected function type's.
    fn bound_method(
        &mut self,
        id: ExprId,
        sid: StructId,
        name: &str,
        span: Span,
        want: Option<&Expect>,
    ) -> Ty {
        let def = self.program.struct_def(sid);
        let recv = std::mem::take(&mut self.recv_args);
        if !def.generics.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    codes::NOT_IMPLEMENTED,
                    "methods of generic classes as values aren't implemented yet",
                )
                .primary(span, "call it instead, or wrap it in a closure"),
            );
            return Ty::Error;
        }
        let cands = def.methods_named(name);
        for c in &cands {
            if self.program.func(*c).ret.is_none() && self.state[c.0 as usize] == FnState::Unchecked
            {
                self.check_fn(*c);
            }
        }
        let m = if cands.len() == 1 {
            cands[0]
        } else {
            let wanted = want.and_then(|w| match &w.ty {
                Ty::Fn(ps, _, _) => Some(ps.clone()),
                _ => None,
            });
            let fits: Vec<FnId> = match &wanted {
                Some(ps) => cands
                    .iter()
                    .copied()
                    .filter(|c| *self.types.sigs[c.0 as usize].params == **ps)
                    .collect(),
                None => Vec::new(),
            };
            match fits.as_slice() {
                [one] => *one,
                _ => {
                    let cname = def.name.clone();
                    self.diags.push(
                        Diagnostic::error(
                            codes::AMBIGUOUS_OVERLOAD,
                            format!("which overload of `{cname}.{name}` is meant isn't known"),
                        )
                        .primary(span, "an overloaded method used as a value")
                        .help("give it a function type: `const f: (x: int) => int = obj.m`"),
                    );
                    return Ty::Error;
                }
            }
        };
        let _ = recv;
        if !self.program.func(m).generics.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    codes::NOT_IMPLEMENTED,
                    "generic methods as values aren't implemented yet",
                )
                .primary(span, "call it instead, or wrap it in a closure"),
            );
            return Ty::Error;
        }
        self.check_access(sid, name, span);
        self.types.bound_methods.insert(id, m);
        let sig = self.types.sigs[m.0 as usize].clone();
        let ts = self.types.fn_throws[m.0 as usize].clone();
        Ty::Fn(sig.params.into(), Box::new(sig.ret), ts.into())
    }

    /// Reports use of a private class member outside the class.
    fn check_access(&mut self, sid: StructId, name: &str, span: Span) {
        let def = self.program.struct_def(sid);
        if !def.is_class || def.is_public(name) {
            return;
        }
        // Private: only the declaring class. Protected: it and its subclasses.
        let declared = def.declared_in.get(name).copied().unwrap_or(sid);
        let owner = self.func().owner;
        let allowed = match owner {
            Some(o) if def.protected.contains(name) => self.program.is_subclass(o, declared),
            Some(o) => o == declared,
            None => false,
        };
        if allowed {
            return;
        }
        let what = if def.protected.contains(name) {
            "protected"
        } else {
            "private"
        };
        let dname = self.program.struct_def(declared).name.clone();
        if what == "protected" {
            self.diags.push(
                Diagnostic::error(
                    codes::PRIVATE_MEMBER,
                    format!("`{name}` is protected in `{dname}`"),
                )
                .primary(span, "used outside the class and its subclasses"),
            );
            return;
        }
        let def = self.program.struct_def(declared);
        self.diags.push(
            Diagnostic::error(
                codes::PRIVATE_MEMBER,
                format!("`{name}` is private to `{}`", def.name),
            )
            .primary(span, "used outside the class")
            .secondary(def.name_span, format!("`{}` is declared here", def.name))
            .help(format!(
                "class members are private by default; declare it `public {name}` to use it here"
            )),
        );
    }

    /// Looks up a struct field for `object.name` and records its index under `id`.
    fn field(&mut self, id: ExprId, sid: StructId, name: &str, span: Span) -> Ty {
        let args = std::mem::take(&mut self.recv_args);
        let def = self.program.struct_def(sid);
        match def.field(name) {
            Some((i, f)) => {
                let t = f.ty.subst(Ty::type_owner(sid), &args);
                self.types.fields.insert(id, i as u32);
                self.check_access(sid, name, span);
                t
            }
            None => {
                let mut d = Diagnostic::error(
                    codes::UNKNOWN_MEMBER,
                    format!("`{}` has no field `{name}`", def.name),
                )
                .primary(span, "unknown field")
                .secondary(def.name_span, format!("`{}` is declared here", def.name));
                if def.method(name).is_some() {
                    d = d.help(format!("`{name}` is a method; call it: `{name}()`"));
                } else if !def.fields.is_empty() {
                    let names: Vec<&str> = def.fields.iter().map(|f| f.name.as_str()).collect();
                    d = d.note(format!("its fields are: {}", names.join(", ")));
                }
                self.diags.push(d);
                Ty::Error
            }
        }
    }

    /// A struct literal: every field exactly once.
    fn is_core_map(&self, sid: &StructId) -> bool {
        self.program.is_core_map(*sid)
    }

    /// The `Map<K, V>` an object literal builds when `want` is one (or `Map<K, V>?`, or a union
    /// with one, possibly nullable: `headers?: HeadersInit`).
    fn wanted_map(&self, want: Option<&Expect>) -> Option<Ty> {
        let is_map = |t: &Ty| matches!(t, Ty::Class(sid, _, _) if self.is_core_map(sid));
        let mut t = want?.ty.strip_immutable();
        if let Ty::Nullable(inner) = &t {
            t = inner.strip_immutable();
        }
        match &t {
            t if is_map(t) => Some(t.clone()),
            Ty::Union(_, ms) => ms.iter().map(|m| m.strip_immutable()).find(|m| is_map(m)),
            _ => None,
        }
    }

    /// A map literal passed for generic parameter type `p` (`Map<K, V>` with type parameters of
    /// `owner`): infers the entries, unifies their types with `K` and `V`, then checks the
    /// literal against the instance.
    fn infer_map_literal(
        &mut self,
        e: &Expr,
        fields: &[FieldInit],
        owner: u32,
        p: &Ty,
        subst: &mut [Option<Ty>],
    ) -> Ty {
        let (kp, vp) = self.program.map_args(p).expect("a map type");
        let (kp, vp) = (kp.clone(), vp.clone());
        for f in fields {
            match &f.key {
                InitKey::Name | InitKey::Str => self.unify(owner, &kp, &Ty::Str, subst),
                InitKey::Computed(k) => {
                    let t = self.infer(k);
                    self.unify(owner, &kp, &t, subst);
                }
                InitKey::Spread => {
                    let t = self.infer(&f.value);
                    self.unify(owner, p, &t, subst);
                    continue;
                }
            }
            let t = self.infer(&f.value);
            self.unify(owner, &vp, &t, subst);
        }
        let args: Vec<Ty> = subst
            .iter()
            .map(|t| t.clone().unwrap_or(Ty::Error))
            .collect();
        let map = p.subst(owner, &args);
        self.map_literal_with(e, map, fields, true)
    }

    /// `{ a: 1, "b": 2, [k]: v, ...m }` building `map` (`Map<K, V>`).
    fn map_literal(&mut self, e: &Expr, map: Ty, fields: &[FieldInit]) -> Ty {
        self.map_literal_with(e, map, fields, false)
    }

    /// `map_literal`, with the entries' expressions already inferred if `inferred`.
    fn map_literal_with(&mut self, e: &Expr, map: Ty, fields: &[FieldInit], inferred: bool) -> Ty {
        let fit = |this: &mut Self, x: &Expr, t: &Ty| {
            if inferred {
                let found = this.types.expr(x.id).clone();
                this.coerce(x, found, &Expect::new(t.clone()));
            } else {
                this.check(x, &Expect::new(t.clone()));
            }
        };
        let Ty::Class(_, _, args) = &map else {
            unreachable!("a map type")
        };
        let (k, v) = (args[0].clone(), args[1].clone());
        let mut seen: HashMap<&str, Span> = HashMap::new();
        for f in fields {
            match &f.key {
                InitKey::Name | InitKey::Str => {
                    if !k.is_error() && k.strip_immutable() != Ty::Str {
                        self.diags.push(
                            Diagnostic::error(
                                codes::MISMATCHED_TYPES,
                                format!("a `{map}` literal can't have the key `{}`", f.name),
                            )
                            .primary(f.name_span, format!("a string, but the keys are `{k}`"))
                            .help("write a computed key: `[key]: value`"),
                        );
                    }
                    if let Some(prev) = seen.insert(&f.name, f.name_span) {
                        self.diags.push(
                            Diagnostic::error(
                                codes::DUPLICATE_FIELD,
                                format!("key `{}` is given twice", f.name),
                            )
                            .primary(f.name_span, "given again here")
                            .secondary(prev, "first given here"),
                        );
                    }
                    fit(self, &f.value, &v);
                }
                InitKey::Computed(key) => {
                    fit(self, key, &k);
                    fit(self, &f.value, &v);
                }
                InitKey::Spread => {
                    fit(self, &f.value, &map);
                }
            }
        }
        self.types.map_literals.insert(e.id, map.clone());
        map
    }

    /// `...rest` in `const { a, ...rest } = object` (#53): an anonymous object of the fields
    /// other than `without` (a class's fields that aren't private).
    fn rest_of(&mut self, e: &Expr, object: &Expr, without: &[String]) -> Ty {
        let t = self.infer(object).strip_immutable();
        let (sid, args) = match &t {
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => (*sid, args.clone()),
            Ty::Error => return Ty::Error,
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        codes::PATTERN_MISMATCH,
                        format!("`...rest` needs an object, not `{t}`"),
                    )
                    .primary(e.span, "not a struct or a class instance"),
                );
                return Ty::Error;
            }
        };
        let def = self.program.struct_def(sid);
        let owner = Ty::type_owner(sid);
        let mut kept: Vec<(String, u32, Ty)> = def
            .fields
            .iter()
            .enumerate()
            .filter(|(_, f)| !without.contains(&f.name) && !def.private.contains(&f.name))
            .map(|(i, f)| (f.name.clone(), i as u32, f.ty.subst(owner, &args)))
            .collect();
        kept.sort_by(|a, b| a.0.cmp(&b.0));
        let names: Vec<String> = kept.iter().map(|k| k.0.clone()).collect();
        let Some(anon) = self.program.anon_structs.get(&names).copied() else {
            // Not made yet: the driver resolves again with it (no error unless it's still
            // missing then).
            if !self.types.anon_requests.contains(&names) {
                self.types.anon_requests.push(names);
            }
            return Ty::Error;
        };
        self.types
            .rest_fields
            .insert(e.id, kept.iter().map(|k| k.1).collect());
        self.program.struct_def(anon).ty_with(
            anon,
            kept.into_iter().map(|k| k.2).collect::<Vec<_>>().into(),
        )
    }

    fn object(
        &mut self,
        e: &Expr,
        ty: Option<StructId>,
        anon: Option<StructId>,
        fields: &[FieldInit],
        type_args: &[Ty],
        want: Option<&Expect>,
    ) -> Ty {
        if ty.is_none()
            && let Some(map) = self.wanted_map(want)
        {
            return self.map_literal(e, map, fields);
        }
        let discriminated = ty.is_none()
            && matches!(want.map(|w| &w.ty), Some(Ty::Enum(eid, _, _))
                if matches!(self.program.enum_def(*eid).origin, crate::hir::EnumOrigin::Discriminated(_)));
        if let Some(f) = fields.iter().find(|f| match f.key {
            InitKey::Name => false,
            // `Point { ...p, x: 1 }`: struct literals take spreads of their own type.
            InitKey::Spread => discriminated,
            _ => true,
        }) {
            for f in fields {
                f.exprs().for_each(|x| {
                    self.infer(x);
                });
            }
            let d = match f.key {
                InitKey::Str | InitKey::Computed(_) => {
                    let what = if matches!(f.key, InitKey::Str) {
                        "string keys"
                    } else {
                        "computed keys"
                    };
                    Diagnostic::error(
                        codes::UNKNOWN_OBJECT_TYPE,
                        format!("{what} only appear in map literals"),
                    )
                    .primary(f.name_span, "needs a `Map` to build")
                    .help("annotate the binding with the map type: `const m: Map<string, int> = { … }`")
                }
                _ => Diagnostic::error(
                    codes::UNKNOWN_OBJECT_TYPE,
                    "a discriminated union's object literal can't spread",
                )
                .primary(
                    f.name_span,
                    "the variant is chosen by a literal discriminant",
                )
                .help("write every field"),
            };
            self.diags.push(d);
            return Ty::Error;
        }
        if ty.is_none()
            && let Some(Ty::Enum(eid, ename, _)) = want.map(|w| &w.ty)
            && let crate::hir::EnumOrigin::Discriminated(disc) = &self.program.enum_def(*eid).origin
        {
            return self.discriminated_object(e, *eid, ename, disc, fields);
        }
        // A union with one struct member (`Duration | DurationParts`): the literal is that
        // member.
        let union_want = match want.map(|w| (&w.ty, w)) {
            Some((Ty::Union(_, ms), w)) => {
                let structs: Vec<&Ty> = ms.iter().filter(|m| matches!(m, Ty::Struct(..))).collect();
                match structs.as_slice() {
                    [one] => Some(Expect::from((*one).clone(), w.origin)),
                    _ => None,
                }
            }
            _ => None,
        };
        let want = union_want.as_ref().or(want);
        let sid = match (ty, want.map(|w| &w.ty)) {
            (Some(s), _) => s,
            (None, Some(Ty::Struct(s, _, _))) => *s,
            // (`{ … }` where a `S?` is expected builds an `S`.)
            (None, Some(Ty::Nullable(inner))) if matches!(**inner, Ty::Struct(..)) => {
                let Ty::Struct(s, _, _) = &**inner else {
                    unreachable!("checked")
                };
                *s
            }
            // Nothing that says which: the anonymous struct of the literal's names (#53).
            (None, _) if anon.is_some() => anon.expect("checked"),
            _ => {
                for f in fields {
                    self.infer(&f.value);
                }
                self.diags.push(
                    Diagnostic::error(codes::UNKNOWN_OBJECT_TYPE, "can't tell which struct this object literal builds")
                        .primary(e.span, "no struct type is expected here")
                        .help("name the type: `Point { x: 1, y: 2 }`, or annotate the binding: `const p: Point = { … }`"),
                );
                return Ty::Error;
            }
        };
        let def = self.program.struct_def(sid);
        // A generic struct's type arguments: given, expected, or inferred from the fields.
        let owner = Ty::type_owner(sid);
        let mut spreads_inferred = false;
        let targs: Vec<Ty> = if def.generics.is_empty() {
            Vec::new()
        } else if !type_args.is_empty() {
            type_args.to_vec()
        } else if let Some(Ty::Struct(s, _, a)) = want.map(|w| &w.ty)
            && *s == sid
        {
            a.to_vec()
        } else {
            let mut subst: Vec<Option<Ty>> = vec![None; def.generics.len()];
            // `Box { ...b }`: a spread of the same struct gives all of them.
            spreads_inferred = true;
            for f in fields.iter().filter(|f| matches!(f.key, InitKey::Spread)) {
                if let Ty::Struct(s, _, a) = self.infer(&f.value).strip_immutable()
                    && s == sid
                {
                    for (slot, t) in subst.iter_mut().zip(a.iter()) {
                        slot.get_or_insert_with(|| t.clone());
                    }
                }
            }
            for late in [false, true] {
                for f in fields {
                    if matches!(f.key, InitKey::Spread) {
                        continue;
                    }
                    if needs_context(&f.value) != late {
                        continue;
                    }
                    if let Some((_, fd)) = def.field(&f.name)
                        && fd.ty.has_params(owner)
                        && !subst_complete(&fd.ty, owner, &subst)
                    {
                        let t = self.infer(&f.value);
                        self.unify(owner, &fd.ty, &t, &mut subst);
                    }
                }
            }
            subst
                .into_iter()
                .enumerate()
                .map(|(i, t)| {
                    t.or_else(|| def.generics[i].default.clone())
                        .unwrap_or_else(|| {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::CANT_INFER,
                                    format!(
                                        "can't infer the type argument `{}`",
                                        def.generics[i].name
                                    ),
                                )
                                .primary(e.span, "not determined by the fields")
                                .help(format!("write `{}<…> {{ … }}`", def.name)),
                            );
                            Ty::Error
                        })
                })
                .collect()
        };
        let mut seen: Vec<Option<Span>> = vec![None; def.fields.len()];
        let mut order = Vec::new();
        let mut spread = false;
        for f in fields {
            if matches!(f.key, InitKey::Spread) {
                // Every field, from a value of the literal's own type.
                let me = def.ty_with(sid, targs.clone().into());
                if spreads_inferred {
                    let found = self.types.expr(f.value.id).clone();
                    self.coerce(&f.value, found, &Expect::new(me));
                } else {
                    self.check(&f.value, &Expect::new(me));
                }
                spread = true;
                order.push(SPREAD_SLOT);
                continue;
            }
            match def.field(&f.name) {
                Some((i, fd)) => {
                    let fty = fd.ty.subst(owner, &targs);
                    if let Some(prev) = seen[i] {
                        self.diags.push(
                            Diagnostic::error(
                                codes::DUPLICATE_FIELD,
                                format!("field `{}` is given twice", f.name),
                            )
                            .primary(f.name_span, "given again here")
                            .secondary(prev, "first given here"),
                        );
                    }
                    seen[i] = Some(f.name_span);
                    order.push(i as u32);
                    let found = self.types.expr(f.value.id).clone();
                    if found.is_error() || !fty.has_any_params() && found == Ty::Error {
                        self.check(&f.value, &Expect::from(fty, Some(fd.span)));
                    } else if self.types.exprs[f.value.id.0 as usize] != Ty::Error
                        && !def.generics.is_empty()
                        && type_args.is_empty()
                    {
                        // Already inferred while finding the type arguments.
                        self.coerce(&f.value, found, &Expect::from(fty, Some(fd.span)));
                    } else {
                        self.check(&f.value, &Expect::from(fty, Some(fd.span)));
                    }
                }
                None => {
                    self.infer(&f.value);
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("`{}` has no field `{}`", def.name, f.name),
                        )
                        .primary(f.name_span, "unknown field")
                        .secondary(def.name_span, format!("`{}` is declared here", def.name)),
                    );
                    order.push(u32::MAX);
                }
            }
        }
        let missing: Vec<&str> = def
            .fields
            .iter()
            .zip(&seen)
            // An optional struct field (`p?: T`) is `null` if left out; a spread gives them all.
            .filter(|(f, s)| s.is_none() && !(f.preassigned && !def.is_class) && !spread)
            .map(|(f, _)| f.name.as_str())
            .collect();
        if !missing.is_empty() {
            let list = missing
                .iter()
                .map(|m| format!("`{m}`"))
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(
                Diagnostic::error(
                    codes::MISSING_FIELDS,
                    format!(
                        "missing field{} {list}",
                        if missing.len() == 1 { "" } else { "s" }
                    ),
                )
                .primary(e.span, format!("`{}` needs every field", def.name))
                .secondary(def.name_span, format!("`{}` is declared here", def.name)),
            );
        }
        self.types.objects.insert(e.id, (sid, order));
        def.ty_with(sid, targs.into())
    }

    /// `{ kind: "click", x: 1, y: 2 }` for a discriminated union: the discriminant picks the
    /// variant, whose fields must all be given.
    fn discriminated_object(
        &mut self,
        e: &Expr,
        eid: EnumId,
        ename: &std::sync::Arc<str>,
        disc: &str,
        fields: &[FieldInit],
    ) -> Ty {
        let def = self.program.enum_def(eid);
        let tag = fields.iter().find(|f| f.name == disc);
        let vi = match tag.map(|f| &f.value.kind) {
            Some(ExprKind::Str(s)) => def.variant(s).map(|(i, _)| i),
            _ => None,
        };
        let Some(vi) = vi else {
            for f in fields {
                self.infer(&f.value);
            }
            let names: Vec<String> = def
                .variants
                .iter()
                .map(|v| format!("{:?}", v.name))
                .collect();
            self.diags.push(
                Diagnostic::error(
                    codes::UNKNOWN_OBJECT_TYPE,
                    format!("this object doesn't say which `{ename}` it is"),
                )
                .primary(e.span, format!("needs `{disc}: …` with a literal"))
                .note(format!("`{disc}` is one of {}", names.join(", "))),
            );
            return Ty::Error;
        };
        let var = &def.variants[vi as usize];
        let mut seen = vec![false; var.fields.len()];
        let mut order = Vec::new();
        for f in fields {
            match var.field(&f.name) {
                Some((i, fd)) => {
                    seen[i] = true;
                    order.push(i as u32);
                    self.check(&f.value, &Expect::from(fd.ty.clone(), Some(fd.span)));
                }
                None => {
                    order.push(u32::MAX);
                    self.infer(&f.value);
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!(
                                "`{ename}` with `{disc}: {:?}` has no field `{}`",
                                var.name, f.name
                            ),
                        )
                        .primary(f.name_span, "unknown field"),
                    );
                }
            }
        }
        let missing: Vec<String> = var
            .fields
            .iter()
            .zip(&seen)
            .filter(|(fd, s)| !**s && !fd.preassigned)
            .map(|(fd, _)| format!("`{}`", fd.name))
            .collect();
        if !missing.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    codes::MISSING_FIELDS,
                    format!("missing {}", missing.join(", ")),
                )
                .primary(e.span, "every field is needed"),
            );
        }
        self.types.object_variants.insert(e.id, (eid, vi, order));
        Ty::Enum(eid, ename.clone(), std::sync::Arc::from([]))
    }

    /// Whether `==` is defined: primitives, strings, and structs whose fields all are.
    /// Whether values of `t` have a `hashCode` (built in, derived or written).
    fn hashable(&self, t: &Ty) -> bool {
        match t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Error => true,
            Ty::Struct(..) | Ty::Enum(..) | Ty::Tuple(_) | Ty::Fixed(..) => self.equatable(t),
            Ty::Class(sid, _, _) => self.program.struct_def(*sid).method("hashCode").is_some(),
            Ty::Lits(b, _) | Ty::Distinct(_, _, b) | Ty::Immutable(b) => self.hashable(b),
            Ty::Param(..) => self.bounds_of(t).contains(&Bound::Hashable),
            _ => false,
        }
    }

    fn equatable(&self, t: &Ty) -> bool {
        match t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Error => true,
            // Pointers compare by address.
            Ty::Ref(_) => true,
            Ty::Struct(sid, _, args) => self
                .program
                .struct_def(*sid)
                .fields
                .iter()
                .all(|f| self.equatable(&f.ty.subst(Ty::type_owner(*sid), args))),
            Ty::Tuple(ts) => ts.iter().all(|t| self.equatable(t)),
            Ty::Nullable(t) => self.equatable(t),
            Ty::Lits(b, _) | Ty::Distinct(_, _, b) | Ty::Immutable(b) => self.equatable(b),
            Ty::Union(_, ms) => ms.iter().all(|m| self.equatable(m)),
            Ty::Variant(..) => true,
            Ty::Param(..) => self
                .bounds_of(t)
                .iter()
                .any(|b| matches!(b, Bound::Comparable | Bound::Equatable | Bound::Hashable)),
            // Classes without `equals` compare by identity.
            Ty::Class(..) => true,
            Ty::Enum(id, _, args) => self.program.enum_def(*id).variants.iter().all(|v| {
                v.fields
                    .iter()
                    .all(|f| self.equatable(&f.ty.subst(Ty::enum_owner(*id), args)))
            }),
            Ty::Fixed(t, _) => self.equatable(t),
            Ty::Range(_) => true,
            _ => false,
        }
    }

    /// The `format` method of a struct or class implementing the core `Formattable`
    /// interface.
    fn formattable_method(&self, t: &Ty) -> Option<FnId> {
        let iface = self
            .program
            .structs
            .iter()
            .position(|d| d.is_interface && d.name == "Formattable")
            .map(|i| StructId(i as u32))?;
        // `T extends Formattable` (#57): the interface's method, which lowering replaces by
        // the instance's type's.
        if let Ty::Param(..) = t {
            return self
                .bounds_of(t)
                .contains(&Bound::Iface(iface))
                .then(|| self.program.struct_def(iface).method("format"))
                .flatten();
        }
        let (Ty::Struct(sid, _, _) | Ty::Class(sid, _, _)) = t else {
            return None;
        };
        if *sid == iface || !self.program.implements(*sid, iface) {
            return None;
        }
        self.program.struct_def(*sid).method("format")
    }

    /// A value's own string form, without a spec (#57): `Formattable`'s `format("")`, or a
    /// struct's `toString(): string` (classes have theirs already).
    fn string_method(&self, t: &Ty) -> Option<FnId> {
        if let Some(m) = self.formattable_method(t) {
            return Some(m);
        }
        let Ty::Struct(sid, _, _) = t else {
            return None;
        };
        let m = self.program.struct_def(*sid).method("toString")?;
        let f = self.program.func(m);
        (f.params.is_empty()
            && f.generics.is_empty()
            && f.ret.as_ref().is_none_or(|r| *r == Ty::Str))
        .then_some(m)
    }

    /// Parses and checks a template part's format spec against the part's type.
    fn format_spec(&mut self, e: &Expr, spec: &str) {
        let t = self.types.final_ty(e.id).clone();
        if t.is_error() {
            return;
        }
        match crate::format::parse(spec).and_then(|f| crate::format::check(&f, &t).map(|()| f)) {
            Ok(f) => {
                self.types.formats.insert(e.id, f);
            }
            Err(why) => self.diags.push(
                Diagnostic::error(
                    codes::INVALID_FORMAT_SPEC,
                    format!("invalid format spec `{spec}`"),
                )
                .primary(e.span, format!("formatted with `:{spec}`"))
                .note(why),
            ),
        }
    }

    /// A literal where a literal type or a union is expected: the literal type (or union
    /// member) it belongs to.
    fn lit_in(&mut self, e: &Expr, lit: &LitVal, want: &Ty) -> Ty {
        let want = match want {
            Ty::Nullable(inner) => &**inner,
            w => w,
        };
        let base = match lit {
            LitVal::Str(_) => Ty::Str,
            LitVal::Int(_) => Ty::INT,
            LitVal::Bool(_) => Ty::Bool,
        };
        let fits = |t: &Ty| match (t, lit) {
            (Ty::Lits(_, ls), l) => ls.contains(l),
            (Ty::Str, LitVal::Str(_)) | (Ty::Bool, LitVal::Bool(_)) => true,
            (Ty::Char, LitVal::Str(s)) => s.chars().count() == 1,
            (Ty::Int(it), LitVal::Int(v)) => it.contains(*v),
            (Ty::Float(_), LitVal::Int(_)) => true,
            _ => false,
        };
        let pick = match want {
            Ty::Lits(..) => fits(want).then(|| want.clone()),
            Ty::Union(_, ms) => ms
                .iter()
                .find(|m| matches!(m, Ty::Lits(..)) && fits(m))
                .or_else(|| ms.iter().find(|m| fits(m)))
                .cloned(),
            _ => None,
        };
        match pick {
            Some(Ty::Char) => Ty::Char,
            Some(Ty::Float(f)) => Ty::Float(f),
            Some(Ty::Int(it)) => Ty::Int(it),
            Some(t) => t,
            None => {
                let shown = match lit {
                    LitVal::Str(s) => format!("{s:?}"),
                    LitVal::Int(v) => v.to_string(),
                    LitVal::Bool(b) => b.to_string(),
                };
                self.diags.push(
                    Diagnostic::error(codes::MISMATCHED_TYPES, "mismatched types")
                        .primary(e.span, format!("`{shown}` isn't a `{want}`")),
                );
                let _ = base;
                Ty::Error
            }
        }
    }

    /// The member of a union that a `from` value converts into: the same type, else the first
    /// it widens or upcasts to.
    /// Whether union `from` (or a nullable one) goes into union `to` (or a nullable one):
    /// each of its members is one of `to`'s, as `union_member` puts it there (#314).
    fn union_widens(&self, from: &Ty, to: &Ty) -> bool {
        let (from, to) = match (from, to) {
            (Ty::Nullable(a), Ty::Nullable(b)) => (&**a, &**b),
            (a, Ty::Nullable(b)) => (a, &**b),
            (a, b) => (a, b),
        };
        match (from, to) {
            (Ty::Union(a, fs), Ty::Union(b, ts)) => {
                a != b && fs.iter().all(|f| self.union_member(f, ts).is_some())
            }
            _ => false,
        }
    }

    fn union_member(&self, from: &Ty, members: &[Ty]) -> Option<usize> {
        members.iter().position(|m| m == from).or_else(|| {
            members
                .iter()
                .position(|m| from.widens_to(m) || self.upcasts(from, m))
        })
    }

    fn int_lit(
        &mut self,
        e: &Expr,
        v: i128,
        suffix: Option<NumSuffix>,
        want: Option<&Expect>,
    ) -> Ty {
        let t = match (suffix, want.map(|w| &w.ty)) {
            (Some(s), _) => suffix_ty(s),
            (None, Some(t @ (Ty::Int(_) | Ty::Float(_)))) => t.clone(),
            (None, Some(Ty::Nullable(inner))) if inner.is_numeric() => (**inner).clone(),
            // A literal can be a value of a numeric distinct type.
            (None, Some(d @ Ty::Distinct(_, _, b))) if b.is_numeric() => d.clone(),
            _ => Ty::INT,
        };
        if let Ty::Int(it) = t.erase()
            && !it.contains(v)
        {
            self.lit_out_of_range(e.span, v, it);
            return Ty::Error;
        }
        t
    }

    fn lit_out_of_range(&mut self, span: Span, v: i128, it: IntTy) {
        self.diags.push(
            Diagnostic::error(
                codes::LITERAL_OUT_OF_RANGE,
                format!("literal out of range for `{}`", it.name()),
            )
            .primary(span, format!("`{v}` doesn't fit"))
            .note(format!(
                "`{}` holds values from {} to {}",
                it.name(),
                it.min(),
                it.max()
            )),
        );
    }

    fn invalid_operand(&mut self, span: Span, op: &str, t: &Ty, needs: &str) {
        if t.is_error() {
            return;
        }
        self.diags.push(
            Diagnostic::error(
                codes::INVALID_OPERANDS,
                format!("{op} can't be applied to `{t}`"),
            )
            .primary(span, format!("has type `{t}`"))
            .note(format!("{op} needs {needs}")),
        );
        if let Ty::Nullable(_) = t {
            let d = self.diags.pop().expect("just pushed");
            self.diags.push(d.help(NULL_HELP));
        }
    }

    fn unary(&mut self, e: &Expr, op: UnOp, inner: &Expr, want: Option<&Expect>) -> Ty {
        // `-128i8`, `-9223372036854775808`: the range check sees the negated value.
        if op == UnOp::Neg
            && let ExprKind::Int(v, suffix) = inner.kind
        {
            let t = match (suffix, want.map(|w| &w.ty)) {
                (Some(s), _) => suffix_ty(s),
                (None, Some(t @ (Ty::Int(_) | Ty::Float(_)))) => t.clone(),
                _ => Ty::INT,
            };
            self.set(inner, t.clone());
            return match t {
                Ty::Int(it) if !it.signed() => {
                    self.invalid_operand(e.span, "unary `-`", &t, "a signed integer or a float");
                    Ty::Error
                }
                Ty::Int(it) if !it.contains(-(v as i128)) => {
                    self.lit_out_of_range(e.span, -(v as i128), it);
                    Ty::Error
                }
                t => t,
            };
        }
        let t = match want {
            Some(w) if matches!(op, UnOp::Neg | UnOp::Plus | UnOp::BitNot) && w.ty.is_numeric() => {
                self.infer_with(inner, Some(&Expect::new(base_of_lits(&w.ty))))
            }
            _ => self.infer(inner),
        };
        let t = self.whole_operand(inner, t);
        if matches!(t, Ty::Struct(..) | Ty::Class(..)) {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~",
                _ => "+",
            };
            let name = format!("op{sym}u");
            if let Some(m) = self.operator_for(&t, &name, None) {
                self.types.op_calls.insert(e.id, m);
                return self.call_fn(e, m, &[]);
            }
        }
        match op {
            UnOp::Neg => match &t {
                Ty::Int(it) if it.signed() => t,
                Ty::Float(_) | Ty::Error => t,
                _ => {
                    self.invalid_operand(e.span, "unary `-`", &t, "a signed integer or a float");
                    Ty::Error
                }
            },
            UnOp::Plus => {
                if t.is_numeric() || t.is_error() {
                    t
                } else {
                    self.invalid_operand(e.span, "unary `+`", &t, "a number");
                    Ty::Error
                }
            }
            UnOp::Not => {
                if matches!(t, Ty::Bool | Ty::Error) {
                    Ty::Bool
                } else {
                    self.invalid_operand(e.span, "`!`", &t, "a `bool`");
                    Ty::Error
                }
            }
            UnOp::BitNot => {
                if t.is_int() || t.is_error() {
                    t
                } else {
                    self.invalid_operand(e.span, "`~`", &t, "an integer");
                    Ty::Error
                }
            }
            _ => unreachable!("handled by the resolver"),
        }
    }

    /// Types both operands of a binary operator and joins them to one type.
    /// With `whole`, a literal type (`1 | 2`) asks only for its base of the other operand, as in
    /// `n + 3`; `n == 3` is a mistake.
    fn operands(&mut self, l: &Expr, r: &Expr, hint: Option<&Expect>, whole: bool) -> (Ty, Ty) {
        let asked = |t: &Ty| if whole { base_of_lits(t) } else { t.clone() };
        if self.pre_inferred.take() == Some(l.id) {
            let lt = self.types.expr(l.id).clone();
            let rt = self.infer_with(r, Some(&Expect::new(asked(&lt))));
            return (lt, rt);
        }
        if untyped_lit(l) && !untyped_lit(r) {
            let rt = self.infer_with(r, hint);
            let lt = self.check_or_join(l, &asked(&rt));
            return (lt, rt);
        }
        let lt = self.infer_with(l, hint);
        let rt = self.infer_with(r, Some(&Expect::new(asked(&lt))));
        (lt, rt)
    }

    /// `e`, of type `t`, as an operand: a literal type's value is one of its base type.
    fn whole_operand(&mut self, e: &Expr, t: Ty) -> Ty {
        let base = base_of_lits(&t);
        if base != t {
            self.types.coercions.insert(e.id, base.clone());
        }
        base
    }

    fn check_or_join(&mut self, e: &Expr, to: &Ty) -> Ty {
        let t = self.infer_with(e, Some(&Expect::new(to.clone())));
        if t.widens_to(to) && t != *to {
            self.types.coercions.insert(e.id, to.clone());
            return to.clone();
        }
        t
    }

    /// The common type of two operands, inserting a widening on one side if needed.
    fn join(&mut self, op_span: Span, op: BinOp, l: &Expr, lt: &Ty, r: &Expr, rt: &Ty) -> Ty {
        if lt == rt || rt.is_error() {
            return lt.clone();
        }
        if lt.is_error() {
            return rt.clone();
        }
        if rt.widens_to(lt) {
            self.types.coercions.insert(r.id, lt.clone());
            return lt.clone();
        }
        if lt.widens_to(rt) {
            self.types.coercions.insert(l.id, rt.clone());
            return rt.clone();
        }
        // Anything compares with `null` (as a `T?`, which a plain `T` never is null as).
        if matches!(op, BinOp::Eq | BinOp::Ne) && (*lt == Ty::Null || *rt == Ty::Null) {
            let t = if *lt == Ty::Null { rt } else { lt }.clone().nullable();
            for (x, xt) in [(l, lt), (r, rt)] {
                if *xt != t {
                    self.types.coercions.insert(x.id, t.clone());
                }
            }
            return t;
        }
        // A union member compared with the union.
        if let Ty::Union(_, ms) = lt
            && self.union_member(rt, ms).is_some()
        {
            self.types.coercions.insert(r.id, lt.clone());
            return lt.clone();
        }
        if let Ty::Union(_, ms) = rt
            && self.union_member(lt, ms).is_some()
        {
            self.types.coercions.insert(l.id, rt.clone());
            return rt.clone();
        }
        let mut d = Diagnostic::error(
            codes::INVALID_OPERANDS,
            format!("`{}` can't be applied to `{lt}` and `{rt}`", op.as_str()),
        )
        .secondary(l.span, format!("`{lt}`"))
        .secondary(r.span, format!("`{rt}`"));
        d.labels[1].primary = true;
        if lt.is_numeric() && rt.is_numeric() {
            d = d.help("convert one side explicitly with `as`");
        }
        let _ = op_span;
        self.diags.push(d);
        Ty::Error
    }

    fn binary(&mut self, e: &Expr, op: BinOp, l: &Expr, r: &Expr, want: Option<&Expect>) -> Ty {
        use BinOp::*;
        // A user type on the left: its operators and protocols.
        if !matches!(op, And | Or | Nullish | Shl | Shr | UShr) && !needs_context(l) {
            let hint = want
                .filter(|w| w.ty.is_numeric() && !matches!(op, Eq | Ne | Lt | Le | Gt | Ge))
                .map(|w| Expect::new(base_of_lits(&w.ty)));
            let lt = self.infer_with(l, hint.as_ref());
            if let Some(t) = self.user_binary(e, op, l, &lt, r) {
                return t;
            }
            // Pointer arithmetic: `p + n` / `p - n` moves by `n` elements.
            if matches!(lt, Ty::Ref(_)) && matches!(op, Add | Sub) {
                self.require_unsafe(e.span, "pointer arithmetic");
                let rt = self.infer_with(r, Some(&Expect::new(Ty::INT)));
                if !rt.is_int() && !rt.is_error() {
                    self.invalid_operand(r.span, "a pointer offset", &rt, "an integer");
                }
                if lt == Ty::Ref(Box::new(Ty::Void)) {
                    let what = format!("`{}`", op.as_str());
                    self.invalid_operand(
                        l.span,
                        &what,
                        &lt,
                        "a pointer to a sized type (convert it with `as ptr<u8>`)",
                    );
                }
                return lt;
            }
            self.pre_inferred = Some(l.id);
        }
        match op {
            And | Or => {
                self.check(l, &Expect::new(Ty::Bool));
                let f = self.facts(l);
                let known = if op == And { f.when_true } else { f.when_false };
                self.with_facts(known, |c| c.check(r, &Expect::new(Ty::Bool)));
                Ty::Bool
            }
            Nullish => self.nullish(l, r, want),
            Shl | Shr | UShr => {
                let hint = want
                    .filter(|w| w.ty.is_int())
                    .map(|w| Expect::new(base_of_lits(&w.ty)));
                let lt = self.infer_with(l, hint.as_ref());
                let lt = self.whole_operand(l, lt);
                let rt = self.infer_with(r, Some(&Expect::new(Ty::Int(IntTy::U32))));
                if !lt.is_int() && !lt.is_error() {
                    self.invalid_operand(l.span, &format!("`{}`", op.as_str()), &lt, "an integer");
                    return Ty::Error;
                }
                if !rt.is_int() && !rt.is_error() {
                    self.invalid_operand(r.span, "a shift amount", &rt, "an integer");
                }
                lt
            }
            Add | Sub | Mul | Div | Rem | Pow | BitAnd | BitOr | BitXor => {
                let hint = want
                    .filter(|w| w.ty.is_numeric())
                    .map(|w| Expect::new(base_of_lits(&w.ty)));
                let (lt, rt) = self.operands(l, r, hint.as_ref(), true);
                // `"n = " + n` / `n + " items"`: the other side's string form (spec §3.2).
                let is_str = |t: &Ty| t.erase() == Ty::Str;
                if op == Add && (is_str(&lt) || is_str(&rt)) {
                    for (x, xt) in [(l, &lt), (r, &rt)] {
                        // (A `Formattable` value's string form is its `format("")`, #57.)
                        if let Some(m) = self.string_method(xt) {
                            self.types.formattables.insert(x.id, m);
                        } else if !is_printable(xt) {
                            self.invalid_operand(x.span, "`+`", xt, "a value with a string form");
                        }
                    }
                    return Ty::Str;
                }
                let lt = self.whole_operand(l, lt);
                let rt = self.whole_operand(r, rt);
                let t = self.join(e.span, op, l, &lt, r, &rt);
                let ok = match op {
                    Add => t.is_numeric() || t == Ty::Str,
                    BitAnd | BitOr | BitXor => t.is_int(),
                    _ => t.is_numeric(),
                };
                if !ok && !t.is_error() {
                    let needs = match op {
                        Add => "numbers or strings",
                        BitAnd | BitOr | BitXor => "integers",
                        _ => "numbers",
                    };
                    self.invalid_operand(e.span, &format!("`{}`", op.as_str()), &t, needs);
                    return Ty::Error;
                }
                t
            }
            Lt | Le | Gt | Ge | Eq | Ne => {
                let order = !matches!(op, Eq | Ne);
                let (mut lt, mut rt) = self.operands(l, r, None, order);
                if order {
                    lt = self.whole_operand(l, lt);
                    rt = self.whole_operand(r, rt);
                }
                // Anything nullable compares with `null`.
                let with_null =
                    matches!(l.kind, ExprKind::Null) || matches!(r.kind, ExprKind::Null);
                // (An `unknown`'s `null` is a value it holds: no operators, spec §2.5.)
                if with_null && (lt == Ty::Unknown || rt == Ty::Unknown) {
                    self.diags.push(
                        Diagnostic::error(
                            codes::INVALID_OPERANDS,
                            format!("`{}` can't be applied to `unknown`", op.as_str()),
                        )
                        .primary(e.span, "compares an `unknown`")
                        .help("test it with `is null`"),
                    );
                    return Ty::Bool;
                }
                let t = self.join(e.span, op, l, &lt, r, &rt);
                let ok = match op {
                    Eq | Ne => with_null || self.equatable(&t),
                    _ => {
                        matches!(
                            t.erase(),
                            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str | Ty::Error
                        ) || self.bounds_of(&t).contains(&Bound::Comparable)
                    }
                };
                if !ok {
                    self.invalid_operand(
                        e.span,
                        &format!("`{}`", op.as_str()),
                        &t,
                        "comparable values",
                    );
                }
                Ty::Bool
            }
        }
    }

    /// The user method implementing operator `name` on `t` whose parameter fits `arg`
    /// (operators may be overloaded by the right operand's type).
    fn operator_for(&mut self, t: &Ty, name: &str, arg: Option<&Expr>) -> Option<FnId> {
        let (Ty::Struct(sid, _, _) | Ty::Class(sid, _, _)) = t else {
            return None;
        };
        let cands = self.program.struct_def(*sid).methods_named(name);
        match (cands.as_slice(), arg) {
            ([], _) => None,
            ([one], _) | ([one, ..], None) => Some(*one),
            (many, Some(a)) => {
                let at = if needs_context(a) {
                    None
                } else {
                    Some(self.infer(a))
                };
                many.iter()
                    .find(|f| {
                        let p = &self.types.sigs[f.0 as usize].params;
                        match (&at, p.first()) {
                            (Some(at), Some(p)) => at == p || at.widens_to(p),
                            (None, Some(p)) => self.literal_fits(a, p),
                            _ => false,
                        }
                    })
                    .copied()
                    .or(Some(many[0]))
            }
        }
    }

    /// Whether values of `t` compare field by field (derived `compareTo`).
    fn derives_ord(&self, t: &Ty) -> bool {
        match t {
            Ty::Struct(..) | Ty::Enum(..) | Ty::Tuple(_) | Ty::Fixed(..) | Ty::Range(_) => true,
            Ty::Nullable(inner) => self.derives_ord(inner),
            _ => false,
        }
    }

    /// Operators on structs and classes: `operator` methods, `==` through `equals`, and
    /// comparisons through `compareTo` (written or derived). `None`: not a user operator.
    fn user_binary(&mut self, e: &Expr, op: BinOp, l: &Expr, lt: &Ty, r: &Expr) -> Option<Ty> {
        use BinOp::*;
        let user = matches!(lt, Ty::Struct(..) | Ty::Class(..));
        match op {
            Add | Sub | Mul | Div | Rem | Pow | BitAnd | BitOr | BitXor if user => {
                let name = format!("op{}", op.as_str());
                let Some(m) = self.operator_for(lt, &name, Some(r)) else {
                    self.infer(r);
                    self.diags.push(
                        Diagnostic::error(
                            codes::INVALID_OPERANDS,
                            format!("`{lt}` has no `{}` operator", op.as_str()),
                        )
                        .primary(e.span, "not defined for this type")
                        .help(format!(
                            "declare `operator {}(o: …): …` in the type",
                            op.as_str()
                        )),
                    );
                    return Some(Ty::Error);
                };
                self.types.op_calls.insert(e.id, m);
                Some(self.call_fn(e, m, std::slice::from_ref(r)))
            }
            Lt | Le | Gt | Ge if user || self.derives_ord(lt) => {
                let user_cmp = match lt {
                    Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => {
                        self.program.struct_def(*sid).method("compareTo")
                    }
                    _ => None,
                };
                match user_cmp {
                    Some(m) => {
                        self.types.op_calls.insert(e.id, m);
                        self.call_fn(e, m, std::slice::from_ref(r));
                    }
                    None if self.derives_ord(lt) => {
                        self.check(r, &Expect::new(lt.clone()));
                        self.types.derived.insert(e.id, Derived::Compare);
                    }
                    None => {
                        self.infer(r);
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{lt}` can't be ordered"),
                            )
                            .primary(e.span, "no `compareTo`")
                            .help("implement `compareTo(o: …): i32`, or use `@derive(Ord)`"),
                        );
                    }
                }
                let _ = l;
                Some(Ty::Bool)
            }
            Eq | Ne if user => {
                let def_eq = match lt {
                    Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => {
                        self.program.struct_def(*sid).method("equals")
                    }
                    _ => None,
                };
                let m = def_eq?;
                self.types.op_calls.insert(e.id, m);
                self.call_fn(e, m, std::slice::from_ref(r));
                Some(Ty::Bool)
            }
            _ => None,
        }
    }

    /// `x op= value`
    /// `n++` with `n: 1 | 2`: the next number needn't be one of them.
    fn steps_literal(&mut self, e: &Expr, t: &Ty) {
        if matches!(t, Ty::Lits(..)) {
            self.mismatch(e.span, &Expect::new(t.clone()), &base_of_lits(t));
        }
    }

    fn compound(&mut self, e: &Expr, op: BinOp, vt: Ty, value: &Expr) {
        use BinOp::*;
        // Derived from the type's binary operator.
        if matches!(vt, Ty::Struct(..) | Ty::Class(..))
            && !matches!(op, And | Or | Nullish)
            && let Some(m) = self.operator_for(&vt, &format!("op{}", op.as_str()), Some(value))
        {
            self.types.op_calls.insert(e.id, m);
            let r = self.call_fn(e, m, std::slice::from_ref(value));
            if r != vt && !r.is_error() {
                self.mismatch(e.span, &Expect::new(vt), &r);
            }
            return;
        }
        // `n += 1` with `n: 1 | 2`: the sum is any `int`.
        if !matches!(op, And | Or | Nullish) && matches!(vt, Ty::Lits(..)) {
            self.compound(e, op, base_of_lits(&vt), value);
            self.mismatch(e.span, &Expect::new(vt.clone()), &base_of_lits(&vt));
            return;
        }
        match op {
            And | Or => {
                if !matches!(vt, Ty::Bool | Ty::Error) {
                    self.invalid_operand(e.span, &format!("`{}=`", op.as_str()), &vt, "a `bool`");
                }
                self.check(value, &Expect::new(Ty::Bool));
            }
            Shl | Shr | UShr => {
                if !vt.is_int() && !vt.is_error() {
                    self.invalid_operand(e.span, &format!("`{}=`", op.as_str()), &vt, "an integer");
                }
                let rt = self.infer_with(value, Some(&Expect::new(Ty::Int(IntTy::U32))));
                if !rt.is_int() && !rt.is_error() {
                    self.invalid_operand(value.span, "a shift amount", &rt, "an integer");
                }
            }
            Nullish => {
                if !matches!(vt, Ty::Nullable(_) | Ty::Error) {
                    self.invalid_operand(e.span, "`??=`", &vt, "a nullable (`T?`) target");
                }
                self.check(value, &Expect::new(vt.clone()));
            }
            Add if vt.erase() == Ty::Str => {
                // `s += v`: the value's string form.
                let t = self.infer_with(value, Some(&Expect::new(vt.clone())));
                if !is_printable(&t) {
                    self.invalid_operand(value.span, "`+=`", &t, "a value with a string form");
                }
            }
            _ => {
                self.check(value, &Expect::new(vt.clone()));
                let ok = match op {
                    Add => vt.is_numeric() || vt == Ty::Str,
                    BitAnd | BitOr | BitXor => vt.is_int(),
                    _ => vt.is_numeric(),
                };
                if !ok {
                    self.invalid_operand(e.span, &format!("`{}=`", op.as_str()), &vt, "numbers");
                }
            }
        }
    }

    fn if_expr(
        &mut self,
        cond: &Expr,
        then: &Expr,
        else_: Option<&Expr>,
        want: Option<&Expect>,
    ) -> Ty {
        self.check(cond, &Expect::new(Ty::Bool));
        let facts = self.facts(cond);
        let (ft, ff) = (facts.when_true, facts.when_false);
        match else_ {
            Some(els) => match want {
                Some(w) if !matches!(w.ty, Ty::Void) => {
                    self.with_facts(ft, |c| c.check(then, w));
                    self.with_facts(ff, |c| c.check(els, w));
                    w.ty.clone()
                }
                Some(_) => {
                    // A statement: neither branch's value is used.
                    let tt = self.with_facts(ft, |c| c.discarded(then));
                    let et = self.with_facts(ff, |c| c.discarded(els));
                    if tt == Ty::Never && et == Ty::Never {
                        Ty::Never
                    } else {
                        Ty::Void
                    }
                }
                None => {
                    let tt = self.with_facts(ft, |c| c.infer(then));
                    let et = self.with_facts(ff, |c| c.infer(els));
                    self.unify_branches(then, &tt, els, &et)
                }
            },
            None if want.is_some_and(|w| w.ty == Ty::Void) => {
                self.with_facts(ft, |c| c.discarded(then));
                Ty::Void
            }
            None => {
                let inner = match want.map(|w| &w.ty) {
                    Some(Ty::Nullable(t)) => Some(Expect::new((**t).clone())),
                    _ => None,
                };
                let tt = self.with_facts(ft, |c| match &inner {
                    Some(w) => c.check(then, w),
                    None => c.infer(then),
                });
                match tt {
                    Ty::Void | Ty::Never => Ty::Void,
                    t => t.nullable(),
                }
            }
        }
    }

    fn unify_branches(&mut self, then: &Expr, tt: &Ty, els: &Expr, et: &Ty) -> Ty {
        match (tt, et) {
            (Ty::Never, t) | (t, Ty::Never) => t.clone(),
            (a, b) if a == b => a.clone(),
            // `if (c) null else x`: `x`'s type made nullable.
            (Ty::Null, t) | (t, Ty::Null) if !matches!(t, Ty::Void | Ty::Error) => {
                let n = t.clone().nullable();
                for (e, ty) in [(then, tt), (els, et)] {
                    if *ty != n {
                        self.types.coercions.insert(e.id, n.clone());
                    }
                }
                n
            }
            (a, b) if b.widens_to(a) => {
                self.types.coercions.insert(els.id, a.clone());
                a.clone()
            }
            (a, b) if a.widens_to(b) => {
                self.types.coercions.insert(then.id, b.clone());
                b.clone()
            }
            (a, b) if a.is_error() || b.is_error() => Ty::Error,
            (a, b) => {
                let mut d = Diagnostic::error(
                    codes::MISMATCHED_TYPES,
                    "`if` and `else` have different types",
                )
                .secondary(then.span, format!("`{a}`"))
                .secondary(els.span, format!("`{b}`"));
                d.labels[1].primary = true;
                self.diags.push(d);
                Ty::Error
            }
        }
    }

    fn ret(&mut self, e: &Expr, value: Option<&Expr>) {
        if self.func().is_entry {
            if let Some(v) = value {
                self.infer(v);
            }
            return;
        }
        let declared = match &self.ctx().ret {
            Ret::Declared(t, origin) => Some((t.clone(), *origin)),
            Ret::Infer(_) => None,
        };
        match (declared, value) {
            (Some((t, origin)), Some(v)) => {
                self.tail_position = matches!(v.kind, ExprKind::Tailcall(_));
                if t == Ty::Void {
                    self.infer(v);
                } else {
                    self.check(v, &Expect::from(t, origin));
                }
            }
            (Some((t, origin)), None) => {
                if t != Ty::Void && !t.is_error() {
                    let mut d =
                        Diagnostic::error(codes::MISMATCHED_TYPES, "`return` without a value")
                            .primary(e.span, format!("expected a `{t}` value"));
                    if let Some(o) = origin {
                        d = d.secondary(o, "the return type is declared here");
                    }
                    self.diags.push(d);
                }
            }
            (None, v) => {
                let t = match v {
                    Some(v) => self.infer(v),
                    None => Ty::Void,
                };
                if let Ret::Infer(rets) = &mut self.ctx().ret {
                    rets.push((t, v.map_or(e.span, |v| v.span), v.map(|v| v.id)));
                }
            }
        }
    }

    /// Checks a call of the function `id` (a free function or a method; `this` isn't an
    /// argument) and returns its result type.
    /// The constructor of `class` that `args` call: the one taking exactly that many
    /// positional arguments, the only one, else the first whose defaults, rest parameter
    /// and parameter names allow them (`map_args` then checks the details).
    fn pick_ctor(&mut self, e: &Expr, class: StructId, args: &[Expr]) -> Option<FnId> {
        let def = self.program.struct_def(class);
        if def.ctors.len() == 1 {
            // The only one: the argument checks then say what's wrong.
            return Some(def.ctors[0].0);
        }
        let spread = args.iter().any(|a| matches!(a.kind, ExprKind::Spread(_)));
        let named: Vec<&str> = args
            .iter()
            .filter_map(|a| match &a.kind {
                ExprKind::NamedArg { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let positional = args.len() - named.len();
        // The ones whose parameter count, defaults, rest parameter and names allow the
        // arguments (`map_args` then checks the details).
        let fits: Vec<FnId> = def
            .ctors
            .iter()
            .map(|(f, _)| *f)
            .filter(|&id| {
                let f = self.program.func(id);
                let total = f.params.len();
                let fixed = if f.rest { total - 1 } else { total };
                let required = (0..fixed)
                    .filter(|k| f.defaults.get(*k).is_none_or(Option::is_none))
                    .count();
                let names_ok = named
                    .iter()
                    .all(|n| f.params.iter().any(|p| f.local(*p).name == *n));
                names_ok
                    && (f.rest || (!spread && positional <= fixed))
                    && (spread || positional + named.len() >= required)
            })
            .collect();
        match fits.as_slice() {
            [] => None,
            [one] => Some(*one),
            // Several: by the arguments' types, as overloaded functions (#150). Exactly as many
            // parameters as arguments first, as before, but only one whose types fit: else
            // `new TextDecoder("x")` took `(options)` over `(label, options = {})` (#182).
            many => {
                let plain = named.is_empty() && !spread;
                let exact: Vec<FnId> = many
                    .iter()
                    .copied()
                    .filter(|f| self.program.func(*f).params.len() == args.len())
                    .collect();
                if plain && !exact.is_empty() && exact.len() < many.len() {
                    let before = self.diags.len();
                    if let Some(f) = self.pick_overload(e, &exact, args) {
                        return Some(f);
                    }
                    self.diags.truncate(before);
                }
                self.pick_overload(e, many, args)
            }
        }
    }

    fn call_fn(&mut self, e: &Expr, id: FnId, args: &[Expr]) -> Ty {
        let f = self.program.func(id);
        // Parameters typed by their defaults need the callee checked first.
        let untyped = f.params.iter().any(|p| f.local(*p).ty.is_none());
        if untyped && f.ret.is_some() && self.state[id.0 as usize] == FnState::Unchecked {
            self.check_fn(id);
        }
        if f.ret.is_none() {
            match self.state[id.0 as usize] {
                FnState::InProgress => {
                    self.diags.push(
                        Diagnostic::error(
                            codes::RECURSIVE_NEEDS_RETURN_TYPE,
                            format!("recursive function `{}` needs a return type", f.name),
                        )
                        .primary(f.name_span, "add a return type, e.g. `: i64`")
                        .secondary(e.span, "recursive call here")
                        .note("the return type of a recursive function can't be inferred"),
                    );
                    self.types.sigs[id.0 as usize].ret = Ty::Error;
                    self.state[id.0 as usize] = FnState::Done;
                }
                FnState::Unchecked => self.check_fn(id),
                FnState::Done => {}
            }
        }
        let sig = self.types.sigs[id.0 as usize].clone();
        if let Some(slots) = self.map_args(e, id, &sig.params, args, false) {
            self.check_slots(id, &sig.params, args, &slots);
            if self.program.func(id).c_variadic {
                self.c_varargs(e, &slots, args);
            }
            self.types.arg_slots.insert(e.id, slots);
        }
        sig.ret
    }

    /// The arguments a call of a C variadic function passes after its fixed parameters (spec
    /// §12.1): numbers, `bool`, pointers and strings. An unsuffixed integer literal is a
    /// `c_int` when it fits, as in C; passing a pointer needs `unsafe`.
    fn c_varargs(&mut self, e: &Expr, slots: &[Slot], args: &[Expr]) {
        let used: Vec<usize> = slots
            .iter()
            .filter_map(|s| match s {
                Slot::Arg(i) => Some(*i),
                _ => None,
            })
            .collect();
        let extra: Vec<usize> = (0..args.len()).filter(|i| !used.contains(i)).collect();
        for &i in &extra {
            let a = &args[i];
            // (One too big for an `int` is a 64-bit integer, as in C.)
            let t = if matches!(a.kind, ExprKind::Int(v, None) if v <= i32::MAX as u64) {
                self.check(a, &Expect::new(Ty::Int(IntTy::I32)))
            } else {
                self.infer(a)
            };
            let ptr = match &t {
                Ty::Ref(_) => true,
                Ty::Nullable(p) => matches!(**p, Ty::Ref(_)),
                _ => false,
            };
            if ptr {
                self.require_unsafe(a.span, "passing a pointer to a C function");
            }
            let ok = ptr
                || t.is_error()
                || matches!(t.erase(), Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Str);
            if !ok {
                self.diags.push(
                    Diagnostic::error(
                        codes::EXPORT_TYPE,
                        format!("a `{t}` can't be passed to a C variadic function"),
                    )
                    .primary(a.span, format!("has type `{t}`"))
                    .help("C's `...` takes numbers, `bool`, pointers and strings"),
                );
            }
        }
        self.types.c_varargs.insert(e.id, extra);
    }

    /// The expression an argument passes (inside `name: value` and `...value`).
    fn arg_value(a: &Expr) -> &Expr {
        match &a.kind {
            ExprKind::NamedArg { value, .. } | ExprKind::Spread(value) => value,
            _ => a,
        }
    }

    /// Matches a call's arguments to the parameters of `id` (positional, then named; rest
    /// arguments; `...tuple` and `...array` spreads; defaults for the rest). With `quiet`,
    /// only says whether it fits.
    fn map_args(
        &mut self,
        e: &Expr,
        id: FnId,
        params: &[Ty],
        args: &[Expr],
        quiet: bool,
    ) -> Option<Vec<Slot>> {
        let f = self.program.func(id);
        let mark = self.diags.len();
        let n = params.len();
        let fixed = if f.rest { n.saturating_sub(1) } else { n };
        let mut slots: Vec<Option<Slot>> = vec![None; n];
        let mut next = 0;
        let mut rest_args = Vec::new();
        let mut rest_spread = None;
        let mut named_seen = false;
        let names: Vec<&str> = f.params.iter().map(|p| f.local(*p).name.as_str()).collect();
        let fail = |c: &mut Self, span: Span, msg: String, label: &str| {
            c.diags.push(
                Diagnostic::error(codes::WRONG_ARG_COUNT, msg).primary(span, label.to_string()),
            );
        };
        for (i, a) in args.iter().enumerate() {
            match &a.kind {
                ExprKind::NamedArg {
                    name, name_span, ..
                } => {
                    named_seen = true;
                    match names.iter().position(|n| n == name) {
                        Some(k) if slots[k].is_some() => fail(
                            self,
                            *name_span,
                            format!("`{name}` is given twice"),
                            "already given",
                        ),
                        Some(k) => slots[k] = Some(Slot::Arg(i)),
                        None => fail(
                            self,
                            *name_span,
                            format!("`{}` has no parameter `{name}`", f.name),
                            "unknown parameter",
                        ),
                    }
                }
                _ if named_seen => {
                    self.diags.push(
                        Diagnostic::error(
                            codes::POSITIONAL_AFTER_NAMED,
                            "positional argument after a named one",
                        )
                        .primary(a.span, "move it before the named arguments"),
                    );
                }
                ExprKind::Spread(inner) => match self.infer(inner) {
                    Ty::Tuple(ts) => {
                        for k in 0..ts.len() {
                            if next < fixed {
                                slots[next] = Some(Slot::TupleElem(i, k as u32));
                                next += 1;
                            } else {
                                fail(
                                    self,
                                    a.span,
                                    format!(
                                        "`{}` takes {fixed} positional argument{}",
                                        f.name,
                                        if fixed == 1 { "" } else { "s" }
                                    ),
                                    "the tuple has too many elements",
                                );
                                break;
                            }
                        }
                    }
                    Ty::Array(_) if f.rest && next >= fixed && rest_args.is_empty() => {
                        rest_spread = Some(i)
                    }
                    Ty::Error => {}
                    t => fail(
                        self,
                        a.span,
                        format!("can't spread a `{t}` here"),
                        "spread a tuple into parameters, or an array into a rest parameter",
                    ),
                },
                _ if next < fixed => {
                    slots[next] = Some(Slot::Arg(i));
                    next += 1;
                }
                _ if f.rest => rest_args.push(i),
                // C's `...`: checked by `c_varargs`.
                _ if f.c_variadic => {}
                _ => fail(
                    self,
                    e.span,
                    format!(
                        "`{}` takes {n} argument{}, but {} were given",
                        f.name,
                        if n == 1 { "" } else { "s" },
                        args.len()
                    ),
                    "extra argument",
                ),
            }
        }
        if f.rest && n > 0 {
            slots[n - 1] = Some(match rest_spread {
                Some(i) => Slot::RestSpread(i),
                None => Slot::Rest(rest_args),
            });
        }
        #[allow(clippy::needless_range_loop)]
        for k in 0..n {
            if slots[k].is_none() {
                // A `void` parameter may be left out, as in TypeScript (#210): `resolve()` of a
                // `PromiseWithResolvers<void>`. Its value is nothing.
                if f.defaults.get(k).is_some_and(Option::is_some)
                    || params.get(k) == Some(&Ty::Void)
                {
                    slots[k] = Some(Slot::Default);
                } else {
                    let missing = names.get(k).copied().unwrap_or("?").to_string();
                    fail(
                        self,
                        e.span,
                        format!("missing argument `{missing}` for `{}`", f.name),
                        "not enough arguments",
                    );
                }
            }
        }
        if self.diags.len() > mark {
            if quiet {
                self.diags.truncate(mark);
            }
            for a in args {
                if !quiet && !matches!(a.kind, ExprKind::Spread(_)) {
                    self.infer(Self::arg_value(a));
                }
            }
            return None;
        }
        Some(slots.into_iter().map(|s| s.expect("filled")).collect())
    }

    /// Checks the arguments that fill each parameter.
    fn check_slots(&mut self, id: FnId, params: &[Ty], args: &[Expr], slots: &[Slot]) {
        let f = self.program.func(id);
        for (k, slot) in slots.iter().enumerate() {
            let p = &params[k];
            let origin = f.params.get(k).map(|pid| f.local(*pid).span);
            match slot {
                Slot::Arg(i) => {
                    self.check(Self::arg_value(&args[*i]), &Expect::from(p.clone(), origin));
                }
                Slot::Rest(is) => {
                    let elem = match p {
                        Ty::Array(t) => (**t).clone(),
                        _ => Ty::Error,
                    };
                    for i in is {
                        self.check(&args[*i], &Expect::from(elem.clone(), origin));
                    }
                }
                Slot::RestSpread(i) | Slot::TupleElem(i, _) => {
                    let inner = Self::arg_value(&args[*i]);
                    let t = self.types.expr(inner.id).clone();
                    let elem = match (slot, &t) {
                        (Slot::TupleElem(_, k), Ty::Tuple(ts)) => ts[*k as usize].clone(),
                        _ => t,
                    };
                    if elem != *p && !elem.widens_to(p) && !elem.is_error() {
                        self.mismatch(inner.span, &Expect::from(p.clone(), origin), &elem);
                    }
                }
                Slot::Default => {}
            }
        }
    }

    /// Picks the overload a call means: the applicable candidates (by argument count, names
    /// and types), then the most specific (each of its parameter types converts to the
    /// other's). Several equally specific ones are an error.
    fn pick_overload(&mut self, e: &Expr, cands: &[FnId], args: &[Expr]) -> Option<FnId> {
        for c in cands {
            if self.program.func(*c).ret.is_none() && self.state[c.0 as usize] == FnState::Unchecked
            {
                self.check_fn(*c);
            }
        }
        // An `if` with a branch only an expected type can type, and only one candidate taking
        // this many arguments: that one, so its parameter types type the branches
        // (`JSON.stringify<T[]>(if (c) xs else [])`).
        let by_count: Vec<FnId> = cands
            .iter()
            .copied()
            .filter(|c| {
                let params = self.types.sigs[c.0 as usize].params.clone();
                self.map_args(e, *c, &params, args, true).is_some()
            })
            .collect();
        if let [only] = by_count[..]
            && args
                .iter()
                .any(|a| branch_needs_context(Self::arg_value(a)))
        {
            return Some(only);
        }
        // Argument types (literals are flexible: they fit any type that can hold them; so does a
        // closure with untyped parameters, which only an expected type can type).
        let tys: Vec<Option<Ty>> = args
            .iter()
            .map(|a| {
                let v = Self::arg_value(a);
                (!needs_context(v) && !self.untyped_closure(v)).then(|| self.infer(v))
            })
            .collect();
        let mut ok: Vec<(FnId, Vec<Ty>)> = Vec::new();
        // (Candidates that fit but whose bounds the arguments break: used only when none else
        // fits, so the bound's error is the one reported.)
        let mut broken: Vec<(FnId, Vec<Ty>)> = Vec::new();
        let mut exact_ok: Vec<FnId> = Vec::new();
        // A plain untyped lambda first fits only function types that don't return a promise
        // (so `f(x => …)` takes the sync overload of a sync/async pair); if none fits, any (#52).
        for lenient in [false, true] {
            if lenient && !ok.is_empty() {
                break;
            }
            self.lenient_closures = lenient;
            for c in cands {
                let sig = self.types.sigs[c.0 as usize].clone();
                let Some(slots) = self.map_args(e, *c, &sig.params, args, true) else {
                    continue;
                };
                let mut fits = true;
                // (Every untyped closure argument takes as many parameters as its function type:
                // preferred to a candidate where one takes fewer, #361.)
                let mut exact = true;
                let mut used = Vec::new();
                // (The argument types against the declared parameter types: what the
                // candidate's type parameters would be, for its bounds.)
                let mut pairs: Vec<(Ty, Ty)> = Vec::new();
                for (k, slot) in slots.iter().enumerate() {
                    // A rest parameter's arguments: each against its element type (#155).
                    let (indices, p): (Vec<usize>, Ty) = match slot {
                        Slot::Arg(i) => (vec![*i], sig.params[k].clone()),
                        Slot::Rest(is) => (
                            is.clone(),
                            match &sig.params[k] {
                                Ty::Array(t) => (**t).clone(),
                                t => t.clone(),
                            },
                        ),
                        _ => continue,
                    };
                    let p = &p;
                    for i in &indices {
                        used.push(p.clone());
                        // (A closure, or any function value: `f` with `() => void` takes the
                        // overload for `() => void` over one for `(e: Event) => void`.)
                        let given = match (&Self::arg_value(&args[*i]).kind, &tys[*i]) {
                            (ExprKind::Closure(f), _) => Some(self.program.func(*f).params.len()),
                            (_, Some(Ty::Fn(xs, ..))) => Some(xs.len()),
                            _ => None,
                        };
                        if let (Some(n), Ty::Fn(ps, ..)) = (given, p)
                            && n != ps.len()
                        {
                            exact = false;
                        }
                        // (A literal: its default type.)
                        let lit = match &Self::arg_value(&args[*i]).kind {
                            ExprKind::Int(_, None) => Some(Ty::INT),
                            ExprKind::Float(_, None) => Some(Ty::NUMBER),
                            ExprKind::Str(_) => Some(Ty::Str),
                            ExprKind::Bool(_) => Some(Ty::Bool),
                            ExprKind::Null => Some(Ty::Null),
                            _ => None,
                        };
                        if let Some(t) = tys[*i].clone().or(lit) {
                            pairs.push((p.clone(), t));
                        }
                        // A string literal fits a literal type holding it (`"message"`
                        // where `type: "message"` is expected): overloads per event name.
                        let lit_member = matches!(
                            (&Self::arg_value(&args[*i]).kind, p),
                            (ExprKind::Str(v), Ty::Lits(_, vals))
                                if vals.iter().any(|l| matches!(l, LitVal::Str(x) if **x == **v))
                        );
                        let fit = lit_member
                            || match &tys[*i] {
                                Some(t) => {
                                    // (A function taking fewer parameters, the first ones of
                                    // `p`'s: as one taking them all, #88, #361.)
                                    let padded = match (t, p) {
                                        (Ty::Fn(tp, tr, te), Ty::Fn(pp, ..))
                                            if tp.len() < pp.len() && pp.starts_with(tp) =>
                                        {
                                            Some(Ty::Fn(pp.clone(), tr.clone(), te.clone()))
                                        }
                                        _ => None,
                                    };
                                    let t = padded.as_ref().unwrap_or(t);
                                    t == p
                                || t.widens_to(p)
                                || self.upcasts(t, p)
                                || self.fits_union(t, p)
                                || (p.has_any_params()
                                    && shape_fits(p, t)
                                    && self.may_implement(t, p))
                                || *p == Ty::Unknown
                                || t.is_error()
                                // A closure checked against a `void` function type drops
                                // its value (`() => f(x)` where `() => void` is expected).
                                || matches!((&Self::arg_value(&args[*i]).kind, t, p),
                                    (ExprKind::Closure(_), Ty::Fn(p1, _, t1), Ty::Fn(p2, r2, _))
                                        if p1 == p2 && **r2 == Ty::Void
                                            && self.upcasts(&Ty::Fn(p1.clone(), Box::new(Ty::Void), t1.clone()), p))
                                }
                                None => self.literal_fits(Self::arg_value(&args[*i]), p),
                            };
                        fits &= fit;
                    }
                }
                if fits {
                    // A candidate whose bounds these arguments break doesn't fit when another
                    // does (`expect<T extends object>` for a `string?`, #70).
                    let gens = &self.program.func(*c).generics;
                    let mut subst: Vec<Option<Ty>> = vec![None; gens.len()];
                    for (p, t) in &pairs {
                        self.unify(c.0, p, t, &mut subst);
                    }
                    let bounds_ok = gens.iter().zip(&subst).all(|(g, t)| match t {
                        Some(t) => g.bounds.iter().all(|b| self.satisfies(t, b)),
                        None => true,
                    });
                    if bounds_ok {
                        ok.push((*c, used));
                        if exact {
                            exact_ok.push(*c);
                        }
                    } else {
                        broken.push((*c, used));
                    }
                }
            }
        }
        self.lenient_closures = false;
        if ok.is_empty() {
            ok = broken;
        } else if !exact_ok.is_empty() {
            ok.retain(|(c, _)| exact_ok.contains(c));
        }
        // A literal argument prefers its own type (`3` → `int` over `number`).
        // (`-3` and `-(-3)` too: a negated literal.)
        fn num_lit(e: &Expr) -> Option<Ty> {
            match &e.kind {
                ExprKind::Int(_, None) => Some(Ty::INT),
                ExprKind::Float(_, None) => Some(Ty::NUMBER),
                ExprKind::Unary(UnOp::Neg, inner) => num_lit(inner),
                _ => None,
            }
        }
        let lit_ty: Vec<Option<Ty>> = args.iter().map(|a| num_lit(Self::arg_value(a))).collect();
        // (An untyped closure argument doesn't rank overloads: only the chosen one types it.)
        let untyped: Vec<bool> = args
            .iter()
            .map(|a| self.untyped_closure(Self::arg_value(a)))
            .collect();
        let more_specific = |a: &[Ty], b: &[Ty]| {
            a.iter().zip(b).enumerate().all(|(i, (x, y))| {
                // (An argument of a type parameter's type, or `never`: a class parameter isn't
                // more specific than a type parameter for it, #386.)
                if matches!(tys.get(i), Some(Some(Ty::Param(..) | Ty::Never)))
                    && matches!(x, Ty::Class(..))
                    && matches!(y, Ty::Param(..))
                {
                    return false;
                }
                // (A subclass over its base, a class over its interface, a union's member over
                // the union, anything over `unknown`.)
                let converts = !x.has_any_params()
                    && !y.has_any_params()
                    && !matches!(x, Ty::Fn(..))
                    && (*y == Ty::Unknown || self.upcasts(x, y) || self.fits_union(x, y));
                at_least_as_specific(x, y)
                    || converts
                    // (Neutral only between function types returning the same: what's left to
                    // rank is their parameters, which only the closure's checking decides.)
                    || (untyped.get(i).copied().unwrap_or(false)
                        && matches!((x, y), (Ty::Fn(_, rx, _), Ty::Fn(_, ry, _)) if rx == ry))
                    // A literal type is more specific than its base (`"message"` over `string`).
                    || matches!(x, Ty::Lits(base, _) if **base == *y)
                    || lit_ty
                        .get(i)
                        .cloned()
                        .flatten()
                        .is_some_and(|l| *x == l && *y != l)
                    // An integer argument prefers an integer parameter to a float one
                    // (`expect(n)` with an `i32` takes `expect(int)`, not `expect(number)`).
                    || (matches!(tys.get(i), Some(Some(t)) if is_integer(t))
                        && is_integer(x)
                        && matches!(y, Ty::Float(_)))
                    // An argument of a type parameter's type (or `never`) prefers a parameter that
                    // is one (`__hold(v: T)`, not `__hold(p: Promise<T, E>)`, #386).
                    || (matches!(tys.get(i), Some(Some(Ty::Param(..) | Ty::Never)))
                        && matches!(x, Ty::Param(..))
                        && matches!(y, Ty::Class(..)))
                    // A function returning a promise prefers a parameter whose function returns
                    // one (`then(f)`'s flattening overload, #386).
                    || (matches!(tys.get(i), Some(Some(Ty::Fn(_, ra, _))) if self.is_promise(ra))
                        && matches!((x, y), (Ty::Fn(px, rx, _), Ty::Fn(py, ry, _))
                            if px == py && self.is_promise(rx) && !self.is_promise(ry)))
                    // ... and one known not to, the plain overload.
                    || (matches!(tys.get(i), Some(Some(Ty::Fn(_, ra, _))) if !self.is_promise(ra))
                        && matches!((x, y), (Ty::Fn(px, rx, _), Ty::Fn(py, ry, _))
                            if px == py && !self.is_promise(rx) && self.is_promise(ry)))
                    // A function returning something prefers a parameter that keeps its result
                    // to one that drops it (`test(name, async () => …)` takes the overload for
                    // `() => Promise<void>`, not `() => void`, #70).
                    || (matches!(tys.get(i), Some(Some(Ty::Fn(_, ra, _))) if **ra != Ty::Void)
                        && matches!((x, y), (Ty::Fn(_, rx, _), Ty::Fn(_, ry, _))
                            if **ry == Ty::Void && **rx != Ty::Void))
            })
        };
        let mut best: Vec<&(FnId, Vec<Ty>)> = ok
            .iter()
            .filter(|(f, a)| ok.iter().all(|(g, b)| f == g || more_specific(a, b)))
            .collect();
        // Equally specific: the one whose type parameters say more (bounds) wins
        // (`expect<T extends object>` over `expect<T>` for a class object; the user's decision
        // for #70).
        if best.len() > 1 {
            let bounded = |f: FnId| {
                self.program
                    .func(f)
                    .generics
                    .iter()
                    .filter(|g| !g.bounds.is_empty())
                    .count()
            };
            let most = best.iter().map(|(f, _)| bounded(*f)).max().unwrap_or(0);
            let tight: Vec<&(FnId, Vec<Ty>)> = best
                .iter()
                .copied()
                .filter(|(f, _)| bounded(*f) == most)
                .collect();
            if tight.len() == 1 {
                best = tight;
            }
        }
        match (best.as_slice(), ok.len()) {
            ([one], _) => Some(one.0),
            (_, 0) => {
                let name = self.program.func(cands[0]).name.clone();
                self.diags.push(
                    Diagnostic::error(
                        codes::NO_OVERLOAD,
                        format!("no overload of `{name}` takes these arguments"),
                    )
                    .primary(e.span, "no matching overload"),
                );
                None
            }
            _ => {
                let name = self.program.func(cands[0]).name.clone();
                let mut d = Diagnostic::error(
                    codes::AMBIGUOUS_OVERLOAD,
                    format!("ambiguous call of `{name}`"),
                )
                .primary(e.span, "several overloads fit equally well");
                for (f, _) in &ok {
                    d = d.secondary(self.program.func(*f).name_span, "this one fits");
                }
                self.diags.push(d);
                None
            }
        }
    }

    /// Whether an untyped literal (or `[]`, `null`, `{…}`) could be a `t`.
    fn literal_fits(&self, e: &Expr, t: &Ty) -> bool {
        // A union (`int | string`), or a nullable one: a literal fitting one of its members.
        match t {
            Ty::Union(_, ms) => return ms.iter().any(|m| self.literal_fits(e, m)),
            Ty::Nullable(inner) if matches!(&**inner, Ty::Union(..)) => {
                return matches!(e.kind, ExprKind::Null) || self.literal_fits(e, inner);
            }
            _ => {}
        }
        match (&e.kind, t.erase()) {
            (_, Ty::Error) => true,
            // Anything goes into an `unknown` (`it.next(5)`, #387).
            (_, Ty::Unknown) => true,
            (ExprKind::Int(v, _), Ty::Int(it)) => it.contains(*v as i128),
            (ExprKind::Int(..) | ExprKind::Float(..), Ty::Float(_)) => true,
            (ExprKind::Unary(UnOp::Neg, inner), _) => self.literal_fits(inner, t),
            (ExprKind::Null, Ty::Nullable(_)) => true,
            (ExprKind::Array(xs), Ty::Array(_)) if xs.is_empty() => true,
            // Rows that can only be tuples: an array or `Iterable` of tuples that long (#377).
            (ExprKind::Array(_), Ty::Array(el)) if tuple_rows(e).is_some() => {
                matches!(&*el, Ty::Tuple(ts) if Some(ts.len()) == tuple_rows(e))
            }
            (ExprKind::Array(_), Ty::Iface(i, _, args))
                if tuple_rows(e).is_some() && Some(i) == self.program.iterable_iface =>
            {
                matches!(args.first(), Some(Ty::Tuple(ts)) if Some(ts.len()) == tuple_rows(e))
            }
            // An object literal fits a struct whose fields it names, giving each required one,
            // with a literal-typed field's value among its literals (`type: "bytes"`): that
            // picks between overloads taking different structs (#63).
            (
                ExprKind::Object {
                    ty: None, fields, ..
                },
                Ty::Struct(sid, _, _),
            ) => self.object_fits_struct(fields, sid),
            (ExprKind::Object { .. }, Ty::Struct(..) | Ty::Enum(..)) => true,
            // (Not one mixing literal kinds, `{ name: "Ada", age: 36 }`: no map holds that; it's
            // an anonymous object, #378.)
            (
                ExprKind::Object {
                    ty: None, fields, ..
                },
                Ty::Class(sid, _, _),
            ) => self.is_core_map(&sid) && !mixes_literal_kinds(fields.iter().map(|f| &f.value)),
            (_, Ty::Param(..)) => true,
            // `(a, b) => …` fits a function type taking as many parameters or more, as in
            // TypeScript (#361); an async one only a function type returning a promise (#52).
            (ExprKind::Closure(f), Ty::Fn(ps, r, _)) => {
                let is_async = self.program.async_closures.contains(f);
                self.program.func(*f).params.len() <= ps.len()
                    && if is_async {
                        self.is_promise(&r)
                    } else {
                        self.lenient_closures || !self.is_promise(&r)
                    }
            }
            _ => false,
        }
    }

    /// Whether the fields of an object literal fit struct `sid` (see `literal_fits`).
    fn object_fits_struct(&self, fields: &[FieldInit], sid: StructId) -> bool {
        if fields.iter().any(|f| !matches!(f.key, InitKey::Name)) {
            return true;
        }
        let def = self.program.struct_def(sid);
        for f in fields {
            let Some(d) = def.fields.iter().find(|d| d.name == f.name) else {
                return false;
            };
            if let (ExprKind::Str(v), Ty::Lits(_, vals)) = (&f.value.kind, &d.ty)
                && !vals
                    .iter()
                    .any(|l| matches!(l, LitVal::Str(x) if **x == **v))
            {
                return false;
            }
        }
        def.fields
            .iter()
            .all(|d| d.preassigned || fields.iter().any(|f| f.name == d.name))
    }

    /// Whether a `t` goes into the union `p` (or a nullable one) as one of its members, as
    /// `coerce` puts it there.
    fn fits_union(&self, t: &Ty, p: &Ty) -> bool {
        if self.union_widens(t, p) {
            return true;
        }
        match p {
            Ty::Union(_, ms) => self.union_member(t, ms).is_some(),
            Ty::Nullable(inner) => match &**inner {
                Ty::Union(_, ms) => *t == Ty::Null || self.union_member(t, ms).is_some(),
                _ => false,
            },
            _ => false,
        }
    }

    /// A named function `id` used as a value: its function type.
    fn fn_value(&mut self, e: &Expr, id: FnId) -> Ty {
        // A named function used as a value. An `unsafe function`'s value could be
        // called anywhere, so taking it needs `unsafe` too (#4).
        if self.program.func(id).is_unsafe {
            self.require_unsafe(e.span, "using an `unsafe function` as a value");
        }
        // A function value has a fixed parameter list: a call through it couldn't pass
        // C's `...` arguments (spec §12.1).
        if self.program.func(id).c_variadic {
            self.diags.push(
                Diagnostic::error(
                    codes::EXPORT_TYPE,
                    format!(
                        "the C variadic function `{}` can't be used as a value",
                        self.program.func(id).name
                    ),
                )
                .primary(e.span, "used as a value here")
                .help("call it directly, or wrap the call in a pikoc function"),
            );
        }
        let g = self.program.func(id);
        if (g.ret.is_none() || g.infer_throws) && self.state[id.0 as usize] == FnState::Unchecked {
            self.check_fn(id);
        }
        let sig = self.types.sigs[id.0 as usize].clone();
        let ts = self.types.fn_throws[id.0 as usize].clone();
        Ty::Fn(sig.params.into(), Box::new(sig.ret), ts.into())
    }

    /// An overloaded function used as a value: the overload whose parameter types are the
    /// expected function type's (#151).
    fn overload_value(&mut self, e: &Expr, cands: &[FnId], want: Option<&Expect>) -> Ty {
        let wanted = want.and_then(|w| match &w.ty {
            Ty::Fn(ps, _, _) => Some(ps.clone()),
            Ty::Nullable(inner) => match &**inner {
                Ty::Fn(ps, _, _) => Some(ps.clone()),
                _ => None,
            },
            _ => None,
        });
        let name = self.program.func(cands[0]).name.clone();
        let Some(ps) = wanted else {
            self.diags.push(
                Diagnostic::error(
                    codes::AMBIGUOUS_OVERLOAD,
                    format!("which overload of `{name}` is meant isn't known"),
                )
                .primary(e.span, "an overloaded function used as a value")
                .help("give it a function type: `const f: (x: int) => int = …`"),
            );
            return Ty::Error;
        };
        for c in cands {
            if self.program.func(*c).ret.is_none() && self.state[c.0 as usize] == FnState::Unchecked
            {
                self.check_fn(*c);
            }
        }
        let fits: Vec<FnId> = cands
            .iter()
            .copied()
            .filter(|c| {
                self.program.func(*c).generics.is_empty()
                    && *self.types.sigs[c.0 as usize].params == *ps
            })
            .collect();
        match fits.as_slice() {
            [one] => {
                self.types.overloads.insert(e.id, *one);
                self.fn_value(e, *one)
            }
            _ => {
                let shown: Vec<String> = ps.iter().map(|t| t.to_string()).collect();
                self.diags.push(
                    Diagnostic::error(
                        codes::NO_OVERLOAD,
                        format!("no overload of `{name}` takes ({})", shown.join(", ")),
                    )
                    .primary(e.span, "the expected function type's parameters"),
                );
                Ty::Error
            }
        }
    }

    fn is_promise(&self, t: &Ty) -> bool {
        matches!(t, Ty::Class(sid, ..) if self.program.struct_def(*sid).name == "Promise" && self.program.prelude_files.contains(&self.program.struct_def(*sid).name_span.file))
    }

    /// A closure with a parameter whose type isn't written (`(a, b) => …`).
    fn untyped_closure(&self, e: &Expr) -> bool {
        let ExprKind::Closure(f) = &e.kind else {
            return false;
        };
        // (An async lambda's result type comes from the overload, so it needs one too.)
        let func = self.program.func(*f);
        func.params.iter().any(|p| func.local(*p).ty.is_none())
            || self.program.async_closures.contains(f) && func.ret.is_none()
    }

    fn call(&mut self, e: &Expr, callee: &Expr, args: &[Expr]) -> Ty {
        match &callee.kind {
            ExprKind::Fn(id) => {
                self.set(callee, Ty::Void);
                if self.program.func(*id).is_unsafe {
                    self.require_unsafe(e.span, "calling an `unsafe function`");
                }
                self.call_fn(e, *id, args)
            }
            ExprKind::Builtin(b) => {
                self.set(callee, Ty::Void);
                self.builtin(e, *b, args)
            }
            ExprKind::Member {
                object,
                name,
                name_span,
            } => {
                let explicit = std::mem::take(&mut self.method_type_args);
                let t = self.infer(object);
                let imm = self.through_immutable(object);
                let t = t.strip_immutable();
                self.set(callee, Ty::Void);
                if imm {
                    let readonly = match &t {
                        Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => {
                            let def = self.program.struct_def(*sid);
                            def.method(name).is_none() || def.readonly_methods.contains(name)
                        }
                        Ty::Array(_) => !matches!(name.as_str(), "push" | "pop"),
                        _ => true,
                    };
                    if !readonly {
                        self.immutable_mutation(
                            *name_span,
                            &format!("call `{name}` (not `readonly`)"),
                        );
                    }
                }
                if let (Ty::Array(elem), "push") = (&t, name.as_str())
                    && !self.arenas.is_empty()
                    && self.holds_refs(elem)
                    && root_var(object).is_some_and(|v| self.outside_arena(v))
                {
                    self.arena_escape(
                        e.span,
                        "a reference is pushed onto an array outside the block",
                    );
                }
                if let Some(r) = self.enum_method_call(e, object, &t, name, args) {
                    return r;
                }
                if let Some(r) = self.builtin_method(e, &t, name, *name_span, args) {
                    return r;
                }
                if let Some(r) = self.extension_call(e, object, &t, name, args) {
                    return r;
                }
                // `"a".compareTo("b")`, `(1).equals(2)`: the built-in protocols' methods on the
                // primitives that meet them (#10), lowered as for a type parameter.
                if let Some(r) = self.primitive_protocol(e, &t, name, args) {
                    return r;
                }
                if let Some(r) = self.int_arith(e, &t, name, args) {
                    return r;
                }
                if let Ty::Param(..) = t {
                    if let Some(r) = self.param_method(e, &t, name, *name_span, args) {
                        return r;
                    }
                    for a in args {
                        self.infer(a);
                    }
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("`{t}` has no method `{name}`"),
                        )
                        .primary(*name_span, "not provided by its bounds")
                        .help(format!("add a bound: `{t} extends …`")),
                    );
                    return Ty::Error;
                }
                // A default method of an interface the class or struct implements, called on
                // the class's type (#429): through the interface, as `(x as Iface).m()` would.
                let t = match self.default_method_iface(&t, name) {
                    Some(it) => {
                        self.types.coercions.insert(object.id, it.clone());
                        it
                    }
                    None => t,
                };
                if let Ty::Iface(sid, _, _) = &t {
                    let def = self.program.struct_def(*sid);
                    // Overloads: the one the arguments fit, at its own position (#153).
                    let overloads = def.methods_named(name);
                    let picked = if overloads.len() > 1 {
                        match self.pick_overload(e, &overloads, args) {
                            Some(m) => Some(m),
                            None => return Ty::Error,
                        }
                    } else {
                        def.method(name)
                    };
                    if let Some(m) = picked
                        && let Some(slot) = def.methods.iter().position(|(_, f)| *f == m)
                    {
                        self.types.iface_calls.insert(e.id, slot as u32);
                        self.types.methods.insert(e.id, m);
                        if let Some((owner, recv)) =
                            self.program.method_subst(*sid, t.type_args(), m)
                        {
                            // A generic interface's method, seen through the receiver's type
                            // arguments (#51).
                            let (ret, _) = self.call_inferring(
                                e,
                                m,
                                &args.iter().collect::<Vec<_>>(),
                                &explicit,
                                m.0,
                                &[],
                                Some((owner, &recv)),
                            );
                            return ret;
                        }
                        return self.call_fn(e, m, args);
                    }
                }
                if let Ty::Struct(sid, sname, _)
                | Ty::Class(sid, sname, _)
                | Ty::Iface(sid, sname, _) = &t
                {
                    let def = self.program.struct_def(*sid);
                    // Overloaded methods: the one the arguments fit (spec §5.4).
                    let overloads = def.methods_named(name);
                    let picked = if overloads.len() > 1 {
                        match self.pick_overload(e, &overloads, args) {
                            Some(m) => Some(m),
                            None => return Ty::Error,
                        }
                    } else {
                        def.method(name)
                    };
                    if let Some(m) = picked {
                        self.check_access(*sid, name, *name_span);
                        self.types.methods.insert(e.id, m);
                        if let Some(slot) = def.slot_of(m) {
                            self.types.virtual_calls.insert(e.id, slot);
                        }
                        let own = self.program.func(m).generics.clone();
                        // An inherited method of a generic base sees the base's arguments as
                        // this receiver gives them (#51).
                        let decl = self.program.func(m).owner.filter(|o| {
                            *o != *sid && !self.program.struct_def(*o).generics.is_empty()
                        });
                        if !def.generics.is_empty() || !own.is_empty() || decl.is_some() {
                            // Seen through the receiver's type arguments, then inferring the
                            // method's own.
                            let (owner, recv) = match decl {
                                Some(o) => (
                                    Ty::type_owner(o),
                                    self.program
                                        .base_args_of(*sid, o)
                                        .unwrap_or_default()
                                        .iter()
                                        .map(|a| a.subst(Ty::type_owner(*sid), t.type_args()))
                                        .collect::<Vec<Ty>>(),
                                ),
                                None => (Ty::type_owner(*sid), t.type_args().to_vec()),
                            };
                            let (ret, targs) = self.call_inferring(
                                e,
                                m,
                                &args.iter().collect::<Vec<_>>(),
                                &explicit,
                                m.0,
                                &own,
                                Some((owner, &recv)),
                            );
                            self.types.recv_args.insert(e.id, recv);
                            self.types.instances.insert(e.id, targs);
                            return ret;
                        }
                        if !explicit.is_empty() {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_ARG_COUNT,
                                    "type arguments for a method that isn't generic",
                                )
                                .primary(*name_span, "takes no type arguments"),
                            );
                        }
                        return self.call_fn(e, m, args);
                    }
                    if name == "toString" && matches!(t, Ty::Class(..)) && args.is_empty() {
                        // The default string form.
                        return Ty::Str;
                    }
                    if def.field(name).is_some() {
                        // A field holding a function: `obj.onClick(x)` calls its value (#331).
                        let ft = self.infer(callee);
                        if let Some(r) = self.call_fn_value(e, &ft.strip_immutable(), args) {
                            return r;
                        }
                        self.set(callee, Ty::Void);
                    }
                    let what = if def.field(name).is_some() {
                        "is a field, not a method"
                    } else {
                        "isn't declared"
                    };
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNKNOWN_MEMBER,
                            format!("`{sname}` has no method `{name}`"),
                        )
                        .primary(*name_span, format!("`{name}` {what}")),
                    );
                    for a in args {
                        self.infer(a);
                    }
                    return Ty::Error;
                }
                // `x.toString()` on primitives.
                if name == "toString" && is_printable(&t) {
                    if !args.is_empty() {
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                "`toString` takes no arguments",
                            )
                            .primary(e.span, "wrong number of arguments"),
                        );
                    }
                    return Ty::Str;
                }
                for a in args {
                    self.infer(a);
                }
                if !t.is_error() {
                    let mut d = Diagnostic::error(
                        codes::UNKNOWN_MEMBER,
                        format!("`{t}` has no method `{name}`"),
                    )
                    .primary(*name_span, "unknown member");
                    if let Some(help) = self.check_first(object, &t, name) {
                        d = d.help(help);
                    }
                    self.diags.push(d);
                }
                Ty::Error
            }
            _ => {
                let t = self.infer(callee);
                // A C function pointer (`ptr<extern "C" (…) => R>`, spec §12.1): called inside
                // `unsafe`, with C's argument rules.
                if let Ty::Ref(inner) = &t
                    && let Ty::Fn(ps, r, _) = &**inner
                {
                    self.require_unsafe(e.span, "calling a C function pointer");
                    if ps.iter().chain([&**r]).any(|t| matches!(t, Ty::Struct(..))) {
                        self.diags.push(
                            Diagnostic::error(
                                codes::EXPORT_TYPE,
                                format!(
                                    "a C function pointer can't pass `{inner}`'s structs by value"
                                ),
                            )
                            .primary(e.span, "called here")
                            .help("declare it with `ptr<T>` parameters and results"),
                        );
                    }
                    if args.len() != ps.len() {
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                format!(
                                    "this C function takes {} argument{}, but {} were given",
                                    ps.len(),
                                    if ps.len() == 1 { "" } else { "s" },
                                    args.len()
                                ),
                            )
                            .primary(e.span, "wrong number of arguments"),
                        );
                        for a in args {
                            self.infer(a);
                        }
                        return (**r).clone();
                    }
                    for (a, p) in args.iter().zip(ps.iter()) {
                        self.check(a, &Expect::new(p.clone()));
                    }
                    return (**r).clone();
                }
                if let Some(r) = self.call_fn_value(e, &t, args) {
                    return r;
                }
                for a in args {
                    self.infer(a);
                }
                if !t.is_error() {
                    self.diags.push(
                        Diagnostic::error(codes::NOT_CALLABLE, format!("`{t}` isn't a function"))
                            .primary(callee.span, "called here"),
                    );
                }
                Ty::Error
            }
        }
    }

    /// A call of a function value of type `t` (a local, a field, any expression); `None` if
    /// `t` isn't a function type. Trailing `void` parameters may be left out (as in TS:
    /// `resolve()` for a `Promise<void>`).
    fn call_fn_value(&mut self, e: &Expr, t: &Ty, args: &[Expr]) -> Option<Ty> {
        let Ty::Fn(ps, r, _) = t else {
            return None;
        };
        let given_ok =
            args.len() < ps.len() && ps[args.len()..].iter().all(|p| matches!(p, Ty::Void));
        if args.len() != ps.len() && !given_ok {
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!(
                        "this function takes {} argument{}, but {} were given",
                        ps.len(),
                        if ps.len() == 1 { "" } else { "s" },
                        args.len()
                    ),
                )
                .primary(e.span, "wrong number of arguments"),
            );
            for a in args {
                self.infer(a);
            }
            return Some((**r).clone());
        }
        for (a, p) in args.iter().zip(ps.iter()) {
            self.check(a, &Expect::new(p.clone()));
        }
        Some((**r).clone())
    }

    /// Methods of built-in types (`xs.push(v)`, `r.step(n)`); `None` if `name` isn't one.
    fn builtin_method(
        &mut self,
        e: &Expr,
        t: &Ty,
        name: &str,
        name_span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        let _ = name_span;
        // Derived protocols (unless the type writes its own).
        let own = match t {
            Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => {
                self.program.struct_def(*sid).method(name).is_some()
            }
            _ => false,
        };
        // (Classes write theirs, or get them from `@derive`.)
        let derives = matches!(
            t,
            Ty::Struct(..) | Ty::Enum(..) | Ty::Tuple(_) | Ty::Fixed(..)
        );
        let derived = match name {
            "equals" if !own && derives => Some((Derived::Equals, Ty::Bool, 1)),
            "compareTo" if !own && derives => Some((Derived::Compare, Ty::Int(IntTy::I32), 1)),
            "hashCode" if !own && derives => Some((Derived::Hash, Ty::Int(IntTy::U64), 0)),
            _ => None,
        };
        if let Some((d, ret, n)) = derived {
            if args.len() != n {
                self.diags.push(
                    Diagnostic::error(
                        codes::WRONG_ARG_COUNT,
                        format!(
                            "`{name}` takes {n} argument{}",
                            if n == 1 { "" } else { "s" }
                        ),
                    )
                    .primary(e.span, "wrong number of arguments"),
                );
            }
            for a in args {
                self.check(a, &Expect::new(t.clone()));
            }
            self.types.derived.insert(e.id, d);
            return Some(ret);
        }
        let (arity_ok, expected, ret) = match (t, name) {
            (Ty::Ref(elem), "read" | "write") if **elem == Ty::Void => {
                // `void *` has no pointee to access: convert it first (spec §12.1).
                for a in args {
                    self.infer(a);
                }
                self.invalid_operand(
                    e.span,
                    &format!("`.{name}()`"),
                    t,
                    "a pointer to a type (convert it with `as ptr<T>`)",
                );
                return Some(Ty::Error);
            }
            (Ty::Ref(elem), "read") => {
                self.require_unsafe(e.span, "reading through a pointer");
                for a in args {
                    self.infer(a);
                }
                (args.is_empty(), "no arguments", (**elem).clone())
            }
            (Ty::Ref(elem), "write") => {
                self.require_unsafe(e.span, "writing through a pointer");
                let want = Expect::new((**elem).clone());
                for a in args {
                    self.check(a, &want);
                }
                (args.len() == 1, "1 argument", Ty::Void)
            }
            (Ty::Array(elem), "push") => {
                let want = Expect::new((**elem).clone());
                for a in args {
                    self.check(a, &want);
                }
                (!args.is_empty(), "at least 1 argument", Ty::Void)
            }
            (Ty::Array(elem), "pop") => {
                for a in args {
                    self.infer(a);
                }
                (args.is_empty(), "no arguments", (**elem).clone().nullable())
            }
            (Ty::Str, "slice") => {
                for a in args {
                    self.check(a, &Expect::new(Ty::INT));
                }
                (matches!(args.len(), 1 | 2), "1 or 2 arguments", Ty::Str)
            }
            (Ty::Range(it), "step") => {
                let want = Expect::new(Ty::Int(*it));
                for a in args {
                    self.check(a, &want);
                }
                (args.len() == 1, "1 argument", Ty::Range(*it))
            }
            _ => return None,
        };
        if !arity_ok {
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!("`{name}` takes {expected}, but {} were given", args.len()),
                )
                .primary(e.span, "wrong number of arguments"),
            );
        }
        Some(ret)
    }

    /// The class whose method or constructor is being checked.
    fn cur_class(&self) -> Option<StructId> {
        let id = self.stack.last()?.id;
        let f = self.program.func(id);
        f.this.map(|t| t.1).or(f.owner)
    }

    /// Whether `a<xs>` implements the generic interface `i` with the arguments `ys` (#51):
    /// `class C implements Box<int>` is a `Box<int>`, not a `Box<string>`.
    fn iface_args_fit(&self, a: StructId, xs: &[Ty], i: StructId, ys: &[Ty]) -> bool {
        if ys.is_empty() {
            return true;
        }
        match self.program.iface_args(a, i) {
            Some(args) => {
                let args: Vec<Ty> = args
                    .iter()
                    .map(|t| t.subst(Ty::type_owner(a), xs))
                    .collect();
                args.len() == ys.len() && args.iter().zip(ys).all(|(x, y)| x == y)
            }
            None => false,
        }
    }

    /// The element type of a value with an `iterator(): Iterator<T>` method (recording the
    /// method for lowering).
    fn iterable_elem(&mut self, iter: &Expr, t: &Ty) -> Option<Ty> {
        let (sid, args) = match t {
            // (An interface too, `Iterable<T>`: its `iterator()` is called through the
            // interface.)
            Ty::Class(s, _, a) | Ty::Struct(s, _, a) | Ty::Iface(s, _, a) => (*s, a.clone()),
            _ => return None,
        };
        let m = self.program.struct_def(sid).method("iterator")?;
        if !self.program.func(m).params.is_empty() {
            return None;
        }
        if self.program.func(m).ret.is_none() {
            self.check_fn(m);
        }
        let ret = self.types.sigs[m.0 as usize]
            .ret
            .subst(Ty::type_owner(sid), &args);
        match ret {
            Ty::Class(i, _, a) if Some(i) == self.program.iterator_class => {
                self.types.iterables.insert(iter.id, m);
                a.first().cloned()
            }
            _ => None,
        }
    }

    /// `v.m(args)` on an enum value: its method `m(v, args)` (#51), the overload whose parameter
    /// count fits, as for extensions.
    fn enum_method_call(
        &mut self,
        e: &Expr,
        object: &Expr,
        t: &Ty,
        name: &str,
        args: &[Expr],
    ) -> Option<Ty> {
        let eid = match t {
            Ty::Enum(eid, ..) | Ty::Variant(eid, ..) => *eid,
            _ => return None,
        };
        let ids: Vec<FnId> = self
            .program
            .enum_def(eid)
            .methods
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, f)| *f)
            .collect();
        let first = *ids.first()?;
        let id = if ids.len() > 1 {
            // Overloads: by the arguments, the receiver being the first (spec §5.4).
            let mut all = vec![object.clone()];
            all.extend(args.iter().cloned());
            self.pick_overload(e, &ids, &all)?
        } else {
            first
        };
        let mut all: Vec<&Expr> = vec![object];
        all.extend(args.iter());
        let generics = self.program.func(id).generics.clone();
        self.reuse = Some(object.id);
        let (ret, targs) = self.call_inferring(e, id, &all, &[], id.0, &generics, None);
        self.reuse = None;
        if !generics.is_empty() {
            self.types.instances.insert(e.id, targs);
        }
        self.types.extensions.insert(e.id, id);
        Some(ret)
    }

    /// Whether `t` can be a `p` that's a generic interface (`Iterable<T>`): a struct, class or
    /// enum that implements it (directly or through a base or another interface), an array or
    /// string for `Iterable`; anything else is left to the full check. Overload picking uses it,
    /// so `from(items: Iterable<T>, …)` doesn't fit a struct that isn't one.
    fn may_implement(&self, t: &Ty, p: &Ty) -> bool {
        let Ty::Iface(want, _, _) = p else {
            return true;
        };
        let start: Vec<StructId> = match t {
            Ty::Struct(sid, ..) | Ty::Class(sid, ..) => {
                let mut out = Vec::new();
                let mut cur = Some(*sid);
                while let Some(c) = cur {
                    let d = self.program.struct_def(c);
                    out.extend(d.implements.iter().copied());
                    cur = d.base;
                }
                out
            }
            Ty::Enum(eid, ..) => self
                .program
                .enum_def(*eid)
                .implements
                .iter()
                .map(|(i, _)| *i)
                .collect(),
            Ty::Array(_) | Ty::Str => return Some(*want) == self.program.iterable_iface,
            _ => return true,
        };
        let mut todo = start;
        let mut seen = std::collections::HashSet::new();
        while let Some(i) = todo.pop() {
            if i == *want {
                return true;
            }
            if seen.insert(i) {
                todo.extend(self.program.struct_def(i).implements.iter().copied());
            }
        }
        false
    }

    /// The interface (as `t` sees it) whose default method `name` a class or struct `t` gets
    /// because neither it nor a base class declares one (#429).
    fn default_method_iface(&self, t: &Ty, name: &str) -> Option<Ty> {
        let (Ty::Class(sid, _, args) | Ty::Struct(sid, _, args)) = t else {
            return None;
        };
        let def = self.program.struct_def(*sid);
        if def.method(name).is_some() || def.field(name).is_some() {
            return None;
        }
        // The interfaces of the type and its bases, with their arguments in `t`'s terms.
        let mut todo: Vec<(StructId, Vec<Ty>)> = Vec::new();
        let mut cur = Some((*sid, args.to_vec()));
        while let Some((c, cargs)) = cur {
            let d = self.program.struct_def(c);
            for (i, iface) in d.implements.iter().enumerate() {
                let iargs = d
                    .implements_args
                    .get(i)
                    .map(|a| {
                        a.iter()
                            .map(|x| x.subst(Ty::type_owner(c), &cargs))
                            .collect()
                    })
                    .unwrap_or_default();
                todo.push((*iface, iargs));
            }
            cur = d.base.map(|b| {
                let bargs = d
                    .base_args
                    .iter()
                    .map(|x| x.subst(Ty::type_owner(c), &cargs))
                    .collect();
                (b, bargs)
            });
        }
        let mut seen = std::collections::HashSet::new();
        while let Some((i, iargs)) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            let d = self.program.struct_def(i);
            if d.method(name).is_some() {
                return Some(Ty::Iface(i, d.name.as_str().into(), iargs.into()));
            }
            for (k, sup) in d.implements.iter().enumerate() {
                let sargs = d
                    .implements_args
                    .get(k)
                    .map(|a| {
                        a.iter()
                            .map(|x| x.subst(Ty::type_owner(i), &iargs))
                            .collect()
                    })
                    .unwrap_or_default();
                todo.push((*sup, sargs));
            }
        }
        None
    }

    /// `xs.map(f)` on a built-in type: a call of the pikoc extension `__Array_map(xs, f)` (the
    /// overload whose parameter count fits).
    fn extension_call(
        &mut self,
        e: &Expr,
        object: &Expr,
        t: &Ty,
        name: &str,
        args: &[Expr],
    ) -> Option<Ty> {
        let kind = match t {
            Ty::Array(_) => "Array",
            Ty::Str => "String",
            Ty::Char => "Char",
            // `f.call(thisArg, …)`, `apply`, `bind` (#388).
            Ty::Fn(..) => "Function",
            // `n.toString(16)`, `x.toFixed(2)` (#376): `__Int_…` take an `i64`, `__Float_…` an
            // `f64`.
            Ty::Int(_) => "Int",
            Ty::Float(_) => "Float",
            // `(0..10).filter(…)`, `.iterator()` (#428): `__Range_…` take a `Range<int>`.
            Ty::Range(_) => "Range",
            _ => return None,
        };
        let ids = self
            .program
            .extensions
            .get(&(kind.to_string(), name.to_string()))?;
        // A function's methods (#388): the overloads for its parameter count.
        let by_arity: Vec<FnId>;
        let ids = if let Ty::Fn(ps, ..) = t {
            by_arity = ids
                .iter()
                .copied()
                .filter(|f| {
                    matches!(self.types.sigs[f.0 as usize].params.first(),
                        Some(Ty::Fn(fs, ..)) if fs.len() == ps.len())
                })
                .collect();
            &by_arity
        } else {
            ids
        };
        // (A number's own `toString()` stays the built-in one: only the overloads taking these
        // arguments apply, #376.)
        if ids.is_empty()
            || (matches!(kind, "Int" | "Float")
                && !ids
                    .iter()
                    .any(|f| self.program.func(*f).params.len() == args.len() + 1))
        {
            return None;
        }
        // Several of this arity (`replaceAll(string, …)` and `replaceAll(RegExp, …)`, #363):
        // the first whose parameters the arguments' types fit. (Arguments that only their
        // parameter can type, such as untyped closures, fit any.)
        let same: Vec<FnId> = ids
            .iter()
            .copied()
            .filter(|f| self.program.func(*f).params.len() == args.len() + 1)
            .collect();
        let by_type = if same.len() > 1 {
            let tys: Vec<Option<Ty>> = args
                .iter()
                .map(|a| {
                    let v = Self::arg_value(a);
                    (!needs_context(v) && !self.untyped_closure(v)).then(|| self.infer(v))
                })
                .collect();
            same.iter().copied().find(|f| {
                let ps = self.types.sigs[f.0 as usize].params.clone();
                tys.iter().zip(ps.iter().skip(1)).all(|(t, p)| match t {
                    None => true,
                    Some(t) => {
                        t == p
                            || t.is_error()
                            || p.has_any_params()
                            || t.widens_to(p)
                            || self.upcasts(t, p)
                            || self.fits_union(t, p)
                    }
                })
            })
        } else {
            None
        };
        let id = *by_type
            .as_ref()
            .or_else(|| {
                ids.iter()
                    .find(|f| self.program.func(**f).params.len() == args.len() + 1)
            })
            // A rest parameter takes the rest (`xs.splice(1, 0, a, b)`).
            .or_else(|| {
                ids.iter().find(|f| {
                    let f = self.program.func(**f);
                    f.rest && args.len() + 1 >= f.params.len() - 1
                })
            })
            .or(ids.first())?;
        let mut all: Vec<&Expr> = vec![object];
        all.extend(args.iter());
        let generics = self.program.func(id).generics.clone();
        self.reuse = Some(object.id);
        let (ret, targs) = self.call_inferring(e, id, &all, &[], id.0, &generics, None);
        self.reuse = None;
        if !generics.is_empty() {
            self.types.instances.insert(e.id, targs);
        }
        self.types.extensions.insert(e.id, id);
        Some(ret)
    }

    /// The bounds of a type parameter.
    /// A type parameter's declaration.
    fn type_param(&self, t: &Ty) -> Option<&'p TypeParam> {
        match t {
            Ty::Param(owner, i, _) if let Some(e) = Ty::owner_enum(*owner) => {
                self.program.enum_def(e).generics.get(*i as usize)
            }
            Ty::Param(owner, i, _) if owner & 0x8000_0000 != 0 => self
                .program
                .struct_def(StructId(owner & 0x7fff_ffff))
                .generics
                .get(*i as usize),
            Ty::Param(owner, i, _) => self.program.func(FnId(*owner)).generics.get(*i as usize),
            _ => None,
        }
    }

    /// The type arguments a type parameter's bound gives generic interface `i`.
    fn param_iface_args(&self, t: &Ty, i: StructId) -> Option<Vec<Ty>> {
        let tp = self.type_param(t)?;
        tp.iface_args
            .iter()
            .find(|(s, _)| *s == i)
            .map(|(_, a)| a.clone())
    }

    fn bounds_of(&self, t: &Ty) -> &'p [Bound] {
        match t {
            Ty::Param(owner, i, _) if let Some(e) = Ty::owner_enum(*owner) => self
                .program
                .enum_def(e)
                .generics
                .get(*i as usize)
                .map_or(&[][..], |p| &p.bounds[..]),
            Ty::Param(owner, i, _) if owner & 0x8000_0000 != 0 => self
                .program
                .struct_def(StructId(owner & 0x7fff_ffff))
                .generics
                .get(*i as usize)
                .map_or(&[][..], |p| &p.bounds[..]),
            Ty::Param(owner, i, _) => self
                .program
                .func(FnId(*owner))
                .generics
                .get(*i as usize)
                .map_or(&[][..], |p| &p.bounds[..]),
            _ => &[],
        }
    }

    /// An array (or a string, of `char`s) where an `Iterable` of its elements is expected:
    /// lowering wraps it (`__arrayIterable`, `__stringIterable`).
    fn builtin_iterable(&self, from: &Ty, to: &Ty) -> bool {
        let Ty::Iface(i, _, args) = to else {
            return false;
        };
        if Some(*i) != self.program.iterable_iface || args.len() != 1 {
            return false;
        }
        match from {
            Ty::Array(t) => **t == args[0],
            Ty::Str => args[0] == Ty::Char,
            _ => false,
        }
    }

    /// Whether `t` meets `bound` (a type parameter meets the bounds it declares).
    fn satisfies(&self, t: &Ty, bound: &Bound) -> bool {
        if t.is_error() {
            return true;
        }
        // `E extends Throwable`: whatever can be thrown (#52), an `Error` too, though `Error`
        // doesn't implement the interface nominally.
        let throwable =
            matches!(bound, Bound::Iface(i) if Some(*i) == self.program.throwable_iface);
        if let Ty::Param(..) = t {
            let own = self.bounds_of(t);
            return own.contains(bound)
                || (throwable && own.contains(&Bound::Error))
                || (*bound == Bound::Equatable
                    && (own.contains(&Bound::Comparable) || own.contains(&Bound::Hashable)));
        }
        match bound {
            Bound::Comparable => {
                matches!(t.erase(), Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str)
                    || self.derives_ord(t)
                    || matches!(t, Ty::Class(sid, _, _) if self.program.struct_def(*sid).method("compareTo").is_some())
            }
            Bound::Equatable => self.equatable(t),
            Bound::Hashable => self.hashable(t),
            Bound::Object => matches!(t.erase(), Ty::Class(..) | Ty::Array(_)),
            Bound::Sendable => self.sendable(t, &mut Vec::new()),
            Bound::Error => match (t, self.program.error_class) {
                (Ty::Never, _) => true,
                (Ty::Class(s, ..), Some(err)) => self.program.is_subclass(*s, err),
                _ => false,
            },
            Bound::Iface(_) if throwable && matches!(t, Ty::Never) => true,
            // (A throwable enum is marked, not listed among its interfaces.)
            Bound::Iface(_)
                if throwable
                    && matches!(t, Ty::Enum(e, ..) if self.program.enum_def(*e).throwable) =>
            {
                true
            }
            Bound::Iface(_)
                if throwable
                    && matches!((t, self.program.error_class), (Ty::Class(s, ..), Some(err)) if self.program.is_subclass(*s, err)) =>
            {
                true
            }
            Bound::Iface(i) => match t {
                Ty::Struct(s, _, _) | Ty::Class(s, _, _) | Ty::Iface(s, _, _) => {
                    self.program.implements(*s, *i)
                }
                Ty::Enum(e, _, _) => self.program.enum_iface_args(*e, *i).is_some(),
                // (`T extends Iterable<U>` with `T` an array or a string.)
                Ty::Array(_) | Ty::Str => Some(*i) == self.program.iterable_iface,
                _ => false,
            },
        }
    }

    /// Infers type parameters by matching a parameter type against an argument type.
    fn unify(&self, owner: u32, p: &Ty, a: &Ty, subst: &mut [Option<Ty>]) {
        match (p, a) {
            (Ty::Param(o, i, _), _) if *o == owner => {
                let slot = &mut subst[*i as usize];
                match slot {
                    None if !matches!(a, Ty::Never | Ty::Error | Ty::Null) => {
                        *slot = Some(a.clone())
                    }
                    // A later argument may widen an earlier guess: `max(1i32, x)` with `x: i64`.
                    Some(prev) if prev.widens_to(a) && prev != a => *slot = Some(a.clone()),
                    _ => {}
                }
            }
            (Ty::Array(p), Ty::Array(a))
            | (Ty::Fixed(p, _), Ty::Fixed(a, _))
            | (Ty::FixedN(p, _), Ty::FixedN(a, _)) => self.unify(owner, p, a, subst),
            // `[T; N]` against `[f32; 3]`: `N = 3`.
            (Ty::FixedN(p, n), Ty::Fixed(a, k)) => {
                self.unify(owner, p, a, subst);
                if let Ty::Param(o, i, _) = &**n
                    && *o == owner
                    && let Some(slot @ None) = subst.get_mut(*i as usize)
                {
                    *slot = Some(Ty::Lits(
                        Box::new(Ty::INT),
                        vec![LitVal::Int(*k as i128)].into(),
                    ));
                }
            }
            (Ty::Nullable(p), Ty::Nullable(a)) => self.unify(owner, p, a, subst),
            (Ty::Nullable(p), a) => self.unify(owner, p, a, subst),
            // (A function taking fewer parameters fits too, as in TypeScript: #361.)
            (Ty::Fn(ps, pr, pt), Ty::Fn(xs, xr, xt)) if ps.len() >= xs.len() => {
                for (p, a) in ps.iter().zip(xs.iter()) {
                    self.unify(owner, p, a, subst);
                }
                self.unify(owner, pr, xr, subst);
                // `throws E`: E is what the argument throws beyond the other listed errors
                // (`never` for nothing, `Error` when it's several classes).
                for p in pt.iter() {
                    if let Ty::Param(o, i, _) = p
                        && *o == owner
                        && subst[*i as usize].is_none()
                    {
                        let rest: Vec<&Ty> = xt.iter().filter(|t| !pt.contains(t)).collect();
                        subst[*i as usize] = Some(match rest.as_slice() {
                            [] => Ty::Never,
                            [t] => (*t).clone(),
                            _ => match self.program.error_class {
                                Some(err) => self.program.struct_def(err).self_ty(err),
                                None => Ty::Error,
                            },
                        });
                    }
                }
            }
            (Ty::Tuple(ps), Ty::Tuple(xs)) if ps.len() == xs.len() => {
                for (p, a) in ps.iter().zip(xs) {
                    self.unify(owner, p, a, subst);
                }
            }
            (
                Ty::Struct(s1, _, ps) | Ty::Class(s1, _, ps) | Ty::Iface(s1, _, ps),
                Ty::Struct(s2, _, xs) | Ty::Class(s2, _, xs) | Ty::Iface(s2, _, xs),
            ) if s1 == s2 && ps.len() == xs.len() => {
                for (p, a) in ps.iter().zip(xs.iter()) {
                    self.unify(owner, p, a, subst);
                }
            }
            (Ty::Enum(e1, _, ps), Ty::Enum(e2, _, xs)) if e1 == e2 && ps.len() == xs.len() => {
                for (p, a) in ps.iter().zip(xs.iter()) {
                    self.unify(owner, p, a, subst);
                }
            }
            // A generic interface against a type implementing it (#51): the arguments it
            // implements the interface with (`Box<T>` with an `IntBox` or an `Opt<int>`).
            (Ty::Iface(i, _, ps), Ty::Struct(s, _, xs) | Ty::Class(s, _, xs)) if !ps.is_empty() => {
                if let Some(args) = self.program.iface_args(*s, *i) {
                    let own = Ty::type_owner(*s);
                    for (p, a) in ps.iter().zip(args.iter()) {
                        self.unify(owner, p, &a.subst(own, xs), subst);
                    }
                }
            }
            // `Iterable<T>` against an array or a string, which are iterable (#365):
            // `Array.from([1, 2])`.
            (Ty::Iface(i, _, ps), Ty::Array(_) | Ty::Str)
                if Some(*i) == self.program.iterable_iface && ps.len() == 1 =>
            {
                let elem = match a {
                    Ty::Array(t) => (**t).clone(),
                    _ => Ty::Char,
                };
                self.unify(owner, &ps[0], &elem, subst);
            }
            (Ty::Iface(i, _, ps), Ty::Enum(e, _, xs)) if !ps.is_empty() => {
                if let Some(args) = self.program.enum_iface_args(*e, *i) {
                    for (p, a) in ps.iter().zip(args.iter()) {
                        self.unify(owner, p, &a.subst(Ty::enum_owner(*e), xs), subst);
                    }
                }
            }
            _ => {}
        }
    }

    /// A call of a generic function: type arguments are given or inferred from the arguments
    /// (typed ones first, then literals, which adapt to what's known), then the bounds are
    /// checked and the instance recorded.
    /// The type of a `comptime` parameter used as a value.
    fn const_param_ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(o, i, _) if *o & 0xC000_0000 == 0 => self
                .program
                .func(FnId(*o))
                .generics
                .get(*i as usize)
                .and_then(|g| g.comptime.clone())
                .unwrap_or(Ty::Error),
            // A generic type's `comptime` parameter, in its members (#53).
            Ty::Param(o, i, _) if *o & 0xC000_0000 == 0x8000_0000 => self
                .program
                .struct_def(StructId(*o & 0x3FFF_FFFF))
                .generics
                .get(*i as usize)
                .and_then(|g| g.comptime.clone())
                .unwrap_or(Ty::Error),
            _ => Ty::Error,
        }
    }

    /// Type argument `t` for parameter `g`: a `comptime` parameter takes a constant of its
    /// type (made a literal type of exactly that type, so equal constants share an instance).
    fn type_arg(&mut self, span: Span, g: &TypeParam, t: &Ty) -> Ty {
        let Some(ct) = &g.comptime else {
            return t.clone();
        };
        if g.is_len
            && let Ty::Lits(_, vs) = t
            && let [LitVal::Int(v)] = &vs[..]
            && *v < 0
        {
            self.diags.push(
                Diagnostic::error(
                    codes::MISMATCHED_TYPES,
                    format!("`{}` is an array length, so it can't be negative", g.name),
                )
                .primary(span, format!("`{}` = {v}", g.name))
                .secondary(g.span, "declared here"),
            );
            return Ty::Error;
        }
        let fits = |v: &LitVal| match (v, ct) {
            (LitVal::Int(v), Ty::Int(it)) => (it.min()..=it.max()).contains(v),
            (LitVal::Bool(_), Ty::Bool) | (LitVal::Str(_), Ty::Str) => true,
            _ => false,
        };
        match t {
            Ty::Error => Ty::Error,
            Ty::Lits(_, vs) if vs.len() == 1 && fits(&vs[0]) => {
                Ty::Lits(Box::new(ct.clone()), vs.clone())
            }
            Ty::Param(..) if self.const_param_ty(t) == *ct => t.clone(),
            Ty::Lits(_, vs) if vs.len() == 1 => {
                self.diags.push(
                    Diagnostic::error(
                        codes::MISMATCHED_TYPES,
                        format!("`{}` isn't a value of type `{ct}`", vs[0]),
                    )
                    .primary(span, format!("`{}` takes a `{ct}`", g.name))
                    .secondary(g.span, "declared here"),
                );
                Ty::Error
            }
            _ => {
                self.not_constant(span, &g.name);
                Ty::Error
            }
        }
    }

    fn not_constant(&mut self, span: Span, name: &str) {
        self.diags.push(
            Diagnostic::error(
                codes::COMPTIME_ARG,
                format!("the `comptime` parameter `{name}` takes a constant"),
            )
            .primary(span, "not known at compile time")
            .help("pass a literal, or a `comptime` parameter of the code around it"),
        );
    }

    fn call_generic(&mut self, e: &Expr, id: FnId, args: &[Expr], explicit: &[Ty]) -> Ty {
        let f = self.program.func(id);
        let params = f.generics.clone();
        let args: Vec<&Expr> = args.iter().collect();
        let (ret, targs) = self.call_inferring(e, id, &args, explicit, id.0, &params, None);
        // `JSON.parse<T>` / `JSON.stringify(v)`: `T` needs a JSON form (generic code is
        // checked per instance when it's lowered).
        if matches!(f.name.as_str(), "parse" | "stringify")
            && let Some(owner) = f.owner
            && self.program.struct_def(owner).name == "JSON"
            && self.program.structs.iter().position(|d| d.name == "JSON") == Some(owner.0 as usize)
            && let Some(t) = targs.first()
            && !t.has_any_params()
            && let Err(bad) = json_ok(self.program, t, &mut Vec::new())
        {
            self.diags.push(json_error(t, &bad, e.span));
        }
        self.types.instances.insert(e.id, targs);
        ret
    }

    /// Checks a call of function `id`, inferring the type parameters `params` of `owner`
    /// (the function's own, or a generic class's for its constructor) after substituting
    /// `pre` (the receiver's type arguments, for methods of generic types). Returns the result
    /// type and the inferred arguments.
    #[allow(clippy::too_many_arguments)]
    fn call_inferring(
        &mut self,
        e: &Expr,
        id: FnId,
        args: &[&Expr],
        explicit: &[Ty],
        owner: u32,
        generics: &[TypeParam],
        pre: Option<(u32, &[Ty])>,
    ) -> (Ty, Vec<Ty>) {
        let f = self.program.func(id);
        let n = generics.len();
        if f.ret.is_none() && self.state[id.0 as usize] == FnState::Unchecked {
            self.check_fn(id);
        }
        // The slots are this pass's: an earlier pass over the same call (overload resolution
        // infers the arguments, then the chosen overload checks them) recorded its own, which
        // the `contains_key` guards below would take for named arguments' (#146).
        self.types.arg_slots.remove(&e.id);
        let mut sig = self.types.sigs[id.0 as usize].clone();
        if let Some((o, a)) = pre {
            sig = FnSig {
                params: sig.params.iter().map(|p| p.subst(o, a)).collect(),
                ret: sig.ret.subst(o, a),
            };
        }
        // `comptime T: type` arguments are types, not runtime arguments: set them aside
        // (the slots skip them).
        let type_params: Vec<(usize, usize)> = generics
            .iter()
            .enumerate()
            .filter(|(_, g)| g.comptime.is_none())
            .filter_map(|(i, g)| g.value_param.map(|k| (i, k)))
            .collect();
        let skipped: HashSet<usize> = type_params.iter().map(|(_, k)| *k).collect();
        let mut type_values: Vec<(usize, Ty)> = Vec::new();
        let kept: Vec<&Expr>;
        let args = if type_params.is_empty() {
            args
        } else if !f.rest {
            // Written positions are the type parameters' and the runtime parameters', in
            // declaration order; arguments fill them by position or by name, and runtime
            // parameters left out take their defaults (#53).
            let total = f.params.len() + type_params.len();
            let mut kinds: Vec<Result<usize, usize>> = Vec::with_capacity(total);
            let mut next_rt = 0;
            for pos in 0..total {
                match type_params.iter().find(|(_, k)| *k == pos) {
                    Some((gi, _)) => kinds.push(Err(*gi)),
                    None => {
                        kinds.push(Ok(next_rt));
                        next_rt += 1;
                    }
                }
            }
            let name_of = |k: &Result<usize, usize>| match k {
                Ok(r) => f.local(f.params[*r]).name.clone(),
                Err(g) => generics[*g].name.clone(),
            };
            let mut filled: Vec<Option<usize>> = vec![None; total];
            let mut next = 0;
            let mut ok = true;
            for (i, a) in args.iter().enumerate() {
                let at = match &a.kind {
                    ExprKind::NamedArg {
                        name, name_span, ..
                    } => match kinds.iter().position(|k| name_of(k) == *name) {
                        Some(at) => at,
                        None => {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_ARG_COUNT,
                                    format!("`{}` has no parameter `{name}`", f.name),
                                )
                                .primary(*name_span, "unknown parameter"),
                            );
                            ok = false;
                            continue;
                        }
                    },
                    _ => {
                        while next < total && filled[next].is_some() {
                            next += 1;
                        }
                        next
                    }
                };
                match filled.get_mut(at) {
                    Some(slot @ None) => *slot = Some(i),
                    Some(Some(_)) => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                format!("`{}` is given twice", name_of(&kinds[at])),
                            )
                            .primary(a.span, "given again"),
                        );
                        ok = false;
                    }
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::WRONG_ARG_COUNT,
                                format!(
                                    "`{}` takes {total} argument{}",
                                    f.name,
                                    if total == 1 { "" } else { "s" }
                                ),
                            )
                            .primary(a.span, "one too many"),
                        );
                        ok = false;
                    }
                }
            }
            let mut slots = Vec::new();
            let mut given: Vec<&Expr> = Vec::new();
            let mut keep_params = Vec::new();
            for (pos, kind) in kinds.iter().enumerate() {
                match (kind, filled[pos]) {
                    (Err(gi), Some(i)) => {
                        let a = Self::arg_value(args[i]);
                        self.set(args[i], Ty::Void);
                        self.set(a, Ty::Void);
                        let t = match &a.kind {
                            ExprKind::TypeValue(t) => t.clone(),
                            _ => {
                                self.diags.push(
                                    Diagnostic::error(
                                        codes::COMPTIME_ARG,
                                        format!(
                                            "the `comptime` parameter `{}` takes a type",
                                            generics[*gi].name
                                        ),
                                    )
                                    .primary(a.span, "not a type"),
                                );
                                Ty::Error
                            }
                        };
                        type_values.push((*gi, t));
                    }
                    (Err(gi), None) => {
                        if ok {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_ARG_COUNT,
                                    format!("`{}` needs the type `{}`", f.name, generics[*gi].name),
                                )
                                .primary(e.span, "missing type argument"),
                            );
                        }
                        type_values.push((*gi, Ty::Error));
                    }
                    (Ok(r), Some(i)) => {
                        slots.push(Slot::Arg(i));
                        given.push(Self::arg_value(args[i]));
                        keep_params.push(*r);
                    }
                    (Ok(r), None) if f.defaults.get(*r).is_some_and(Option::is_some) => {
                        slots.push(Slot::Default);
                    }
                    (Ok(r), None) => {
                        // (Left for the count check below to report.)
                        slots.push(Slot::Default);
                        if ok {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_ARG_COUNT,
                                    format!(
                                        "`{}` is missing the argument `{}`",
                                        f.name,
                                        f.local(f.params[*r]).name
                                    ),
                                )
                                .primary(e.span, "missing argument"),
                            );
                        }
                    }
                }
            }
            self.types.arg_slots.insert(e.id, slots);
            sig.params = keep_params.iter().map(|r| sig.params[*r].clone()).collect();
            kept = given;
            &kept[..]
        } else {
            for (i, k) in &type_params {
                let Some(a) = args.get(*k) else { continue };
                self.set(a, Ty::Void);
                let t = match &a.kind {
                    ExprKind::TypeValue(t) => t.clone(),
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                codes::COMPTIME_ARG,
                                format!(
                                    "the `comptime` parameter `{}` takes a type",
                                    generics[*i].name
                                ),
                            )
                            .primary(a.span, "not a type"),
                        );
                        Ty::Error
                    }
                };
                type_values.push((*i, t));
            }
            self.types.arg_slots.entry(e.id).or_insert_with(|| {
                (0..args.len())
                    .filter(|j| !skipped.contains(j))
                    .map(Slot::Arg)
                    .collect()
            });
            kept = args
                .iter()
                .enumerate()
                .filter(|(j, _)| !skipped.contains(j))
                .map(|(_, a)| *a)
                .collect();
            &kept[..]
        };
        // `name: value` arguments (each parameter given once; no rest or defaults): in
        // parameter order, recording the slots so lowering evaluates them that way.
        let reordered;
        let mut args = args;
        if args
            .iter()
            .any(|a| matches!(a.kind, ExprKind::NamedArg { .. }))
            && !f.rest
            && !args.iter().any(|a| matches!(a.kind, ExprKind::Spread(_)))
        {
            let names: Vec<&str> = f.params.iter().map(|p| f.local(*p).name.as_str()).collect();
            let mut order: Vec<Option<usize>> = vec![None; names.len()];
            let mut next = 0;
            let mut ok = true;
            for (i, a) in args.iter().enumerate() {
                let at = match &a.kind {
                    ExprKind::NamedArg {
                        name, name_span, ..
                    } => match names.iter().position(|n| n == name) {
                        Some(k) => k,
                        None => {
                            self.diags.push(
                                Diagnostic::error(
                                    codes::WRONG_ARG_COUNT,
                                    format!("`{}` has no parameter `{name}`", f.name),
                                )
                                .primary(*name_span, "unknown parameter"),
                            );
                            ok = false;
                            continue;
                        }
                    },
                    _ => {
                        next += 1;
                        next - 1
                    }
                };
                match order.get_mut(at) {
                    Some(slot @ None) => *slot = Some(i),
                    _ => ok = false,
                }
            }
            if ok && order.iter().all(Option::is_some) {
                let order: Vec<usize> = order.into_iter().map(|o| o.expect("checked")).collect();
                self.types
                    .arg_slots
                    .insert(e.id, order.iter().map(|i| Slot::Arg(*i)).collect());
                reordered = order
                    .iter()
                    .map(|i| Self::arg_value(args[*i]))
                    .collect::<Vec<&Expr>>();
                args = &reordered;
            }
        }
        let mut subst: Vec<Option<Ty>> = vec![None; n];
        for (i, t) in type_values {
            subst[i] = Some(t);
        }
        // The hidden parameters of `comptime` value parameters come last; they aren't
        // written as type arguments.
        let n_shown = generics.iter().filter(|g| g.value_param.is_none()).count();
        // Missing trailing type arguments take their defaults (`Promise<int>`).
        let filled: Vec<Ty>;
        let explicit = if !explicit.is_empty()
            && explicit.len() < n_shown
            && generics[explicit.len()..n_shown]
                .iter()
                .all(|g| g.default.is_some())
        {
            filled = explicit
                .iter()
                .cloned()
                .chain(
                    generics[explicit.len()..n_shown]
                        .iter()
                        .map(|g| g.default.clone().expect("checked")),
                )
                .collect();
            &filled[..]
        } else {
            explicit
        };
        if !explicit.is_empty() {
            let n = n_shown;
            if explicit.len() != n {
                self.diags.push(
                    Diagnostic::error(
                        codes::WRONG_ARG_COUNT,
                        format!(
                            "`{}` takes {n} type argument{}, but {} were given",
                            f.name,
                            if n == 1 { "" } else { "s" },
                            explicit.len()
                        ),
                    )
                    .primary(e.span, "wrong number of type arguments"),
                );
            }
            for (i, t) in explicit.iter().enumerate().take(n) {
                subst[i] = Some(self.type_arg(e.span, &generics[i], t));
            }
        }
        // Trailing parameters with defaults may be left out (positional arguments only):
        // the callee evaluates them.
        // (Also when all are given: the callee takes a "given" flag per defaulted one.)
        if args.len() <= sig.params.len()
            && f.defaults.iter().any(Option::is_some)
            && !self.types.arg_slots.contains_key(&e.id)
            && !args
                .iter()
                .any(|a| matches!(a.kind, ExprKind::NamedArg { .. } | ExprKind::Spread(_)))
            && (args.len()..sig.params.len())
                .all(|k| f.defaults.get(k).is_some_and(Option::is_some))
        {
            let slots = (0..sig.params.len())
                .map(|k| {
                    if k < args.len() {
                        Slot::Arg(k)
                    } else {
                        Slot::Default
                    }
                })
                .collect();
            self.types.arg_slots.insert(e.id, slots);
            sig.params.truncate(args.len());
        }
        // `f(a, ...xs)` for `f<T>(a: A, ...rest: T[])`: the array is the rest parameter.
        let unspread;
        if f.rest
            && args.len() == sig.params.len()
            && !self.types.arg_slots.contains_key(&e.id)
            && matches!(args.last().map(|a| &a.kind), Some(ExprKind::Spread(_)))
            && !args[..args.len() - 1]
                .iter()
                .any(|a| matches!(a.kind, ExprKind::NamedArg { .. } | ExprKind::Spread(_)))
        {
            let last = args.len() - 1;
            let mut slots: Vec<Slot> = (0..last).map(Slot::Arg).collect();
            slots.push(Slot::RestSpread(last));
            self.types.arg_slots.insert(e.id, slots);
            unspread = args
                .iter()
                .map(|a| Self::arg_value(a))
                .collect::<Vec<&Expr>>();
            args = &unspread;
        }
        // A rest parameter (`...items: T[]`): the arguments after the fixed ones are its
        // elements, each checked against `T` (lowering packs them into an array).
        if f.rest
            && !sig.params.is_empty()
            && args.len() + 1 >= sig.params.len()
            && !self.types.arg_slots.contains_key(&e.id)
            && !args
                .iter()
                .any(|a| matches!(a.kind, ExprKind::NamedArg { .. } | ExprKind::Spread(_)))
        {
            let fixed = sig.params.len() - 1;
            let elem = match sig.params[fixed].clone() {
                Ty::Array(t) => *t,
                t => t,
            };
            let mut slots: Vec<Slot> = (0..fixed).map(Slot::Arg).collect();
            slots.push(Slot::Rest((fixed..args.len()).collect()));
            self.types.arg_slots.insert(e.id, slots);
            sig.params.truncate(fixed);
            sig.params.resize(args.len(), elem);
        }
        // Trailing `void` parameters may be left out (#210), as for function values:
        // `resolve()` of a `PromiseWithResolvers<void>`.
        if args.len() < sig.params.len()
            && !self.types.arg_slots.contains_key(&e.id)
            && sig.params[args.len()..].iter().all(|p| *p == Ty::Void)
            && !args
                .iter()
                .any(|a| matches!(a.kind, ExprKind::NamedArg { .. } | ExprKind::Spread(_)))
        {
            let mut slots: Vec<Slot> = (0..args.len()).map(Slot::Arg).collect();
            slots.extend((args.len()..sig.params.len()).map(|_| Slot::Default));
            self.types.arg_slots.insert(e.id, slots);
            sig.params.truncate(args.len());
        }
        if args.len() != sig.params.len() {
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!(
                        "`{}` takes {} argument{}, but {} were given",
                        f.name,
                        sig.params.len(),
                        if sig.params.len() == 1 { "" } else { "s" },
                        args.len()
                    ),
                )
                .primary(e.span, "wrong number of arguments")
                .secondary(f.name_span, "declared here"),
            );
            for a in args {
                self.infer(a);
            }
            return (Ty::Error, vec![Ty::Error; n]);
        }
        let pairs: Vec<(&Expr, &Ty)> = args.iter().copied().zip(&sig.params).collect();
        let mut done = vec![false; pairs.len()];
        let mut inferred = vec![false; pairs.len()];
        // Typed arguments first, so literals can adapt: `max(x, 1)` with `x: i32`.
        // Then literals (they can decide a type), then `[]`, `null` and object literals.
        for pass in 0..3 {
            for (k, (a, p)) in pairs.iter().enumerate() {
                // Lambdas last: their parameter types come from what's known by then.
                let lambda = matches!(a.kind, ExprKind::Closure(_));
                let skip = match pass {
                    0 => needs_context(a) || lambda,
                    1 => needs_context(a) && !untyped_lit(a) || lambda,
                    _ => false,
                };
                if done[k] || skip {
                    continue;
                }
                let known = p.subst(
                    owner,
                    &subst
                        .iter()
                        .map(|t| t.clone().unwrap_or(Ty::Error))
                        .collect::<Vec<_>>(),
                );
                if !p.has_params(owner)
                    || !known.has_params(owner) && subst_complete(p, owner, &subst)
                {
                    self.check(a, &Expect::new(known));
                } else {
                    let at = if lambda {
                        self.infer_with(a, Some(&Expect::new(known)))
                    } else if let (
                        ExprKind::Object {
                            ty: None, fields, ..
                        },
                        Ty::Struct(sid, _, _),
                    ) = (&a.kind, *p)
                    {
                        // `f({ get: …, set: … })` for `f<T>(o: Options<T>)`: the literal
                        // builds the parameter's struct, its type arguments inferred from
                        // the fields (as for `Options { … }`).
                        let t = self.object(a, Some(*sid), None, fields, &[], None);
                        self.set(a, t)
                    } else if let ExprKind::Object {
                        ty: None, fields, ..
                    } = &a.kind
                        && self.program.map_args(p).is_some()
                    {
                        // `f({ a: 1 })` for `f<V>(m: Map<string, V>)`: `K` and `V` from the
                        // entries.
                        let t = self.infer_map_literal(a, fields, owner, p, &mut subst);
                        self.set(a, t)
                    } else if let Some(t) = self.rows_as_tuples(a, p) {
                        // `new Map([["a", 1]])`: each column's type (#377).
                        self.check(a, &Expect::new(t))
                    } else {
                        self.infer(a)
                    };
                    self.unify(owner, p, &at, &mut subst);
                    inferred[k] = true;
                }
                done[k] = true;
            }
        }
        // `comptime` value parameters: the argument's constant decides the instance.
        for (i, g) in generics.iter().enumerate() {
            let Some(k) = g.value_param else { continue };
            if g.comptime.is_none() {
                continue;
            }
            // (Its position among the runtime arguments.)
            let k = k - skipped.iter().filter(|s| **s < k).count();
            let Some((a, _)) = pairs.get(k) else { continue };
            let a = Self::arg_value(a);
            subst[i] = Some(match const_of(a) {
                Some(c) => self.type_arg(a.span, g, &c),
                None => {
                    self.not_constant(a.span, &g.name);
                    Ty::Error
                }
            });
        }
        let mut args_ty: Vec<Ty> = Vec::new();
        // (An argument that's an error already said so: no "can't infer" on top of it.)
        let errored = pairs.iter().any(|(a, _)| {
            self.types
                .exprs
                .get(a.id.0 as usize)
                .is_some_and(Ty::is_error)
        });
        for (i, t) in subst.iter().enumerate() {
            match t {
                Some(t) => args_ty.push(t.clone()),
                None if generics[i].default.is_some() => {
                    args_ty.push(generics[i].default.clone().expect("checked"))
                }
                // An error parameter nothing determines: nothing is thrown.
                // (`Error` or `Throwable`.)
                None if generics[i].bounds.iter().any(|b| {
                    *b == Bound::Error
                        || matches!(b, Bound::Iface(t) if Some(*t) == self.program.throwable_iface)
                }) =>
                {
                    args_ty.push(Ty::Never)
                }
                None if errored => args_ty.push(Ty::Error),
                None => {
                    let name = &generics[i].name;
                    self.diags.push(
                        Diagnostic::error(
                            codes::CANT_INFER,
                            format!("can't infer the type argument `{name}`"),
                        )
                        .primary(
                            e.span,
                            format!("`{name}` isn't determined by the arguments"),
                        )
                        .help(format!("pass it explicitly: `{}<…>(…)`", f.name)),
                    );
                    args_ty.push(Ty::Error);
                }
            }
        }
        // Arguments inferred into a parameter type: convert them to the final types.
        for (k, (a, p)) in pairs.iter().enumerate() {
            if inferred[k] {
                let want = p.subst(owner, &args_ty);
                let found = self.types.expr(a.id).clone();
                if found != want && !found.is_error() && !want.is_error() {
                    self.coerce(a, found, &Expect::new(want));
                }
            }
        }
        for (i, tp) in generics.iter().enumerate() {
            for b in &tp.bounds {
                if !self.satisfies(&args_ty[i], b) {
                    let what = match b {
                        Bound::Comparable => "`Comparable`".to_string(),
                        Bound::Equatable => "`Equatable`".to_string(),
                        Bound::Error => "`Error`".to_string(),
                        Bound::Hashable => "`Hashable`".to_string(),
                        Bound::Object => "`object`".to_string(),
                        Bound::Sendable => "`Sendable`".to_string(),
                        Bound::Iface(s) => format!("`{}`", self.program.struct_def(*s).name),
                    };
                    let (fails, must) = if *b == Bound::Object {
                        (
                            "isn't a class or an array".to_string(),
                            "be a class or an array (`object`)".to_string(),
                        )
                    } else {
                        (
                            format!("doesn't implement {what}"),
                            format!("implement {what}"),
                        )
                    };
                    self.diags.push(
                        Diagnostic::error(
                            codes::UNSATISFIED_BOUND,
                            format!("`{}` {fails}", args_ty[i]),
                        )
                        .primary(e.span, format!("`{}` = `{}` here", tp.name, args_ty[i]))
                        .secondary(tp.span, format!("`{}` must {must}", tp.name)),
                    );
                }
            }
        }
        (sig.ret.subst(owner, &args_ty), args_ty)
    }

    /// `compareTo`, `equals` or `hashCode` on a number, `char`, `string` or `bool` that meets
    /// `Comparable`, `Equatable` or `Hashable`.
    /// `a.wrappingAdd(b)`, `a.saturatingSub(b)`, `a.checkedMul(b)` (spec §2.2, #60): integer
    /// arithmetic that wraps, clamps to the type's range or gives `null` instead of panicking.
    fn int_arith(&mut self, e: &Expr, t: &Ty, name: &str, args: &[Expr]) -> Option<Ty> {
        let Ty::Int(it) = t.erase() else {
            return None;
        };
        let op = ["Add", "Sub", "Mul"].iter().find(|o| name.ends_with(*o))?;
        let kind = &name[..name.len() - op.len()];
        if !matches!(kind, "wrapping" | "saturating" | "checked") {
            return None;
        }
        if args.len() != 1 {
            self.diags.push(
                Diagnostic::error(codes::WRONG_ARG_COUNT, format!("`{name}` takes 1 argument"))
                    .primary(e.span, "wrong number of arguments"),
            );
        }
        for a in args {
            self.check(a, &Expect::new(Ty::Int(it)));
        }
        self.types.int_ariths.insert(e.id, name.to_string());
        Some(if kind == "checked" {
            Ty::Nullable(Box::new(Ty::Int(it)))
        } else {
            Ty::Int(it)
        })
    }

    fn primitive_protocol(&mut self, e: &Expr, t: &Ty, name: &str, args: &[Expr]) -> Option<Ty> {
        if !matches!(
            t.erase(),
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str | Ty::Bool
        ) {
            return None;
        }
        let (bound, ret, n) = match name {
            "compareTo" => (Bound::Comparable, Ty::Int(IntTy::I32), 1),
            "equals" => (Bound::Equatable, Ty::Bool, 1),
            "hashCode" => (Bound::Hashable, Ty::Int(IntTy::U64), 0),
            _ => return None,
        };
        if !self.satisfies(t, &bound) {
            return None;
        }
        if args.len() != n {
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!(
                        "`{name}` takes {n} argument{}",
                        if n == 1 { "" } else { "s" }
                    ),
                )
                .primary(e.span, "wrong number of arguments"),
            );
        }
        for a in args {
            self.check(a, &Expect::new(t.clone()));
        }
        self.types.param_calls.insert(e.id, name.to_string());
        Some(ret)
    }

    /// A method call on a value of a type parameter: `a.compareTo(b)` and the methods of
    /// interface bounds.
    fn param_method(
        &mut self,
        e: &Expr,
        t: &Ty,
        name: &str,
        name_span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        let bounds = self.bounds_of(t);
        let builtin = match name {
            "compareTo" if bounds.contains(&Bound::Comparable) => Some((Ty::Int(IntTy::I32), 1)),
            "hashCode" if bounds.contains(&Bound::Hashable) => Some((Ty::Int(IntTy::U64), 0)),
            "equals"
                if bounds.iter().any(|b| {
                    matches!(b, Bound::Comparable | Bound::Equatable | Bound::Hashable)
                }) =>
            {
                Some((Ty::Bool, 1))
            }
            _ => None,
        };
        if let Some((ret, n)) = builtin {
            if args.len() != n {
                self.diags.push(
                    Diagnostic::error(
                        codes::WRONG_ARG_COUNT,
                        format!(
                            "`{name}` takes {n} argument{}",
                            if n == 1 { "" } else { "s" }
                        ),
                    )
                    .primary(e.span, "wrong number of arguments"),
                );
            }
            for a in args {
                self.check(a, &Expect::new(t.clone()));
            }
            self.types.param_calls.insert(e.id, name.to_string());
            return Some(ret);
        }
        for b in bounds {
            if let Bound::Iface(i) = b
                && let Some(m) = self.program.struct_def(*i).method(name)
            {
                self.types.param_calls.insert(e.id, name.to_string());
                // A generic interface's method sees the bound's arguments (`B extends Box<T>`:
                // `get()` gives `T`, #51).
                if let Some(recv) = self.param_iface_args(t, *i) {
                    let (ret, _) = self.call_inferring(
                        e,
                        m,
                        &args.iter().collect::<Vec<_>>(),
                        &[],
                        m.0,
                        &[],
                        Some((Ty::type_owner(*i), &recv)),
                    );
                    self.types.recv_args.insert(e.id, recv);
                    return Some(ret);
                }
                return Some(self.call_fn(e, m, args));
            }
        }
        let _ = name_span;
        None
    }

    fn builtin(&mut self, e: &Expr, b: Builtin, args: &[Expr]) -> Ty {
        let arity = |n: &[usize]| n.contains(&args.len());
        let (ok, ret) = match b {
            Builtin::Print | Builtin::Println => {
                for a in args {
                    let t = self.infer(a);
                    // A `Formattable` value prints as it formats itself (#57).
                    if let Some(m) = self.string_method(&t) {
                        self.types.formattables.insert(a.id, m);
                    } else if !is_printable(&t) {
                        self.diags.push(
                            Diagnostic::error(
                                codes::INVALID_OPERANDS,
                                format!("`{t}` can't be printed"),
                            )
                            .primary(a.span, "no string form"),
                        );
                    }
                }
                (
                    if b == Builtin::Print {
                        arity(&[1])
                    } else {
                        arity(&[0, 1])
                    },
                    Ty::Void,
                )
            }
            Builtin::Assert => {
                if let Some(c) = args.first() {
                    self.check(c, &Expect::new(Ty::Bool));
                }
                if let Some(m) = args.get(1) {
                    self.check(m, &Expect::new(Ty::Str));
                }
                (arity(&[1, 2]), Ty::Void)
            }
            Builtin::Panic => {
                if let Some(m) = args.first() {
                    self.check(m, &Expect::new(Ty::Str));
                }
                (arity(&[1]), Ty::Never)
            }
            Builtin::GcStat => {
                if let Some(i) = args.first() {
                    self.check(i, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::INT)
            }
            Builtin::RawArenaNew => {
                if let Some(c) = args.first() {
                    self.check(c, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::INT)
            }
            Builtin::RawArenaFree | Builtin::LoopWait => {
                if let Some(c) = args.first() {
                    self.check(c, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::Void)
            }
            Builtin::ClockMs => (arity(&[0]), Ty::INT),
            Builtin::ParseF64 => {
                if let Some(s) = args.first() {
                    self.check(s, &Expect::new(Ty::Str));
                }
                (arity(&[1]), Ty::Float(FloatTy::F64))
            }
            Builtin::CatchPanic => {
                let f = Ty::Fn(
                    std::sync::Arc::from([]),
                    Box::new(Ty::Void),
                    std::sync::Arc::from([]),
                );
                if let Some(a) = args.first() {
                    self.check(a, &Expect::new(f));
                }
                (arity(&[1]), Ty::Str.nullable())
            }
            Builtin::PanicTaken => (arity(&[0]), Ty::Str),
            Builtin::Math => {
                for (i, a) in args.iter().enumerate() {
                    let t = if i == 0 {
                        Ty::INT
                    } else {
                        Ty::Float(FloatTy::F64)
                    };
                    self.check(a, &Expect::new(t));
                }
                (arity(&[3]), Ty::Float(FloatTy::F64))
            }
            Builtin::ComptimeInfo => {
                if let Some(k) = args.first() {
                    self.check(k, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::Str)
            }
            Builtin::ComptimeReadFile => {
                if let Some(p) = args.first() {
                    self.check(p, &Expect::new(Ty::Str));
                }
                (arity(&[1]), Ty::Str)
            }
            Builtin::MetaEmit => {
                for (i, a) in args.iter().enumerate() {
                    let t = if i == 0 { Ty::INT } else { Ty::Str };
                    self.check(a, &Expect::new(t));
                }
                (arity(&[4]), Ty::Void)
            }
            Builtin::WorkerOp => {
                for a in args {
                    self.check(a, &Expect::new(Ty::INT));
                }
                (arity(&[2]), Ty::INT)
            }
            Builtin::WorkerPost => {
                if let Some(h) = args.first() {
                    self.check(h, &Expect::new(Ty::INT));
                }
                if let Some(v) = args.get(1) {
                    self.infer(v);
                }
                if let Some(t) = args.get(2) {
                    self.check(t, &Expect::new(Ty::Array(Box::new(Ty::INT))));
                }
                (arity(&[2, 3]), Ty::Void)
            }
            Builtin::BufOp | Builtin::ZlibOp => {
                for a in args {
                    self.check(a, &Expect::new(Ty::INT));
                }
                (arity(&[4]), Ty::INT)
            }
            Builtin::Io => {
                for (i, a) in args.iter().enumerate() {
                    self.check(a, &Expect::new(if i < 4 { Ty::INT } else { Ty::Str }));
                }
                (arity(&[6]), Ty::INT)
            }
            Builtin::IoText => {
                if let Some(h) = args.first() {
                    self.check(h, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::Str)
            }
            Builtin::WorkerError => {
                if let Some(h) = args.first() {
                    self.check(h, &Expect::new(Ty::INT));
                }
                (arity(&[1]), Ty::Str)
            }
            Builtin::ArenaEnter | Builtin::ArenaExit | Builtin::ArenaExitRescue => {
                (arity(&[0]), Ty::Void)
            }
            // (Never written in source: the coverage pass adds it to MIR.)
            Builtin::CovHit => (arity(&[2]), Ty::Void),
            Builtin::RefId => {
                if let Some(x) = args.first() {
                    let t = self.infer(x);
                    if !self.satisfies(&t, &Bound::Object) {
                        self.diags.push(
                            Diagnostic::error(
                                codes::MISMATCHED_TYPES,
                                format!("`{t}` isn't an object"),
                            )
                            .primary(x.span, "expected a class instance or an array"),
                        );
                    }
                }
                (arity(&[1]), Ty::INT)
            }
            Builtin::ReactivityOn => (arity(&[0]), Ty::Bool),
            Builtin::ThrownTag | Builtin::ThrownRaw | Builtin::ThrownText => {
                if let Some(x) = args.first() {
                    self.infer(x);
                }
                let t = match (b, self.program.error_class) {
                    (Builtin::ThrownRaw, Some(err)) => self.program.struct_def(err).self_ty(err),
                    (Builtin::ThrownRaw, None) => Ty::Error,
                    (Builtin::ThrownText, _) => Ty::Str,
                    _ => Ty::Int(IntTy::U32),
                };
                (arity(&[1]), t)
            }
            Builtin::Identical => {
                if let [a, b] = args {
                    let t = self.infer(a);
                    self.check(b, &Expect::new(t));
                }
                (arity(&[2]), Ty::Bool)
            }
            Builtin::GcCollect
            | Builtin::GcCollectYoung
            | Builtin::GcPause
            | Builtin::GcResume
            | Builtin::GcDumpRoots => (arity(&[0]), Ty::Void),
        };
        if !ok {
            let expected = match b {
                Builtin::Print
                | Builtin::ParseF64
                | Builtin::Panic
                | Builtin::GcStat
                | Builtin::RefId
                | Builtin::RawArenaNew
                | Builtin::RawArenaFree
                | Builtin::LoopWait
                | Builtin::WorkerError
                | Builtin::ComptimeInfo
                | Builtin::ComptimeReadFile => "1 argument",
                Builtin::WorkerOp | Builtin::Identical => "2 arguments",
                Builtin::ThrownTag | Builtin::ThrownRaw | Builtin::ThrownText => "1 argument",
                Builtin::Math => "3 arguments",
                Builtin::CatchPanic => "1 argument",
                Builtin::PanicTaken => "no arguments",
                Builtin::WorkerPost => "2 or 3 arguments",
                Builtin::BufOp | Builtin::ZlibOp | Builtin::MetaEmit => "4 arguments",
                Builtin::Io => "6 arguments",
                Builtin::IoText => "1 argument",
                Builtin::ClockMs | Builtin::ReactivityOn => "no arguments",
                Builtin::ArenaEnter | Builtin::ArenaExit | Builtin::ArenaExitRescue => {
                    "no arguments"
                }
                Builtin::CovHit => "2 arguments",
                Builtin::GcCollect
                | Builtin::GcCollectYoung
                | Builtin::GcPause
                | Builtin::GcResume
                | Builtin::GcDumpRoots => "no arguments",
                Builtin::Println => "0 or 1 arguments",
                Builtin::Assert => "1 or 2 arguments",
            };
            self.diags.push(
                Diagnostic::error(
                    codes::WRONG_ARG_COUNT,
                    format!(
                        "`{}` takes {expected}, but {} were given",
                        b.name(),
                        args.len()
                    ),
                )
                .primary(e.span, "wrong number of arguments"),
            );
        }
        ret
    }
}

/// The variable a place expression starts from (`a` in `a.b[i].c`).
fn root_var(e: &Expr) -> Option<Var> {
    match &e.kind {
        ExprKind::Var(v) => Some(*v),
        ExprKind::Member { object, .. } | ExprKind::Index { object, .. } => root_var(object),
        ExprKind::NonNull(inner) => root_var(inner),
        _ => None,
    }
}
