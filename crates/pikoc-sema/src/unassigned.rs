//! Definite assignment (spec §4.1): a `let x: T` without a value has to get one on every path to
//! where it's read, since there is no `undefined` for it to be. A nullable one starts as `null`.
//!
//! The walk keeps the variables that may have no value yet. A loop's body can only take variables
//! out of that set (one declared in it starts over each time), so one pass over it is enough.
//!
//! A constructor's fields are looked at the same way (spec §6.1): `this.x` has no value until it's
//! assigned, and has to have one wherever the constructor can finish.

use crate::hir::{
    Block, Expr, ExprId, ExprKind, FnId, Function, LocalId, Program, Stmt, StructId, Target, Var,
};
use crate::ty::Ty;
use crate::typeck::Types;
use pikoc_diag::{Diagnostic, Span, codes};
use pikoc_syntax::ast::BinOp;
use std::collections::BTreeSet;

/// The variables that may have no value here; `None` where the code can't get to.
type State = Option<BTreeSet<Key>>;

/// A variable, in the order diagnostics want it.
type Key = (u8, u32);

/// The kind of [`Key`] that is a field of the constructed object, by index.
const FIELD: u8 = 2;

fn key(v: Var) -> Key {
    match v {
        Var::Global(g) => (0, g.0),
        Var::Local(l) => (1, l.0),
    }
}

fn join(a: State, b: State) -> State {
    match (a, b) {
        (None, s) | (s, None) => s,
        (Some(mut a), Some(b)) => {
            a.extend(b);
            Some(a)
        }
    }
}

pub fn check(program: &Program, types: &Types) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    for (i, f) in program.fns.iter().enumerate() {
        // (A closure's own captured variables are looked at where it's made.)
        let mut w = Walk::new(program, types, FnId(i as u32), f);
        w.block(&f.body, Some(BTreeSet::new()));
        found.append(&mut w.found);
    }
    found
        .into_iter()
        .map(|u| {
            let label = if u.closure {
                "this function uses it, and it has no value here yet"
            } else {
                "it may have no value here"
            };
            Diagnostic::error(
                codes::UNASSIGNED_VARIABLE,
                format!("`{}` is used before it's assigned", u.name),
            )
            .primary(u.at, label)
            .secondary(u.decl, "declared without a value")
            .help("assign it on every path to here, or give it a value where it's declared")
        })
        .collect()
}

/// What's wrong with the fields a constructor assigns.
#[derive(Default)]
pub struct Fields {
    /// Where it can finish with some of them unassigned.
    pub exits: Vec<(Span, BTreeSet<u32>)>,
    /// Where it reads one that may have no value yet.
    pub reads: Vec<(Span, u32)>,
    /// Where it first uses the object itself with some of them unassigned (one is named).
    pub this: Option<(Span, u32)>,
}

/// Walks the constructor `f` of `own`, whose fields `unassigned` have no value when it starts.
pub fn constructor(
    program: &Program,
    types: &Types,
    (id, f): (FnId, &Function),
    this: LocalId,
    own: StructId,
    unassigned: impl Iterator<Item = u32>,
) -> Fields {
    let mut w = Walk::new(program, types, id, f);
    w.ctor = Some(Ctor {
        this,
        own,
        out: Fields::default(),
    });
    let end = w.block(&f.body, Some(unassigned.map(|i| (FIELD, i)).collect()));
    w.exit(f.body.span.shrink_to_hi(), &end);
    w.ctor.expect("just set").out
}

struct Ctor {
    this: LocalId,
    own: StructId,
    out: Fields,
}

struct Use {
    name: String,
    decl: Span,
    at: Span,
    closure: bool,
}

/// The states `break` and `continue` leave a loop's body with.
#[derive(Default)]
struct Loop {
    breaks: State,
    continues: State,
}

struct Walk<'a> {
    program: &'a Program,
    types: &'a Types,
    id: FnId,
    f: &'a Function,
    loops: Vec<Loop>,
    found: Vec<Use>,
    /// The constructor being looked at, if its fields are what's wanted.
    ctor: Option<Ctor>,
}

impl<'a> Walk<'a> {
    fn new(program: &'a Program, types: &'a Types, id: FnId, f: &'a Function) -> Self {
        Walk {
            program,
            types,
            id,
            f,
            loops: Vec::new(),
            found: Vec::new(),
            ctor: None,
        }
    }

    /// The field of the constructed object that `id` (`object.name`) names.
    fn own_field(&self, id: ExprId, object: &Expr) -> Option<Key> {
        let this = self.ctor.as_ref()?.this;
        match object.kind {
            ExprKind::Var(Var::Local(l)) if l == this => {
                self.types.fields.get(&id).map(|i| (FIELD, *i))
            }
            _ => None,
        }
    }

    fn read_field(&mut self, k: Key, at: Span, s: &mut State) {
        if let (Some(set), Some(c)) = (s, &mut self.ctor)
            && set.remove(&k)
        {
            c.out.reads.push((at, k.1));
        }
    }

    /// The object itself is used at `at`: called, passed on or stored, so any field may be read.
    fn use_this(&mut self, at: Span, s: &State) {
        if let (Some(set), Some(c)) = (s, &mut self.ctor)
            && c.out.this.is_none()
            && let Some(k) = set.iter().find(|k| k.0 == FIELD)
        {
            c.out.this = Some((at, k.1));
        }
    }

    /// The constructor can finish at `at`.
    fn exit(&mut self, at: Span, s: &State) {
        if let (Some(set), Some(c)) = (s, &mut self.ctor) {
            let left: BTreeSet<u32> = set.iter().filter(|k| k.0 == FIELD).map(|k| k.1).collect();
            if !left.is_empty() {
                c.out.exits.push((at, left));
            }
        }
    }

    fn starts_unassigned(&self, v: Var) -> bool {
        let t = match v {
            Var::Local(l) => &self.types.locals[self.id.0 as usize][l.0 as usize],
            Var::Global(g) => &self.types.globals[g.0 as usize],
        };
        !matches!(
            t.strip_immutable(),
            Ty::Nullable(_) | Ty::Null | Ty::Void | Ty::Never | Ty::Error
        )
    }

    fn read(&mut self, v: Var, at: Span, closure: bool, s: &mut State) {
        let Some(set) = s else { return };
        // (Said once: from here on it counts as assigned.)
        if !set.remove(&key(v)) {
            return;
        }
        let b = match v {
            Var::Local(l) => self.f.local(l),
            Var::Global(g) => self.program.global(g),
        };
        if !self.found.iter().any(|u| u.at == at) {
            self.found.push(Use {
                name: b.name.clone(),
                decl: b.span,
                at,
                closure,
            });
        }
    }

    fn block(&mut self, b: &Block, mut s: State) -> State {
        for st in &b.stmts {
            match st {
                Stmt::Let { var, init, .. } => match init {
                    Some(e) => {
                        s = self.expr(e, s);
                        if let Some(set) = &mut s {
                            set.remove(&key(*var));
                        }
                    }
                    None => {
                        if self.starts_unassigned(*var)
                            && let Some(set) = &mut s
                        {
                            set.insert(key(*var));
                        }
                    }
                },
                Stmt::Expr(e) => s = self.expr(e, s),
            }
        }
        match &b.tail {
            Some(t) => self.expr(t, s),
            None => s,
        }
    }

    fn all<'e>(&mut self, es: impl IntoIterator<Item = &'e Expr>, mut s: State) -> State {
        for e in es {
            s = self.expr(e, s);
        }
        s
    }

    fn expr(&mut self, e: &Expr, mut s: State) -> State {
        match &e.kind {
            ExprKind::Var(v) => {
                if let (Var::Local(l), Some(c)) = (v, &self.ctor)
                    && *l == c.this
                {
                    self.use_this(e.span, &s);
                }
                self.read(*v, e.span, false, &mut s);
                s
            }
            ExprKind::Assign { op, target, value } => match target {
                Target::Var(v) => {
                    if op.is_some() {
                        self.read(*v, e.span, false, &mut s);
                    }
                    s = self.expr(value, s);
                    if let Some(set) = &mut s {
                        set.remove(&key(*v));
                    }
                    s
                }
                Target::Field { id, object, .. } if self.own_field(*id, object).is_some() => {
                    let k = self.own_field(*id, object).expect("checked");
                    if op.is_some() {
                        self.read_field(k, e.span, &mut s);
                    }
                    // (A function that's only stored runs later, `this.onClick = () => this.n++`.)
                    if !matches!(value.kind, ExprKind::Closure(_)) {
                        s = self.expr(value, s);
                    }
                    if let Some(set) = &mut s {
                        set.remove(&k);
                    }
                    s
                }
                _ => self.children(e, s),
            },
            ExprKind::IncDec {
                target: Target::Field { id, object, .. },
                ..
            } if self.own_field(*id, object).is_some() => {
                let k = self.own_field(*id, object).expect("checked");
                self.read_field(k, e.span, &mut s);
                s
            }
            ExprKind::Member { object, .. } if self.own_field(e.id, object).is_some() => {
                let k = self.own_field(e.id, object).expect("checked");
                self.read_field(k, e.span, &mut s);
                s
            }
            // `this(…)` runs a constructor of the same class, which assigns everything.
            ExprKind::CtorCall { class, args }
                if self.ctor.as_ref().is_some_and(|c| c.own == *class) =>
            {
                let mut s = self.all(args, s);
                if let Some(set) = &mut s {
                    set.retain(|k| k.0 != FIELD);
                }
                s
            }
            ExprKind::IncDec {
                target: Target::Var(v),
                ..
            } => {
                self.read(*v, e.span, false, &mut s);
                s
            }
            // `ptr.of(x)`: C code fills it in.
            ExprKind::PtrOf(x) if matches!(x.kind, ExprKind::Var(_)) => {
                if let (Some(set), ExprKind::Var(v)) = (&mut s, &x.kind) {
                    set.remove(&key(*v));
                }
                s
            }
            ExprKind::Closure(id) => {
                self.closure(*id, e.span, &mut s);
                s
            }
            ExprKind::Binary(BinOp::And | BinOp::Or | BinOp::Nullish, l, r) => {
                let s = self.expr(l, s);
                let r = self.expr(r, s.clone());
                join(s, r)
            }
            ExprKind::OptChain { base, rest, .. } => {
                let s = self.expr(base, s);
                let r = self.expr(rest, s.clone());
                join(s, r)
            }
            ExprKind::If { cond, then, else_ } => {
                let s = self.expr(cond, s);
                let t = self.expr(then, s.clone());
                let e = match else_ {
                    Some(x) => self.expr(x, s),
                    None => s,
                };
                join(t, e)
            }
            ExprKind::Match {
                scrutinee,
                arms,
                switch,
            } => {
                let s = self.expr(scrutinee, s);
                // (A `switch` whose value isn't used may match nothing.)
                let mut out = if *switch == Some(false) {
                    s.clone()
                } else {
                    None
                };
                for a in arms {
                    let s = self.all(&a.guard, s.clone());
                    let r = self.expr(&a.body, s);
                    out = join(out, r);
                }
                out
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Arena { body: b, .. } => {
                self.block(b, s)
            }
            ExprKind::Loop(b) => {
                self.loops.push(Loop::default());
                self.block(b, s);
                self.loops.pop().expect("a loop").breaks
            }
            ExprKind::While {
                cond,
                body,
                update,
                test_first,
                ..
            } => {
                let forever = matches!(cond.kind, ExprKind::Bool(true));
                self.loops.push(Loop::default());
                let tested = if *test_first {
                    let tested = self.expr(cond, s);
                    let end = self.expr(body, tested.clone());
                    let next = self.loops.last_mut().expect("a loop").continues.take();
                    self.all(update.as_deref(), join(end, next));
                    tested
                } else {
                    let end = self.expr(body, s);
                    let next = self.loops.last_mut().expect("a loop").continues.take();
                    let end = self.all(update.as_deref(), join(end, next));
                    self.expr(cond, end)
                };
                let breaks = self.loops.pop().expect("a loop").breaks;
                if forever {
                    breaks
                } else {
                    join(tested, breaks)
                }
            }
            ExprKind::ForOf { iter, body, .. } => {
                let s = self.expr(iter, s);
                self.loops.push(Loop::default());
                self.expr(body, s.clone());
                join(s, self.loops.pop().expect("a loop").breaks)
            }
            ExprKind::Break(v) => {
                let s = self.all(v.as_deref(), s);
                if let Some(l) = self.loops.last_mut() {
                    l.breaks = join(l.breaks.take(), s);
                }
                None
            }
            ExprKind::Continue => {
                if let Some(l) = self.loops.last_mut() {
                    l.continues = join(l.continues.take(), s);
                }
                None
            }
            ExprKind::Return(v) => {
                let s = self.all(v.as_deref(), s);
                self.exit(e.span, &s);
                None
            }
            ExprKind::Throw(v) | ExprKind::ThrowUnchecked(v) | ExprKind::ExitUncaught(v) => {
                self.expr(v, s);
                None
            }
            ExprKind::Try {
                body,
                catches,
                finally,
                ..
            } => {
                // An error can come from anywhere in the body, before what it assigns.
                let mut out = self.expr(body, s.clone());
                for c in catches {
                    let r = self.expr(&c.body, s.clone());
                    out = join(out, r);
                }
                if let Some(f) = finally {
                    self.expr(f, s);
                    out = self.expr(f, out);
                }
                out
            }
            _ => {
                let s = self.children(e, s);
                // (A call that never returns, `process.exit()`.)
                if *self.types.expr(e.id) == Ty::Never {
                    None
                } else {
                    s
                }
            }
        }
    }

    fn children(&mut self, e: &Expr, s: State) -> State {
        let mut s = Some(s);
        e.for_each_child(&mut |c| {
            let cur = s.take().expect("a state");
            s = Some(self.expr(c, cur));
        });
        s.expect("a state")
    }

    /// A closure made while variables it captures have no value: it may run at once, so what it
    /// reads without assigning it first counts as read here.
    fn closure(&mut self, id: FnId, at: Span, s: &mut State) {
        let Some(set) = s else { return };
        let f = self.program.func(id);
        let Some(info) = &f.closure else { return };
        if let Some(c) = &self.ctor
            && let Some(this) = info.captures.iter().find(|x| x.outer == c.this)
        {
            let mut w = Walk::new(self.program, self.types, id, f);
            w.ctor = Some(Ctor {
                this: this.inner,
                own: c.own,
                out: Fields::default(),
            });
            let fields = set.iter().filter(|k| k.0 == FIELD).copied().collect();
            w.block(&f.body, Some(fields));
            let out = w.ctor.expect("just set").out;
            let c = self.ctor.as_mut().expect("just seen");
            for (at, i) in out.reads {
                set.remove(&(FIELD, i));
                c.out.reads.push((at, i));
            }
            c.out.this = c.out.this.or(out.this);
        }
        let captured: Vec<_> = info
            .captures
            .iter()
            .filter(|c| set.contains(&key(Var::Local(c.outer))))
            .collect();
        // (Top-level variables are looked at when the closure runs: `late_globals` in lowering.)
        let inner: BTreeSet<Key> = captured.iter().map(|c| key(Var::Local(c.inner))).collect();
        if inner.is_empty() {
            return;
        }
        let mut w = Walk::new(self.program, self.types, id, f);
        w.block(&f.body, Some(inner));
        let used: Vec<Var> = captured
            .iter()
            .filter(|c| {
                let b = f.local(c.inner);
                w.found.iter().any(|u| u.decl == b.span && u.name == b.name)
            })
            .map(|c| Var::Local(c.outer))
            .collect();
        for v in used {
            self.read(v, at, true, s);
        }
    }
}

/// Reads of a class's fields by its methods while a base class's constructor calls them, before
/// the class's own constructor has assigned the fields (spec §6.1).
pub fn during_super(program: &Program, types: &Types) -> Vec<Diagnostic> {
    let mut diags: Vec<Diagnostic> = Vec::new();
    let mut said = BTreeSet::new();
    for (i, class) in program.structs.iter().enumerate() {
        let sid = StructId(i as u32);
        if !class.is_class || class.base.is_none() {
            continue;
        }
        // The constructors of the classes above, each with the methods it can reach.
        let mut base = class.base;
        while let Some(b) = base {
            let above = program.struct_def(b);
            base = above.base;
            for (ctor, _) in &above.ctors {
                let mut seen = BTreeSet::from([ctor.0]);
                let mut todo = vec![*ctor];
                while let Some(id) = todo.pop() {
                    let f = program.func(id);
                    let (Some((this, _)), Some(owner)) = (f.this, f.owner) else {
                        continue;
                    };
                    if owner != b && program.is_subclass(owner, b) {
                        let own = above.fields.len() as u32..class.fields.len() as u32;
                        let unset = own.filter(|i| {
                            !matches!(
                                class.fields[*i as usize].ty.strip_immutable(),
                                Ty::Nullable(_) | Ty::Error
                            )
                        });
                        let found = constructor(program, types, (id, f), this, sid, unset);
                        for (at, field) in found.reads {
                            if said.insert((at.file.0, at.start)) {
                                let fd = &class.fields[field as usize];
                                diags.push(
                                    Diagnostic::error(
                                        codes::UNASSIGNED_FIELD,
                                        format!("field `{}` is used before it's assigned", fd.name),
                                    )
                                    .primary(
                                        at,
                                        format!(
                                            "`{}`'s constructor calls this before `{}`'s assigns the field",
                                            above.name, class.name
                                        ),
                                    )
                                    .secondary(fd.span, "declared here")
                                    .help("make the field nullable, or call the method after `super(…)` instead"),
                                );
                            }
                        }
                    }
                    let mut next = Vec::new();
                    on_this(program, types, sid, this, &f.body, &mut next);
                    todo.extend(next.into_iter().filter(|n| seen.insert(n.0)));
                }
            }
        }
    }
    diags
}

/// The methods and accessors code calls on `this`, an instance of `class`.
fn on_this(
    program: &Program,
    types: &Types,
    class: StructId,
    this: LocalId,
    body: &Block,
    out: &mut Vec<FnId>,
) {
    fn is_this(e: &Expr, this: LocalId) -> bool {
        matches!(e.kind, ExprKind::Var(Var::Local(l)) if l == this)
    }
    let def = program.struct_def(class);
    let mut visit = |e: &Expr| {
        calls(e, &mut |e| match &e.kind {
            ExprKind::Call { callee, .. } => {
                if let (ExprKind::Member { object, .. }, Some(m)) =
                    (&callee.kind, types.methods.get(&e.id))
                    && is_this(object, this)
                {
                    let over =
                        (types.virtual_calls.get(&e.id)).and_then(|s| def.vtable.get(*s as usize));
                    out.push(*over.unwrap_or(m));
                }
            }
            ExprKind::SuperCall { method, .. } => out.push(*method),
            ExprKind::Member { object, name, .. }
                if is_this(object, this) && types.getters.contains_key(&e.id) =>
            {
                out.extend(def.getter(name));
            }
            ExprKind::Assign {
                target: Target::Field {
                    id, object, name, ..
                },
                ..
            } if is_this(object, this) && types.setters.contains_key(id) => {
                out.extend(def.setter(name));
            }
            _ => {}
        })
    };
    for s in &body.stmts {
        match s {
            Stmt::Let { init: Some(e), .. } | Stmt::Expr(e) => visit(e),
            Stmt::Let { .. } => {}
        }
    }
    if let Some(t) = &body.tail {
        visit(t);
    }
}

/// `f` on `e` and everything in it.
fn calls(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    e.for_each_child(&mut |c| calls(c, f));
}
