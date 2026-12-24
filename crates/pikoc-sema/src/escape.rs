//! Closures in a struct's methods (spec §5.5): they use the struct the method was called on, which
//! may live in a stack frame, so they can't be kept after the call (E0361).
//!
//! Each such closure is followed from where it's made: calling it is fine, and so is passing it to
//! a function that only calls it (`xs.map(f)`), which is found by following the parameter there the
//! same way. Anything else (returning it, storing it, handing it to code that isn't known) keeps it.
//! Generators and async functions have their own copy of the struct, so closures in them are free.

use crate::hir::{
    Block, Expr, ExprKind, FnId, LocalId, PatKind, Pattern, Program, Stmt, Target, Var,
};
use crate::typeck::{Slot, Types};
use pikoc_diag::{Diagnostic, Span, codes};
use pikoc_syntax::ast::BinOp;
use std::collections::{BTreeMap, HashMap, HashSet};

pub fn check(program: &Program, types: &Types) -> Vec<Diagnostic> {
    let mut params = Params {
        program,
        types,
        known: HashMap::new(),
    };
    let mut diags = Vec::new();
    for i in 0..program.fns.len() {
        let id = FnId(i as u32);
        let Some(this) = struct_this(program, id) else {
            continue;
        };
        let mut seen = HashSet::new();
        for leak in follow(program, types, id, BTreeMap::new(), Some(this)) {
            if leak.to.is_empty() || leak.to.iter().any(|p| params.keeps(*p)) {
                if !seen.insert(leak.made) {
                    continue;
                }
                let mut d = Diagnostic::error(
                    codes::THIS_ESCAPES,
                    "a function that uses a struct's `this` can outlive the struct",
                )
                .primary(leak.made, "it uses the struct this method was called on");
                if leak.at != leak.made {
                    d = d.secondary(leak.at, "it's kept after the call from here");
                }
                diags.push(d.help(
                    "copy what it needs first (`const self = this`, then `self.x` in the function)",
                ));
            }
        }
    }
    diags
}

/// The `this` of a struct's method, or of a closure in one, when it refers to the struct itself
/// (a generator, so an async function's body too, has a copy).
fn struct_this(program: &Program, id: FnId) -> Option<LocalId> {
    let f = program.func(id);
    let (this, sid) = f.this?;
    let def = program.struct_def(sid);
    if def.is_class || def.is_interface {
        return None;
    }
    let mut at = f;
    loop {
        if at.generator {
            return None;
        }
        match &at.closure {
            Some(c) => at = program.func(c.parent),
            None => return Some(this),
        }
    }
}

/// A parameter: the function and the parameter's index.
type Param = (FnId, usize);

/// Which parameters are kept after the call, found when asked for.
struct Params<'a> {
    program: &'a Program,
    types: &'a Types,
    /// `None`: kept. Otherwise the parameters it's passed on to.
    known: HashMap<Param, Option<Vec<Param>>>,
}

impl Params<'_> {
    fn keeps(&mut self, p: Param) -> bool {
        let mut seen = HashSet::from([p]);
        let mut todo = vec![p];
        while let Some(p) = todo.pop() {
            match self.passes_on(p) {
                None => return true,
                Some(next) => todo.extend(next.iter().filter(|n| seen.insert(**n))),
            }
        }
        false
    }

    fn passes_on(&mut self, p: Param) -> &Option<Vec<Param>> {
        let (program, types) = (self.program, self.types);
        self.known.entry(p).or_insert_with(|| {
            let f = program.func(p.0);
            let local = *f.params.get(p.1)?;
            if f.rest && p.1 + 1 == f.params.len() {
                return None;
            }
            let from = BTreeMap::from([(local, f.span)]);
            let mut out = Vec::new();
            for leak in follow(program, types, p.0, from, None) {
                if leak.to.is_empty() {
                    return None;
                }
                out.extend(leak.to);
            }
            Some(out)
        })
    }
}

/// A followed function value goes somewhere.
struct Leak {
    made: Span,
    at: Span,
    /// The parameters it's passed as (several for a virtual call); empty if it's kept for certain.
    to: Vec<Param>,
}

/// Where the function values in the variables `from` (each with where it was made), and the
/// closures using `this`, go in `id`.
fn follow(
    program: &Program,
    types: &Types,
    id: FnId,
    from: BTreeMap<LocalId, Span>,
    this: Option<LocalId>,
) -> Vec<Leak> {
    let f = program.func(id);
    // (No body to look at: C code, or an abstract or interface method.)
    let abstract_ = f
        .owner
        .is_some_and(|o| program.struct_def(o).abstract_fns.contains(&id));
    if program.externs.iter().any(|x| x.func == id) || abstract_ {
        return from
            .values()
            .map(|made| Leak {
                made: *made,
                at: *made,
                to: Vec::new(),
            })
            .collect();
    }
    let mut w = Walk {
        program,
        types,
        id,
        held: from,
        this,
        leaks: Vec::new(),
    };
    // A variable can get one after (in a loop) it's read: until nothing new is found.
    loop {
        let n = w.held.len();
        w.leaks.clear();
        for (p, d) in f.params.iter().zip(&f.defaults) {
            if let Some(d) = d {
                w.expr(d, To::Var(*p));
            }
        }
        w.block(&f.body, To::Kept);
        if w.held.len() == n {
            return w.leaks;
        }
    }
}

/// What happens to an expression's value.
#[derive(Clone, Copy)]
enum To<'t> {
    /// Nothing that keeps it: it's called, compared or dropped.
    Used,
    /// It may be kept: returned, stored, or passed to code that isn't known.
    Kept,
    /// It's in this variable of the function.
    Var(LocalId),
    /// It's an argument for these parameters.
    Args(&'t [Param]),
}

struct Walk<'a> {
    program: &'a Program,
    types: &'a Types,
    id: FnId,
    /// The variables holding a followed function, and where it was made.
    held: BTreeMap<LocalId, Span>,
    /// The struct's `this`: closures that capture it are followed.
    this: Option<LocalId>,
    leaks: Vec<Leak>,
}

impl Walk<'_> {
    /// The followed function made at `made` is the value of the expression at `at`.
    fn goes(&mut self, made: Span, at: Span, to: To) {
        let to = match to {
            To::Used => return,
            To::Var(v) => {
                self.held.entry(v).or_insert(made);
                return;
            }
            To::Kept => Vec::new(),
            To::Args(ps) => ps.to_vec(),
        };
        self.leaks.push(Leak { made, at, to });
    }

    fn block(&mut self, b: &Block, to: To) {
        for s in &b.stmts {
            match s {
                Stmt::Let {
                    var, init: Some(e), ..
                } => {
                    let to = self.variable(*var);
                    self.expr(e, to);
                }
                Stmt::Let { init: None, .. } => {}
                Stmt::Expr(e) => self.expr(e, To::Used),
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t, to);
        }
    }

    /// Assigning to `v`: a variable of this function is followed; a global, or the variable of a
    /// function around this one, keeps what it's given.
    fn variable(&self, v: Var) -> To<'static> {
        let Var::Local(l) = v else {
            return To::Kept;
        };
        let outer = (self.program.func(self.id).closure.iter())
            .any(|c| c.captures.iter().any(|c| c.inner == l));
        if outer { To::Kept } else { To::Var(l) }
    }

    fn expr(&mut self, e: &Expr, to: To) {
        match &e.kind {
            ExprKind::Var(Var::Local(l)) => {
                if let Some(made) = self.held.get(l) {
                    self.goes(*made, e.span, to);
                }
            }
            ExprKind::Closure(id) => self.closure(*id, e.span, to),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Arena { body: b, .. } => {
                self.block(b, to)
            }
            ExprKind::Loop(b) => self.block(b, To::Used),
            ExprKind::While {
                cond, body, update, ..
            } => {
                self.expr(cond, To::Used);
                self.expr(body, To::Used);
                if let Some(u) = update {
                    self.expr(u, To::Used);
                }
            }
            ExprKind::ForOf { iter, body, .. } => {
                self.expr(iter, To::Kept);
                self.expr(body, To::Used);
            }
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond, To::Used);
                self.expr(then, to);
                if let Some(x) = else_ {
                    self.expr(x, to);
                }
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                let binds = arms.iter().any(|a| binds(&a.pat));
                self.expr(scrutinee, if binds { To::Kept } else { To::Used });
                for a in arms {
                    if let Some(g) = &a.guard {
                        self.expr(g, To::Used);
                    }
                    self.expr(&a.body, to);
                }
            }
            ExprKind::Is { expr, pat } => {
                self.expr(expr, if binds(pat) { To::Kept } else { To::Used })
            }
            ExprKind::Binary(BinOp::And | BinOp::Or | BinOp::Nullish, a, b) => {
                self.expr(a, to);
                self.expr(b, to);
            }
            ExprKind::Binary(_, a, b) if !self.types.op_calls.contains_key(&e.id) => {
                self.expr(a, To::Used);
                self.expr(b, To::Used);
            }
            ExprKind::TypeOf(x) => self.expr(x, To::Used),
            ExprKind::NonNull(x)
            | ExprKind::As(x, _)
            | ExprKind::Tailcall(x)
            | ExprKind::TryOpt(x)
            | ExprKind::TryBang(x) => self.expr(x, to),
            ExprKind::OptChain { tmp, base, rest } => {
                self.expr(base, To::Var(*tmp));
                self.expr(rest, to);
            }
            ExprKind::Try {
                body,
                catches,
                finally,
                ..
            } => {
                self.expr(body, to);
                for c in catches {
                    self.expr(&c.body, to);
                }
                if let Some(x) = finally {
                    self.expr(x, To::Used);
                }
            }
            ExprKind::Assign {
                op: None | Some(BinOp::And | BinOp::Or | BinOp::Nullish),
                target: Target::Var(v),
                value,
            } => {
                let var = self.variable(*v);
                self.expr(value, var);
                if !matches!(to, To::Used) {
                    self.expr(value, to);
                }
            }
            ExprKind::Call { callee, args, .. } => {
                // (Calling a function doesn't keep it; a method call's object is something else.)
                self.expr(callee, To::Used);
                self.arguments(e, args);
            }
            ExprKind::New { args, .. }
            | ExprKind::CtorCall { args, .. }
            | ExprKind::SuperCall { args, .. } => self.arguments(e, args),
            _ => e.for_each_child(&mut |c| self.expr(c, To::Kept)),
        }
    }

    /// A closure is followed if it uses `this` or a function that is; and what it does with that
    /// function counts as done here.
    fn closure(&mut self, id: FnId, at: Span, to: To) {
        let f = self.program.func(id);
        let Some(info) = &f.closure else { return };
        let mut made = None;
        let mut inner = BTreeMap::new();
        for c in &info.captures {
            if let Some(m) = self.held.get(&c.outer) {
                inner.insert(c.inner, *m);
                made = made.or(Some(*m));
            }
            if Some(c.outer) == self.this && !f.generator {
                made = Some(at);
            }
        }
        if !inner.is_empty() {
            // (Its own closures that use `this` are looked at with it.)
            let found = follow(self.program, self.types, id, inner, None);
            self.leaks.extend(found);
        }
        if let Some(made) = made {
            self.goes(made, at, to);
        }
    }

    /// The arguments of the call `e`, each going to the parameter it's for.
    fn arguments(&mut self, e: &Expr, args: &[Expr]) {
        // An extension's receiver is its first parameter.
        let shift = usize::from(self.types.extensions.contains_key(&e.id));
        let fns = self.callees(e);
        let slots = self.types.arg_slots.get(&e.id);
        for (i, a) in args.iter().enumerate() {
            let value = match &a.kind {
                ExprKind::NamedArg { value, .. } => value,
                _ => a,
            };
            let k = match slots {
                Some(s) => s
                    .iter()
                    .position(|s| matches!(s, Slot::Arg(j) if *j == i + shift)),
                None => Some(i + shift),
            };
            match k {
                Some(k) if !fns.is_empty() => {
                    let ps: Vec<Param> = fns.iter().map(|f| (*f, k)).collect();
                    self.expr(value, To::Args(&ps));
                }
                _ => self.expr(value, To::Kept),
            }
        }
    }

    /// The functions a call can run; none if that isn't known.
    fn callees(&self, e: &Expr) -> Vec<FnId> {
        let t = self.types;
        if t.iface_calls.contains_key(&e.id)
            || t.param_calls.contains_key(&e.id)
            || t.derived.contains_key(&e.id)
        {
            return Vec::new();
        }
        if let Some(slot) = t.virtual_calls.get(&e.id) {
            let Some(owner) = (t.methods.get(&e.id)).and_then(|m| self.program.func(*m).owner)
            else {
                return Vec::new();
            };
            let mut out: Vec<FnId> = Vec::new();
            for (i, d) in self.program.structs.iter().enumerate() {
                let sid = crate::hir::StructId(i as u32);
                if self.program.is_subclass(sid, owner)
                    && let Some(m) = d.vtable.get(*slot as usize)
                    && !d.abstract_fns.contains(m)
                    && !out.contains(m)
                {
                    out.push(*m);
                }
            }
            return out;
        }
        let known = (t.extensions.get(&e.id))
            .or_else(|| t.methods.get(&e.id))
            .or_else(|| t.ctor_calls.get(&e.id));
        let id = match (&e.kind, known) {
            (_, Some(f)) => Some(*f),
            (ExprKind::SuperCall { method, .. }, _) => Some(*method),
            (ExprKind::Call { callee, .. }, _) => match &callee.kind {
                ExprKind::Fn(f) => Some(*f),
                ExprKind::Overloaded(_) => (t
                    .overloads
                    .get(&e.id)
                    .or_else(|| t.overloads.get(&callee.id)))
                .copied(),
                _ => None,
            },
            _ => None,
        };
        id.into_iter().collect()
    }
}

/// Whether a pattern gives the matched value (or a part of it) a name.
fn binds(p: &Pattern) -> bool {
    match &p.kind {
        PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => false,
        PatKind::Type { bind, fields, .. } => bind.is_some() || fields.is_some(),
        PatKind::Or(ps) => ps.iter().any(binds),
        _ => true,
    }
}
