//! The checked-`throws` analysis (spec §7.2): every error a function can throw, by `throw` or
//! by calling a throwing function, is caught by an enclosing `try` or declared in the
//! function's `throws` clause. Functions that may leave the clause out (lambdas, top-level
//! functions) get what they throw inferred instead.

use pikoc_diag::{Diagnostic, Span, codes};

use crate::hir::{Expr, ExprKind, FnId, PatKind, Pattern, Program, Stmt, StructId, Target};
use crate::{Ty, Types};

/// Reports unhandled errors in every function with a declared (or no) `throws` clause, after
/// settling the inferred clauses of recursive top-level functions.
pub fn check(program: &Program, types: &mut Types) -> Vec<Diagnostic> {
    for _ in 0..32 {
        let mut changed = false;
        for (i, f) in program.fns.iter().enumerate() {
            if f.infer_throws && f.closure.is_none() {
                let t = uncaught(program, types, FnId(i as u32));
                if t != types.fn_throws[i] {
                    types.fn_throws[i] = t;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    unwinding(program, types);
    let mut diags = Vec::new();
    for (i, f) in program.fns.iter().enumerate() {
        let id = FnId(i as u32);
        if f.infer_throws {
            continue;
        }
        let mut w = Walk::new(program, types, id, Mode::Report(&mut diags));
        w.body();
    }
    diags
}

/// Marks the functions that may raise an unchecked error (#363): those with a
/// `__throw_unchecked` or a call of a function value (which may be one of them), then, to a fixed
/// point, those calling one of them, a method that one of them overrides included. (A `try` around
/// the call doesn't stop it: what it doesn't catch goes on.)
fn unwinding(program: &Program, types: &mut Types) {
    let n = program.fns.len();
    let mut calls: Vec<Vec<FnId>> = Vec::with_capacity(n);
    let mut marks = vec![false; n];
    for (i, mark) in marks.iter_mut().enumerate() {
        let mut out = Vec::new();
        let mut direct = false;
        Walk::new(
            program,
            types,
            FnId(i as u32),
            Mode::Unwinds(&mut out, &mut direct),
        )
        .body();
        *mark = direct;
        calls.push(out);
    }
    for (decl, m) in implementations(program) {
        calls[decl.0 as usize].push(m);
    }
    loop {
        let mut changed = false;
        for i in 0..n {
            if !marks[i] && calls[i].iter().any(|c| marks[c.0 as usize]) {
                marks[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    types.unwinds = marks;
}

/// What a call of a class's or an interface's method may run instead of it: (method, override).
fn implementations(p: &Program) -> Vec<(FnId, FnId)> {
    let mut out = Vec::new();
    for d in &p.structs {
        if let Some(b) = d.base {
            let base = &p.struct_def(b).vtable;
            out.extend(base.iter().copied().zip(d.vtable.iter().copied()));
        }
    }
    let structs = (p.structs.iter().filter(|d| !d.is_interface))
        .map(|d| (&d.methods, d.implements.clone(), d.base));
    let enums = (p.enums.iter()).map(|d| {
        (
            &d.methods,
            d.implements.iter().map(|(i, _)| *i).collect(),
            None,
        )
    });
    for (methods, mut ifaces, mut base) in structs.chain(enums) {
        while let Some(b) = base {
            ifaces.extend(&p.struct_def(b).implements);
            base = p.struct_def(b).base;
        }
        let mut k = 0;
        while k < ifaces.len() {
            let i = p.struct_def(ifaces[k]);
            for x in &i.implements {
                if !ifaces.contains(x) {
                    ifaces.push(*x);
                }
            }
            for (name, decl) in &i.methods {
                out.extend((methods.iter().filter(|(n, _)| n == name)).map(|(_, m)| (*decl, *m)));
            }
            k += 1;
        }
    }
    out.retain(|(a, b)| a != b);
    out
}

/// The errors function `id` lets escape: what it should infer as its `throws`.
pub fn uncaught(program: &Program, types: &Types, id: FnId) -> Vec<Ty> {
    let mut out = Vec::new();
    Walk::new(program, types, id, Mode::Collect(&mut out)).body();
    normalize(program, out)
}

/// The functions with inferred `throws` that `id` calls directly (to check them first).
pub fn callees(program: &Program, types: &Types, id: FnId) -> Vec<FnId> {
    let mut out = Vec::new();
    let mut w = Walk::new(program, types, id, Mode::Callees(&mut out));
    w.body();
    out
}

/// Sorted, without duplicates or classes whose base class is also listed.
fn normalize(p: &Program, mut ts: Vec<Ty>) -> Vec<Ty> {
    let key = |t: &Ty| match t {
        Ty::Class(s, ..) => (0, s.0),
        Ty::Struct(s, ..) => (1, s.0),
        Ty::Enum(e, _, _) => (2, e.0),
        Ty::Param(o, i, _) => (3 + *o, *i),
        _ => (u32::MAX, 0),
    };
    ts.sort_by_key(key);
    ts.dedup();
    let classes: Vec<StructId> = ts
        .iter()
        .filter_map(|t| match t {
            Ty::Class(s, ..) => Some(*s),
            _ => None,
        })
        .collect();
    ts.retain(|t| match t {
        Ty::Class(s, ..) => !classes.iter().any(|c| c != s && p.is_subclass(*s, *c)),
        _ => true,
    });
    ts
}

/// What a `catch` clause catches for certain.
#[derive(Clone)]
enum Catch {
    /// Everything (`try?`, `try!`, `catch (_)`).
    All,
    /// Every `Error` (`catch (e)`, `catch (e: Error)`).
    Errors,
    /// This class and its subclasses.
    Class(StructId),
    /// Values of this lightweight throwable type.
    Value(Ty),
    /// Nothing for sure (the pattern can fail).
    Nothing,
}

fn catches(p: &Program, pat: &Pattern) -> Catch {
    match &pat.kind {
        PatKind::Wild => Catch::All,
        PatKind::Bind(_) => Catch::Errors,
        PatKind::As(_, inner) => catches(p, inner),
        PatKind::Type { ty, fields, .. } => {
            let total = fields.as_ref().is_none_or(|fs| {
                fs.iter()
                    .all(|f| matches!(f.pat.kind, PatKind::Wild | PatKind::Bind(_)))
            });
            match ty {
                _ if !total => Catch::Nothing,
                Ty::Class(sid, ..) if Some(*sid) == p.error_class => Catch::Errors,
                Ty::Class(sid, ..) => Catch::Class(*sid),
                t if p.throw_tag(t).is_some() => Catch::Value(t.clone()),
                // `catch (e: E)`: exactly what's typed `E` (#52).
                Ty::Param(..) => Catch::Value(ty.clone()),
                _ => Catch::Nothing,
            }
        }
        _ => Catch::Nothing,
    }
}

enum Mode<'m> {
    Report(&'m mut Vec<Diagnostic>),
    Collect(&'m mut Vec<Ty>),
    Callees(&'m mut Vec<FnId>),
    /// Every function called, and whether there's a `__throw_unchecked` (#363).
    Unwinds(&'m mut Vec<FnId>, &'m mut bool),
}

struct Walk<'a, 'm> {
    p: &'a Program,
    types: &'a Types,
    fun: FnId,
    /// The top level may throw anything: an uncaught error ends the program.
    all: bool,
    /// The enclosing `try`s' catch clauses, innermost last.
    handlers: Vec<Vec<Catch>>,
    mode: Mode<'m>,
}

impl<'a, 'm> Walk<'a, 'm> {
    fn new(p: &'a Program, types: &'a Types, fun: FnId, mode: Mode<'m>) -> Self {
        Walk {
            p,
            types,
            fun,
            all: fun == p.entry || p.static_inits.contains(&fun),
            handlers: Vec::new(),
            mode,
        }
    }

    fn body(&mut self) {
        let f = self.p.func(self.fun);
        for st in &f.body.stmts {
            self.stmt(st);
        }
        if let Some(t) = &f.body.tail {
            self.expr(t);
        }
    }

    fn stmt(&mut self, st: &Stmt) {
        match st {
            Stmt::Let { init: Some(e), .. } | Stmt::Expr(e) => self.expr(e),
            Stmt::Let { init: None, .. } => {}
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Throw(inner) => {
                self.expr(inner);
                let t = self.types.exprs[inner.id.0 as usize].clone();
                if matches!(t, Ty::Class(..) | Ty::Struct(..) | Ty::Enum(..)) {
                    self.raise(&t, e.span, None);
                }
            }
            ExprKind::Try {
                body,
                catches: cs,
                finally,
                ..
            } => {
                let set = cs.iter().map(|c| catches(self.p, &c.pat)).collect();
                self.handlers.push(set);
                self.expr(body);
                self.handlers.pop();
                for c in cs {
                    self.expr(&c.body);
                }
                if let Some(f) = finally {
                    self.expr(f);
                }
            }
            ExprKind::TryOpt(inner) | ExprKind::TryBang(inner) => {
                self.handlers.push(vec![Catch::All]);
                self.expr(inner);
                self.handlers.pop();
            }
            ExprKind::ThrowUnchecked(inner) => {
                if let Mode::Unwinds(_, direct) = &mut self.mode {
                    **direct = true;
                }
                self.expr(inner);
            }
            _ => {
                for callee in self.element_ops(e) {
                    self.calls(e, callee);
                }
                // A function value, a type parameter's method or an iterator's step may be any
                // function (#363).
                let callee = self.callee(e);
                if let Mode::Unwinds(_, direct) = &mut self.mode {
                    let any = match &e.kind {
                        ExprKind::Call { callee: f, .. } => {
                            callee.is_none()
                                && !matches!(f.kind, ExprKind::Builtin(_))
                                && matches!(self.types.exprs[f.id.0 as usize], Ty::Fn(..))
                        }
                        ExprKind::ForOf { iter, .. } => self.types.iterables.contains_key(&iter.id),
                        _ => false,
                    };
                    **direct |= any || self.types.param_calls.contains_key(&e.id);
                }
                if let Some(callee) = callee {
                    self.calls(e, callee);
                } else if let ExprKind::Call { callee, .. } = &e.kind
                    && let Ty::Fn(_, _, ts) = &self.types.exprs[callee.id.0 as usize]
                {
                    // Calling a function value.
                    for t in ts.iter() {
                        self.raise(t, e.span, None);
                    }
                }
                e.for_each_child(&mut |c| self.expr(c));
            }
        }
    }

    /// `e` calls `callee`: what it throws.
    fn calls(&mut self, e: &Expr, callee: FnId) {
        if let Mode::Unwinds(out, _) = &mut self.mode {
            if !out.contains(&callee) {
                out.push(callee);
            }
        } else if let Mode::Callees(out) = &mut self.mode {
            if self.p.func(callee).infer_throws && !out.contains(&callee) {
                out.push(callee);
            }
        } else {
            let mut ts = self.types.fn_throws[callee.0 as usize].clone();
            if let Some(args) = self.types.instances.get(&e.id) {
                ts = ts.iter().map(|t| t.subst(callee.0, args)).collect();
            }
            // A generic type's method throwing the type's parameter: seen
            // through the receiver's type arguments.
            if let (Some(recv), Some(owner)) =
                (self.types.recv_args.get(&e.id), self.p.func(callee).owner)
            {
                let o = Ty::type_owner(owner);
                ts = ts.iter().map(|t| t.subst(o, recv)).collect();
            }
            for t in &ts {
                self.raise(t, e.span, Some(callee));
            }
        }
    }

    /// The operators `obj[i] op= v` and `obj[i]++` call for the element, and the getter
    /// `obj.name op= v` does.
    fn element_ops(&self, e: &Expr) -> Vec<FnId> {
        let (target, reads) = match &e.kind {
            ExprKind::Assign { target, op, .. } => (target, op.is_some()),
            ExprKind::IncDec { target, .. } => (target, true),
            _ => return Vec::new(),
        };
        match target {
            Target::Index { index, .. } => match self.types.element_ops.get(&index.id) {
                Some((get, set)) => get.iter().copied().chain([*set]).collect(),
                None => Vec::new(),
            },
            Target::Field {
                id, object, name, ..
            } if reads && self.types.setters.contains_key(id) => {
                match self.types.exprs[object.id.0 as usize].strip_immutable() {
                    Ty::Class(sid, ..) => self.p.struct_def(sid).getter(name).into_iter().collect(),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    /// The user function a call-like expression calls, if any.
    fn callee(&self, e: &Expr) -> Option<FnId> {
        let t = self.types;
        if let Some(id) = t
            .methods
            .get(&e.id)
            .or_else(|| t.overloads.get(&e.id))
            .or_else(|| t.ctor_calls.get(&e.id))
            .or_else(|| t.op_calls.get(&e.id))
            .or_else(|| t.getters.get(&e.id))
            .or_else(|| t.extensions.get(&e.id))
        {
            return Some(*id);
        }
        match &e.kind {
            ExprKind::Call { callee, .. } => match callee.kind {
                ExprKind::Fn(id) => Some(id),
                _ => None,
            },
            ExprKind::SuperCall { method, .. } => Some(*method),
            ExprKind::Assign {
                target: Target::Field { id, .. },
                ..
            }
            | ExprKind::IncDec {
                target: Target::Field { id, .. },
                ..
            } => t.setters.get(id).copied(),
            _ => None,
        }
    }

    fn caught(&self, t: &Ty) -> bool {
        self.handlers.iter().any(|h| {
            h.iter().any(|c| match (c, t) {
                (Catch::All, _) => true,
                // (A type parameter that is thrown is bounded by `Error`.)
                (Catch::Errors, Ty::Class(..) | Ty::Param(..)) => true,
                (Catch::Class(c), Ty::Class(s, ..)) => self.p.is_subclass(*s, *c),
                (Catch::Value(v), t) => v == t,
                _ => false,
            })
        })
    }

    fn raise(&mut self, t: &Ty, span: Span, via: Option<FnId>) {
        if matches!(t, Ty::Never | Ty::Error) || self.caught(t) {
            return;
        }
        let diags = match &mut self.mode {
            Mode::Callees(_) | Mode::Unwinds(..) => return,
            Mode::Collect(out) => {
                out.push(t.clone());
                return;
            }
            Mode::Report(d) => d,
        };
        if self.all {
            return;
        }
        let f = self.p.func(self.fun);
        let declared = f.throws.iter().any(|d| match (d, t) {
            (Ty::Class(d, ..), Ty::Class(s, ..)) => self.p.is_subclass(*s, *d),
            // A type parameter bounded by `Error` is some `Error` (#63).
            (Ty::Class(d, ..), Ty::Param(..)) => {
                Some(*d) == self.p.error_class
                    && self.p.param_bounds(t).contains(&crate::hir::Bound::Error)
            }
            (d, t) => d == t,
        });
        if declared {
            return;
        }
        let name = t.to_string();
        let label = match via {
            Some(g) => format!(
                "`{}` can throw `{name}`",
                display_name(&self.p.func(g).name)
            ),
            None => match t {
                Ty::Class(..) if via.is_none() => format!("`{name}` is thrown here"),
                _ => format!("can throw `{name}`"),
            },
        };
        diags.push(
            Diagnostic::error(codes::UNHANDLED_ERROR, format!("unhandled error `{name}`"))
                .primary(span, label)
                .help(format!(
                    "catch it with `try … catch (e: {name}) …`, or add `throws {name}` to `{}`",
                    f.name
                )),
        );
    }
}

/// How a function is called: `__Array_map` (an extension) is `Array.map`.
fn display_name(n: &str) -> String {
    match n.strip_prefix("__").and_then(|r| r.split_once('_')) {
        Some((ty, m)) => format!("{ty}.{m}"),
        None => n.to_string(),
    }
}
