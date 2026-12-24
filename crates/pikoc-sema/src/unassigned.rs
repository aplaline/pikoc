//! Definite assignment (spec §4.1): a `let x: T` without a value has to get one on every path to
//! where it's read, since there is no `undefined` for it to be. A nullable one starts as `null`.
//!
//! The walk keeps the variables that may have no value yet. A loop's body can only take variables
//! out of that set (one declared in it starts over each time), so one pass over it is enough.

use crate::hir::{Block, Expr, ExprKind, FnId, Function, Program, Stmt, Target, Var};
use crate::ty::Ty;
use crate::typeck::Types;
use pikoc_diag::{Diagnostic, Span, codes};
use pikoc_syntax::ast::BinOp;
use std::collections::BTreeSet;

/// The variables that may have no value here; `None` where the code can't get to.
type State = Option<BTreeSet<Key>>;

/// A variable, in the order diagnostics want it.
type Key = (bool, u32);

fn key(v: Var) -> Key {
    match v {
        Var::Global(g) => (false, g.0),
        Var::Local(l) => (true, l.0),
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
                _ => self.children(e, s),
            },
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
                self.all(v.as_deref(), s);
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
