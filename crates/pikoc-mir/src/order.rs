//! Evaluation order: operands are evaluated from left to right, so in `total + bump()` the left
//! one is `total` before `bump` changes it. Lowering reads a variable or a field where the value is
//! used, which is after the operands that follow; this finds the ones that have to be read before.

use pikoc_sema::Types;
use pikoc_sema::hir::{Expr, ExprId, ExprKind, Function, Program, Target, Var};
use pikoc_sema::ty::Ty;
use pikoc_syntax::ast::{BinOp, UnOp};

pub struct Order<'a> {
    pub program: &'a Program,
    pub types: &'a Types,
    pub f: &'a Function,
}

/// What evaluating an expression may change.
#[derive(Default)]
struct Effects {
    /// Variables assigned, or changed in place (`p.x = 1`, a struct's method).
    vars: Vec<Var>,
    /// A field or an element is assigned.
    writes: bool,
    /// Code of other functions runs.
    calls: bool,
}

fn value(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::NamedArg { value, .. } | ExprKind::Spread(value) => value,
        _ => e,
    }
}

fn root(e: &Expr) -> Option<Var> {
    match &e.kind {
        ExprKind::Var(v) => Some(*v),
        ExprKind::Member { object, .. } | ExprKind::Index { object, .. } => root(object),
        ExprKind::NonNull(x) => root(x),
        _ => None,
    }
}

impl Order<'_> {
    /// The operands of `e` to copy when they're read, as a later one may change them.
    pub fn read_early(&self, e: &Expr) -> Vec<ExprId> {
        let ops: Vec<&Expr> = match &e.kind {
            ExprKind::Binary(op, l, r)
                if !matches!(op, BinOp::And | BinOp::Or | BinOp::Nullish) =>
            {
                vec![l, r]
            }
            ExprKind::Range { start, end } => vec![start, end],
            ExprKind::Index { object, index } => vec![object, index],
            ExprKind::Call { callee, args, .. } => {
                let first = match &callee.kind {
                    ExprKind::Member { object, .. } => object,
                    _ => callee,
                };
                std::iter::once(&**first)
                    .chain(args.iter().map(value))
                    .collect()
            }
            ExprKind::New { args, .. }
            | ExprKind::CtorCall { args, .. }
            | ExprKind::SuperCall { args, .. } => args.iter().map(value).collect(),
            ExprKind::Array(xs) => xs.iter().map(value).collect(),
            ExprKind::Object { fields, .. } => fields.iter().flat_map(|f| f.exprs()).collect(),
            ExprKind::Variant { args, .. } => args.iter().flatten().map(|a| &a.value).collect(),
            ExprKind::Template { parts, .. } => parts.iter().map(|p| &p.expr).collect(),
            ExprKind::Assign { target, value, .. } => match target {
                Target::Var(_) => Vec::new(),
                Target::Field { object, .. } => vec![object, value],
                Target::Index { object, index } => vec![object, index, value],
            },
            _ => Vec::new(),
        };
        if ops.len() < 2 {
            return Vec::new();
        }
        // From the last one, as each looks at what comes after it.
        let mut later = Effects::default();
        let mut out = Vec::new();
        for (i, op) in ops.iter().enumerate().rev() {
            if self.reads_changed(op, &later) {
                out.push(op.id);
            }
            if i > 0 {
                self.effects(op, &mut later);
            }
        }
        out
    }

    /// Whether evaluating `value` may change what `target` holds (`total += bump()`).
    pub fn changes_target(&self, target: &Target, value: &Expr) -> bool {
        let mut later = Effects::default();
        self.effects(value, &mut later);
        match target {
            Target::Var(v) => self.changed(*v, &later),
            Target::Field { object, .. } | Target::Index { object, .. } => {
                later.writes || later.calls || self.reads_changed(object, &later)
            }
        }
    }

    fn changed(&self, v: Var, later: &Effects) -> bool {
        let shared = match v {
            Var::Local(l) => self.f.local(l).boxed,
            Var::Global(g) => self.program.global(g).mutable,
        };
        later.vars.contains(&v) || (shared && later.calls)
    }

    /// Whether the value of `e` is read from a place that `later` changes.
    fn reads_changed(&self, e: &Expr, later: &Effects) -> bool {
        match &e.kind {
            ExprKind::Var(v) => self.changed(*v, later),
            ExprKind::Member { object, .. } | ExprKind::Index { object, .. } => {
                let in_struct = matches!(
                    self.types.expr(object.id),
                    Ty::Struct(..) | Ty::Tuple(_) | Ty::Fixed(..) | Ty::FixedN(..)
                );
                (!in_struct && (later.writes || later.calls)) || self.reads_changed(object, later)
            }
            ExprKind::NonNull(x) | ExprKind::As(x, _) | ExprKind::Unary(UnOp::Plus, x) => {
                self.reads_changed(x, later)
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => b
                .tail
                .as_ref()
                .is_some_and(|t| self.reads_changed(t, later)),
            _ => false,
        }
    }

    fn effects(&self, e: &Expr, out: &mut Effects) {
        let t = self.types;
        match &e.kind {
            ExprKind::Assign { target, .. } | ExprKind::IncDec { target, .. } => match target {
                Target::Var(v) => out.vars.push(*v),
                Target::Field { id, object, .. } => {
                    out.writes = true;
                    out.calls |= t.setters.contains_key(id);
                    out.vars.extend(root(object));
                }
                Target::Index { object, index } => {
                    out.writes = true;
                    out.calls |= t.element_ops.contains_key(&index.id);
                    out.vars.extend(root(object));
                }
            },
            ExprKind::Call { callee, .. } => {
                out.calls = true;
                // (A struct's method can change it.)
                if let ExprKind::Member { object, .. } = &callee.kind {
                    out.vars.extend(root(object));
                }
            }
            ExprKind::New { .. }
            | ExprKind::CtorCall { .. }
            | ExprKind::SuperCall { .. }
            | ExprKind::Yield(_)
            | ExprKind::ForOf { .. }
            | ExprKind::Template { .. } => out.calls = true,
            _ => {}
        }
        out.calls |= t.op_calls.contains_key(&e.id)
            || t.getters.contains_key(&e.id)
            || t.reactive_writes.contains(&e.id)
            || t.cell_reads.contains_key(&e.id);
        e.for_each_child(&mut |c| self.effects(c, out));
    }
}
