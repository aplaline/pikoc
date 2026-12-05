//! Calls in top-level code that can reach a top-level binding before its declaration has run
//! (#439), for the `earlyUse` lint:
//!
//! ```ts
//! println(first())                  // `first` reads `names`, declared below: it panics
//! const names: string[] = ["a"]
//! function first(): string { return names[0] }
//! ```
//!
//! A call counts when the function, or one it calls directly (transitively), mentions the
//! binding. That's an over-approximation (the use may sit behind a condition), so it's a warning;
//! running it panics. Calls through closures, callbacks and methods aren't followed.

use crate::hir::{Block, Expr, ExprKind, FnId, GlobalId, Program, Stmt, Target, Var};
use pikoc_diag::Span;
use std::collections::{HashMap, HashSet};

/// A top-level call that can use `global` before its declaration (at `decl`) runs.
#[derive(Clone, Debug)]
pub struct EarlyUse {
    pub call: Span,
    pub callee: String,
    pub global: String,
    pub decl: Span,
}

fn stmt_span(s: &Stmt) -> Span {
    match s {
        Stmt::Let { span, .. } => *span,
        Stmt::Expr(e) => e.span,
    }
}

fn block_exprs<'a>(b: &'a Block, f: &mut dyn FnMut(&'a Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { init: Some(i), .. } | Stmt::Expr(i) => f(i),
            Stmt::Let { .. } => {}
        }
    }
    if let Some(t) = &b.tail {
        f(t);
    }
}

/// The globals `e` mentions and the functions it calls directly (not inside closures, which are
/// functions of their own).
fn scan(e: &Expr, globals: &mut HashSet<GlobalId>, calls: &mut Vec<(FnId, Span)>) {
    match &e.kind {
        ExprKind::Var(Var::Global(g))
        | ExprKind::Assign {
            target: Target::Var(Var::Global(g)),
            ..
        }
        | ExprKind::IncDec {
            target: Target::Var(Var::Global(g)),
            ..
        } => {
            globals.insert(*g);
        }
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Fn(id) = callee.kind {
                calls.push((id, e.span));
            }
        }
        _ => {}
    }
    e.for_each_child(&mut |c| scan(c, globals, calls));
}

pub fn early_uses(p: &Program) -> Vec<EarlyUse> {
    // Per file of top-level code: its statements, in order (the compiler's own, with empty spans,
    // left out).
    let mut by_file: Vec<Vec<&Stmt>> = Vec::new();
    for f in p.fns.iter().filter(|f| f.is_entry) {
        let mut index: HashMap<pikoc_diag::FileId, usize> = HashMap::new();
        for s in &f.body.stmts {
            let sp = stmt_span(s);
            if sp.start == sp.end {
                continue;
            }
            let i = *index.entry(sp.file).or_insert_with(|| {
                by_file.push(Vec::new());
                by_file.len() - 1
            });
            by_file[i].push(s);
        }
    }
    // The bindings declared after a statement that calls a function: the only ones a call can
    // reach early. (Usually none, and then there's nothing more to do.)
    let mut later: HashMap<GlobalId, (usize, usize)> = HashMap::new();
    for (fi, stmts) in by_file.iter().enumerate() {
        let mut called = false;
        for (si, s) in stmts.iter().enumerate() {
            let mut calls = Vec::new();
            match s {
                Stmt::Let { init: Some(e), .. } | Stmt::Expr(e) => {
                    scan(e, &mut HashSet::new(), &mut calls)
                }
                Stmt::Let { .. } => {}
            }
            called |= !calls.is_empty();
            // (Its own initializer's calls count: `const x = f()` with `f` reading `x`.)
            if let Stmt::Let {
                var: Var::Global(g),
                ..
            } = s
                && called
            {
                later.insert(*g, (fi, si));
            }
        }
    }
    if later.is_empty() {
        return Vec::new();
    }
    // What each function reaches: the candidates it mentions, then (to a fixpoint) those of the
    // functions it calls.
    let n = p.fns.len();
    let mut reach: Vec<HashSet<GlobalId>> = vec![HashSet::new(); n];
    let mut callees: Vec<Vec<FnId>> = vec![Vec::new(); n];
    for (i, f) in p.fns.iter().enumerate() {
        if f.is_entry {
            continue;
        }
        let mut gs = HashSet::new();
        let mut calls = Vec::new();
        block_exprs(&f.body, &mut |e| scan(e, &mut gs, &mut calls));
        reach[i] = gs.into_iter().filter(|g| later.contains_key(g)).collect();
        callees[i] = calls.into_iter().map(|(c, _)| c).collect();
    }
    loop {
        let mut changed = false;
        for i in 0..n {
            for c in callees[i].clone() {
                if c.0 as usize == i || c.0 as usize >= n {
                    continue;
                }
                let add: Vec<GlobalId> = reach[c.0 as usize]
                    .iter()
                    .filter(|g| !reach[i].contains(g))
                    .copied()
                    .collect();
                if !add.is_empty() {
                    reach[i].extend(add);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Each call before a binding's declaration that can reach it (the first such binding).
    let mut out = Vec::new();
    for (fi, stmts) in by_file.iter().enumerate() {
        for (si, s) in stmts.iter().enumerate() {
            let mut calls = Vec::new();
            match s {
                Stmt::Let { init: Some(e), .. } | Stmt::Expr(e) => {
                    scan(e, &mut HashSet::new(), &mut calls)
                }
                Stmt::Let { .. } => {}
            }
            for (id, span) in calls {
                let Some(r) = reach.get(id.0 as usize) else {
                    continue;
                };
                let first = r
                    .iter()
                    .filter_map(|g| later.get(g).map(|at| (at, *g)))
                    .filter(|((f, at), _)| *f == fi && *at >= si)
                    .min_by_key(|(at, _)| **at);
                if let Some((_, g)) = first {
                    let b = p.global(g);
                    out.push(EarlyUse {
                        call: span,
                        callee: p.func(id).name.clone(),
                        global: b.name.clone(),
                        decl: b.span,
                    });
                }
            }
        }
    }
    out
}
