//! Variables that code elsewhere can change (spec §2.4): what's known about `x` after `x != null`
//! ends at the next call when a closure (or, for a top-level `let`, any function) assigns `x`.

use crate::hir::{Block, FnId, LocalId, Program, Stmt, Var};
use std::collections::{HashMap, HashSet};

/// Per function, the variables it names that other code may assign while a call it makes runs.
pub fn shared_vars(p: &Program) -> Vec<HashSet<Var>> {
    // Where a captured variable is declared, through every closure around the one naming it.
    let captures: Vec<HashMap<LocalId, (FnId, LocalId)>> = p
        .fns
        .iter()
        .map(|f| {
            f.closure
                .iter()
                .flat_map(|c| c.captures.iter().map(|k| (k.inner, (c.parent, k.outer))))
                .collect()
        })
        .collect();
    let root = |f: FnId, v: Var| -> (FnId, Var) {
        let Var::Local(mut l) = v else {
            return (p.entry, v);
        };
        let mut f = f;
        while let Some((parent, outer)) = captures[f.0 as usize].get(&l) {
            (f, l) = (*parent, *outer);
        }
        (f, Var::Local(l))
    };
    let mut assigned_in: HashMap<(FnId, Var), HashSet<FnId>> = HashMap::new();
    for (i, f) in p.fns.iter().enumerate() {
        let id = FnId(i as u32);
        let mut vars = Vec::new();
        block_assigned(&f.body, &mut vars);
        for d in f.defaults.iter().flatten() {
            d.assigned_vars(&mut vars);
        }
        for v in vars {
            assigned_in.entry(root(id, v)).or_default().insert(id);
        }
    }
    let globals: Vec<Var> = assigned_in
        .keys()
        .map(|(_, v)| *v)
        .filter(|v| matches!(v, Var::Global(_)))
        .collect();
    p.fns
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let id = FnId(i as u32);
            let named = (0..f.locals.len() as u32)
                .map(|l| Var::Local(LocalId(l)))
                .chain(globals.iter().copied());
            named
                .filter(|v| {
                    let (owner, r) = root(id, *v);
                    let Some(by) = assigned_in.get(&(owner, r)) else {
                        return false;
                    };
                    // Another function; or this one, running again within the call, where the
                    // variable isn't its own (a generator's or `async` function's step runs
                    // once at a time).
                    by.iter()
                        .any(|g| *g != id || (owner != id && !f.generator && !f.is_entry))
                })
                .collect()
        })
        .collect()
}

fn block_assigned(b: &Block, out: &mut Vec<Var>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { init: Some(e), .. } | Stmt::Expr(e) => e.assigned_vars(out),
            Stmt::Let { .. } => {}
        }
    }
    if let Some(t) = &b.tail {
        t.assigned_vars(out);
    }
}
