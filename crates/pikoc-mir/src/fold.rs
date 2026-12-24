//! Constant folding (spec §11.1): pure arithmetic over constants is evaluated at compile time,
//! and constants flow through locals and globals that are only ever assigned that constant
//! (`const KB = 1 << 10` makes `KB` the constant `1024` everywhere).
//!
//! An operation that would panic at run time (overflow, division by zero, a bad shift or
//! conversion) is a compile error instead, also in code that never runs (decision 219).

use crate::eval::{self, Prim, Scalar};
use crate::mir::{
    Base, BinOp, BlockId, Callee, Const, Function, Local, Operand, Place, Program, Proj, Rvalue,
    Statement, Terminator,
};
use pikoc_diag::{Diagnostic, Span, codes};
use std::collections::{HashMap, HashSet};

/// Folds the whole program in place; reports operations that always panic.
pub fn fold_program(p: &mut Program) -> Vec<Diagnostic> {
    let mut cx = Folder {
        globals: HashMap::new(),
        diags: Vec::new(),
        reported: HashSet::new(),
    };
    // Folding a function can make a global constant, or a function return a constant (a
    // call of it is then that constant, #55), which other functions then use.
    loop {
        for f in &mut p.fns {
            cx.function(f);
        }
        let globals = constant_globals(p);
        let consts = constant_functions(p);
        let calls = inline_constant_calls(p, &consts);
        if globals.len() == cx.globals.len() && calls == 0 {
            break;
        }
        cx.globals = globals;
    }
    for f in &mut p.fns {
        remove_dead_constants(f);
    }
    cx.diags
}

struct Folder {
    /// Globals whose every write stores this constant.
    globals: HashMap<u32, Const>,
    diags: Vec<Diagnostic>,
    reported: HashSet<Span>,
}

impl Folder {
    fn function(&mut self, f: &mut Function) {
        let mut single = single_def_locals(f);
        let mut known: HashMap<Local, Const> = HashMap::new();
        // Struct values of constants (#55): a field of one is that constant.
        let mut aggs: HashMap<Local, Vec<Const>> = HashMap::new();
        // Blocks aren't in execution order (loops), so iterate until nothing new is known.
        loop {
            let before = (known.len(), aggs.len());
            for b in &mut f.blocks {
                for st in &mut b.stmts {
                    st.rvalue.for_each_operand(&mut |o| field_of(o, &aggs));
                    self.statement(st, &known);
                    if let (Base::Local(l), true, Rvalue::Use(Operand::Const(c))) =
                        (st.place.base, st.place.proj.is_empty(), &st.rvalue)
                        && single.contains(&l)
                        && (scalar(c).is_some() || matches!(c, Const::Str(_)))
                    {
                        known.insert(l, c.clone());
                    }
                    if let (Base::Local(l), true, Rvalue::Aggregate(_, ops)) =
                        (st.place.base, st.place.proj.is_empty(), &st.rvalue)
                        && single.contains(&l)
                        && ops.iter().all(|o| matches!(o, Operand::Const(c) if scalar(c).is_some() || matches!(c, Const::Str(_))))
                    {
                        let cs = ops
                            .iter()
                            .map(|o| match o {
                                Operand::Const(c) => c.clone(),
                                _ => unreachable!("checked"),
                            })
                            .collect();
                        aggs.insert(l, cs);
                    }
                    // (A copy of one, `const s = Size { … }`.)
                    if let (Base::Local(l), true, Rvalue::Use(Operand::Copy(src))) =
                        (st.place.base, st.place.proj.is_empty(), &st.rvalue)
                        && single.contains(&l)
                        && let (Base::Local(from), true) = (src.base, src.proj.is_empty())
                        && let Some(cs) = aggs.get(&from).cloned()
                    {
                        aggs.insert(l, cs);
                    }
                }
                b.term.for_each_operand(&mut |o| {
                    field_of(o, &aggs);
                    self.substitute(o, &known)
                });
                if let Terminator::Branch {
                    cond: Operand::Const(Const::Bool(c)),
                    then,
                    else_,
                } = b.term
                {
                    b.term = Terminator::Goto(if c { then } else { else_ });
                }
                if let Terminator::Switch {
                    value: Operand::Const(Const::Int(v, _)),
                    cases,
                    otherwise,
                } = &b.term
                {
                    let to = cases
                        .iter()
                        .find(|c| c.0 as i128 == *v)
                        .map_or(*otherwise, |c| c.1);
                    b.term = Terminator::Goto(to);
                }
            }
            // Folded branches can leave code unreachable, and its assignments then no longer
            // count (a short-circuit `&&` of constants).
            if clear_unreachable(f) {
                single = single_def_locals(f);
            } else if (known.len(), aggs.len()) == before {
                break;
            }
        }
    }

    fn substitute(&self, o: &mut Operand, known: &HashMap<Local, Const>) {
        let Operand::Copy(place) = o else { return };
        if !place.proj.is_empty() {
            return;
        }
        let c = match place.base {
            Base::Local(l) => known.get(&l),
            Base::Global(g) => self.globals.get(&g.0),
            Base::Deref(_) => None,
        };
        if let Some(c) = c {
            *o = Operand::Const(c.clone());
        }
    }

    fn statement(&mut self, st: &mut Statement, known: &HashMap<Local, Const>) {
        st.rvalue
            .for_each_operand(&mut |o| self.substitute(o, known));
        // Strings (#55): `"a" + "b"`, and the string forms of integers, `bool`s and `char`s (as
        // `println` shows them; floats are left to the runtime's formatting).
        let text = match &st.rvalue {
            Rvalue::Binary(
                BinOp::Add,
                Operand::Const(Const::Str(a)),
                Operand::Const(Const::Str(b)),
            ) => Some(format!("{a}{b}")),
            Rvalue::ToStr(Operand::Const(c)) => match c {
                Const::Int(v, _) => Some(v.to_string()),
                Const::Bool(b) => Some(b.to_string()),
                Const::Char(c) => Some(c.to_string()),
                Const::Str(s) => Some(s.clone()),
                _ => None,
            },
            _ => None,
        };
        if let Some(t) = text {
            st.rvalue = Rvalue::Use(Operand::Const(Const::Str(t)));
            return;
        }
        // Checks of constants (#55): a bounds check, and whether checked arithmetic overflows
        // (as the interpreter decides it: the exact result outside the type's range).
        let flag = match &st.rvalue {
            Rvalue::InBounds(
                Operand::Const(Const::Int(i, _)),
                Operand::Const(Const::Int(n, _)),
            ) => Some(0 <= *i && i < n),
            Rvalue::Overflows(
                op,
                Operand::Const(Const::Int(a, it)),
                Operand::Const(Const::Int(b, _)),
            ) => {
                let exact = match op {
                    BinOp::Add => a.checked_add(*b),
                    BinOp::Sub => a.checked_sub(*b),
                    _ => a.checked_mul(*b),
                };
                Some(!exact.is_some_and(|v| it.contains(v)))
            }
            _ => None,
        };
        if let Some(b) = flag {
            st.rvalue = Rvalue::Use(Operand::Const(Const::Bool(b)));
            return;
        }
        let folded = match &st.rvalue {
            Rvalue::Binary(op, Operand::Const(a), Operand::Const(b)) => {
                match (scalar(a), scalar(b), Prim::of(&a.ty())) {
                    (Some(x), Some(y), Some(t)) => Some(eval::binary(*op, x, y, t)),
                    _ => None,
                }
            }
            Rvalue::Unary(op, Operand::Const(a)) => match (scalar(a), Prim::of(&a.ty())) {
                (Some(x), Some(t)) => Some(eval::unary(*op, x, t)),
                _ => None,
            },
            Rvalue::Cast(Operand::Const(a), to) => match (scalar(a), Prim::of(&to.erase())) {
                (Some(x), Some(t)) => eval::cast(x, t),
                _ => None,
            },
            _ => None,
        };
        match folded {
            Some(Ok(v)) => {
                if let Some(c) = to_const(v, &result_ty(&st.rvalue)) {
                    st.rvalue = Rvalue::Use(Operand::Const(c));
                }
            }
            Some(Err(msg)) => {
                if let Some(span) = st.loc.span
                    && self.reported.insert(span)
                {
                    self.diags.push(
                        Diagnostic::error(
                            codes::CONST_PANIC,
                            format!("this constant expression always panics: {msg}"),
                        )
                        .primary(span, "evaluated at compile time"),
                    );
                }
            }
            None => {}
        }
    }
}

/// `s.field` of a local holding a struct value of constants: that constant (#55).
fn field_of(o: &mut Operand, aggs: &HashMap<Local, Vec<Const>>) {
    let Operand::Copy(place) = o else { return };
    if let (Base::Local(l), [Proj::Field(i)]) = (place.base, place.proj.as_slice())
        && let Some(c) = aggs.get(&l).and_then(|cs| cs.get(*i as usize))
    {
        *o = Operand::Const(c.clone());
    }
}

/// Functions that return a constant and do nothing else (#55): no parameters, and one block
/// that only gives locals constants and returns one.
fn constant_functions(p: &Program) -> HashMap<usize, Const> {
    let mut out = HashMap::new();
    for (i, f) in p.fns.iter().enumerate() {
        if !f.params.is_empty() || f.blocks.is_empty() {
            continue;
        }
        // From the entry, through `goto`s, to a `return` of a constant, with no effects on the
        // way (folded calls leave `goto`s behind).
        let mut b = &f.blocks[0];
        for _ in 0..f.blocks.len() {
            // (Locals given constants, copies of locals, or struct values of constants.)
            let pure = b.stmts.iter().all(|st| {
                matches!(st.place.base, Base::Local(_))
                    && st.place.proj.is_empty()
                    && match &st.rvalue {
                        Rvalue::Use(Operand::Const(_)) => true,
                        Rvalue::Use(Operand::Copy(p)) => {
                            matches!(p.base, Base::Local(_)) && p.proj.is_empty()
                        }
                        Rvalue::Aggregate(_, ops) => {
                            ops.iter().all(|o| matches!(o, Operand::Const(_)))
                        }
                        _ => false,
                    }
            });
            if !pure {
                break;
            }
            match &b.term {
                Terminator::Goto(next) => b = &f.blocks[next.0 as usize],
                Terminator::Return(Some(Operand::Const(c)))
                    if scalar(c).is_some() || matches!(c, Const::Str(_)) =>
                {
                    out.insert(i, c.clone());
                    break;
                }
                _ => break,
            }
        }
    }
    out
}

/// Replaces calls of constant functions by their constant; how many.
fn inline_constant_calls(p: &mut Program, consts: &HashMap<usize, Const>) -> usize {
    let mut n = 0;
    for f in &mut p.fns {
        for b in &mut f.blocks {
            let Terminator::Call {
                callee: Callee::Fn(id),
                args,
                dest,
                next,
                loc,
            } = &b.term
            else {
                continue;
            };
            let Some(c) = consts.get(&(id.0 as usize)) else {
                continue;
            };
            if !args.is_empty() {
                continue;
            }
            if let Some(d) = dest {
                b.stmts.push(Statement {
                    place: d.clone(),
                    rvalue: Rvalue::Use(Operand::Const(c.clone())),
                    loc: *loc,
                });
            }
            b.term = Terminator::Goto(*next);
            n += 1;
        }
    }
    n
}

/// The type of a foldable rvalue's result.
fn result_ty(rv: &Rvalue) -> pikoc_sema::Ty {
    match rv {
        Rvalue::Binary(op, ..) if op.is_comparison() => pikoc_sema::Ty::Bool,
        Rvalue::Binary(_, Operand::Const(a), _) | Rvalue::Unary(_, Operand::Const(a)) => a.ty(),
        Rvalue::Cast(_, t) => t.erase(),
        _ => unreachable!("not a folded rvalue"),
    }
}

fn scalar(c: &Const) -> Option<Scalar> {
    Some(match c {
        Const::Int(v, _) => Scalar::Int(*v),
        Const::Float(v, _) => Scalar::Float(*v),
        Const::Bool(b) => Scalar::Bool(*b),
        Const::Char(c) => Scalar::Char(*c),
        _ => return None,
    })
}

fn to_const(v: Scalar, ty: &pikoc_sema::Ty) -> Option<Const> {
    Some(match (v, Prim::of(ty)?) {
        (Scalar::Int(x), Prim::Int(it)) => Const::Int(x, it),
        (Scalar::Float(x), Prim::Float(ft)) => Const::Float(x, ft),
        (Scalar::Bool(b), Prim::Bool) => Const::Bool(b),
        (Scalar::Char(c), Prim::Char) => Const::Char(c),
        _ => return None,
    })
}

/// Locals (not parameters) assigned exactly once, as a whole, whose address is never taken.
fn single_def_locals(f: &Function) -> HashSet<Local> {
    let mut defs: HashMap<Local, u32> = HashMap::new();
    let mut blocked: HashSet<Local> = f.params.iter().copied().collect();
    let block_writes = |p: &Place, blocked: &mut HashSet<Local>| {
        if let Base::Local(l) = p.base {
            blocked.insert(l);
        }
    };
    for b in &f.blocks {
        for st in &b.stmts {
            match st.place.base {
                Base::Local(l) if st.place.proj.is_empty() => *defs.entry(l).or_default() += 1,
                _ => block_writes(&st.place, &mut blocked),
            }
            if let Some(p) = st.rvalue.referenced() {
                block_writes(p, &mut blocked);
            }
        }
        if let Terminator::Call {
            dest: Some(dest), ..
        } = &b.term
        {
            block_writes(dest, &mut blocked);
        }
    }
    defs.into_iter()
        .filter(|(l, n)| *n == 1 && !blocked.contains(l))
        .map(|(l, _)| l)
        .collect()
}

/// Globals whose every write (in any function) stores the same scalar constant.
fn constant_globals(p: &Program) -> HashMap<u32, Const> {
    let mut value: HashMap<u32, Option<Const>> = HashMap::new();
    let spoil = |g: u32, value: &mut HashMap<u32, Option<Const>>| {
        value.insert(g, None);
    };
    for f in &p.fns {
        for b in &f.blocks {
            for st in &b.stmts {
                if let Base::Global(g) = st.place.base {
                    match (&st.rvalue, st.place.proj.is_empty()) {
                        (Rvalue::Use(Operand::Const(c)), true)
                            if scalar(c).is_some() || matches!(c, Const::Str(_)) =>
                        {
                            let e = value.entry(g.0).or_insert_with(|| Some(c.clone()));
                            // (`-0.0 == 0.0`, but they aren't the same value.)
                            let same = match (e.as_ref(), c) {
                                (Some(Const::Float(a, _)), Const::Float(b, _)) => {
                                    a.to_bits() == b.to_bits()
                                }
                                (e, c) => e == Some(c),
                            };
                            if !same {
                                *e = None;
                            }
                        }
                        _ => spoil(g.0, &mut value),
                    }
                }
                if let Some(Place {
                    base: Base::Global(g),
                    ..
                }) = st.rvalue.referenced()
                {
                    spoil(g.0, &mut value);
                }
            }
            if let Terminator::Call {
                dest:
                    Some(Place {
                        base: Base::Global(g),
                        ..
                    }),
                ..
            } = &b.term
            {
                spoil(g.0, &mut value);
            }
        }
    }
    value
        .into_iter()
        .filter_map(|(g, c)| Some((g, c?)))
        .collect()
}

/// Drops `_l = const …` when nothing reads `_l` any more.
fn remove_dead_constants(f: &mut Function) {
    let mut used: HashSet<Local> = f.params.iter().copied().collect();
    let note = |p: &Place, used: &mut HashSet<Local>| used.extend(p.locals());
    for b in &mut f.blocks {
        for st in &mut b.stmts {
            // The destination counts unless it's a whole local.
            if !(matches!(st.place.base, Base::Local(_)) && st.place.proj.is_empty()) {
                note(&st.place, &mut used);
            }
            if let Some(p) = st.rvalue.referenced() {
                note(p, &mut used);
            }
            st.rvalue.for_each_operand(&mut |o| {
                if let Operand::Copy(p) = o {
                    used.extend(p.locals());
                }
            });
        }
        if let Terminator::Call { dest: Some(d), .. } = &b.term {
            note(d, &mut used);
        }
        b.term.for_each_operand(&mut |o| {
            if let Operand::Copy(p) = o {
                used.extend(p.locals());
            }
        });
    }
    for b in &mut f.blocks {
        b.stmts.retain(|st| {
            !matches!(
                (&st.place.base, st.place.proj.is_empty(), &st.rvalue),
                (Base::Local(l), true, Rvalue::Use(Operand::Const(_))) if !used.contains(l)
            )
        });
    }
}

/// Empties the blocks no path from the entry reaches; whether any were emptied.
fn clear_unreachable(f: &mut Function) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut work = vec![0usize];
    while let Some(b) = work.pop() {
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        let next: Vec<BlockId> = match &f.blocks[b].term {
            Terminator::Goto(t) | Terminator::Unguard(t) => vec![*t],
            Terminator::Branch { then, else_, .. } => vec![*then, *else_],
            Terminator::Switch {
                cases, otherwise, ..
            } => cases.iter().map(|c| c.1).chain([*otherwise]).collect(),
            Terminator::Call { next, .. } => vec![*next],
            Terminator::Guard { body, handler } => vec![*body, *handler],
            Terminator::Return(_)
            | Terminator::TailCall { .. }
            | Terminator::Panic { .. }
            | Terminator::Resume
            | Terminator::Uncaught { .. }
            | Terminator::Unreachable => vec![],
        };
        work.extend(next.into_iter().map(|t| t.0 as usize));
    }
    let mut changed = false;
    for (b, reached) in f.blocks.iter_mut().zip(seen) {
        if !reached && !(b.stmts.is_empty() && matches!(b.term, Terminator::Unreachable)) {
            b.stmts.clear();
            b.term = Terminator::Unreachable;
            changed = true;
        }
    }
    changed
}
