//! Lowering from the typed HIR to MIR.
//!
//! Expressions lower to operands, emitting statements into the current block. Code after a
//! diverging expression (`return`, `break`, `panic`, …) goes into a fresh block with no
//! predecessors, which keeps lowering simple; such blocks end in `unreachable`.

use crate::mir::{
    self, BlockId, Callee, Const, Loc, Local, LocalDecl, Operand, Place, Rvalue, Terminator, panics,
};
use pikoc_diag::{Diagnostic, SourceMap, Span, codes};
use pikoc_sema::hir::{self, Builtin, Expr, ExprKind, FnId, Stmt, Var};
use pikoc_sema::ty::{EnumId, LitVal, StructId};
use pikoc_sema::{FnSig, IntTy, Ty, Types};
use pikoc_syntax::ast;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

/// A defaulted argument is an `Undef` of the parameter's declared type, which in a generic
/// class's method still names the class's type parameters (`QueuingStrategy<T>`, #63): give it
/// the type the called instance's parameter has.
fn fix_default_arg_types(fns: &mut [mir::Function]) {
    let param_tys: Vec<Vec<Ty>> = fns
        .iter()
        .map(|f| f.params.iter().map(|p| f.local_ty(*p).clone()).collect())
        .collect();
    for f in fns.iter_mut() {
        for b in &mut f.blocks {
            if let Terminator::Call {
                callee: Callee::Fn(id),
                args,
                ..
            } = &mut b.term
                && let Some(ps) = param_tys.get(id.0 as usize)
            {
                for (a, p) in args.iter_mut().zip(ps) {
                    if let Operand::Const(Const::Undef(t)) = a
                        && t != p
                    {
                        *t = p.clone();
                    }
                }
            }
        }
    }
}

pub fn lower(
    program: &hir::Program,
    types: &Types,
    sources: &SourceMap,
    file_id: pikoc_diag::FileId,
) -> (mir::Program, Vec<Diagnostic>) {
    let file = sources.file(file_id);
    let (early_globals, late_globals) = early_globals(program);
    let mut cx = Cx {
        program,
        types,
        file_id,
        sources,
        loc_files: RefCell::new(vec![file_id]),
        diags: Vec::new(),
        reported: HashSet::new(),
        itables: Vec::new(),
        itable_tags: Vec::new(),
        instances: Vec::new(),
        cur_subst: Vec::new(),
        fn_values: Vec::new(),
        bound_values: Vec::new(),
        padded_values: Vec::new(),
        cur_mir: FnId(0),
        gen_frames: HashMap::new(),
        skip_files: program.workers.iter().copied().collect(),
        inline_entry: false,
        synths: Vec::new(),
        synth_globals: Vec::new(),
        early_globals,
        late_globals,
        unknown_tags: Vec::new(),
        export_items: Vec::new(),
    };
    // Generic functions get a placeholder; their instances are lowered on demand.
    let mut fns: Vec<mir::Function> = (0..program.fns.len())
        .map(|i| {
            let id = FnId(i as u32);
            // Methods and constructors of generic types are generic too (in the type's
            // parameters), but static initializers aren't.
            if !in_generic_context(program, id) {
                cx.cur_mir = id;
                cx.function(id)
            } else {
                mir::Function {
                    name: program.func(id).name.clone(),
                    library: true,
                    track_caller: false,
                    params: Vec::new(),
                    ret: Ty::Void,
                    locals: Vec::new(),
                    blocks: vec![mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: Vec::new(),
                        term: Terminator::Unreachable,
                    }],
                }
            }
        })
        .collect();
    // Each worker's thread starts in a copy of the entry's code: the library modules' parts,
    // then its own module's (spec §10.2).
    let mut worker_fns = Vec::new();
    for (k, w) in program.workers.iter().enumerate() {
        cx.skip_files = program
            .workers
            .iter()
            .copied()
            .filter(|f| f != w)
            .chain([file_id])
            .collect();
        cx.cur_mir = FnId(u32::MAX - k as u32);
        let mut f = cx.function(program.entry);
        f.name = format!("<worker {}>", k + 1);
        worker_fns.push(f);
    }
    // Inline workers (`new Worker(f)`) start in the library modules' code, then wait for the
    // function to serve.
    if program.uses_inline_workers {
        cx.skip_files = program.workers.iter().copied().chain([file_id]).collect();
        cx.inline_entry = true;
        cx.cur_mir = FnId(u32::MAX - program.workers.len() as u32);
        let mut f = cx.function(program.entry);
        f.name = "<inline worker>".into();
        cx.inline_entry = false;
        worker_fns.push(f);
    }
    cx.skip_files.clear();
    // Monomorphization: each instance is the generic body seen through substituted types.
    // Show functions may need more instances and the other way round.
    // The `@export` wrappers (synthesized, so what they convert with gets instantiated).
    let pending_exports = register_exports(&mut cx);
    let mut next = 0;
    let mut synth_fns: Vec<mir::Function> = Vec::new();
    // `unknown` tests list the types that went into `unknown` (#53): they're built again once
    // everything else is, until that list stops growing.
    let mut tests_saw: Option<usize> = None;
    loop {
        while next < cx.instances.len() || synth_fns.len() < cx.synths.len() {
            if next == cx.instances.len() {
                cx.cur_subst = Vec::new();
                let (what, id) = cx.synths[synth_fns.len()].clone();
                synth_fns.push(cx.synth_function(&what, id));
                continue;
            }
            let (id, subst) = cx.instances[next].clone();
            // The instance's types are the generic ones with `subst` applied as they're read
            // (`Cx::sig`, `expr_ty`, …): copying the whole program's tables per substitution, as
            // lowering once did, took gigabytes for large programs (#134).
            cx.cur_subst = subst.clone();
            cx.cur_mir = FnId((program.fns.len() + next) as u32);
            let mut f = cx.function(id);
            // `max<i64>`, `Stack<string>.push`, `Box<i64>.map<string>`.
            let hir = program.func(id);
            let shown = |args: &[Ty]| {
                let parts: Vec<String> = args.iter().map(|t| t.to_string()).collect();
                format!("<{}>", parts.join(", "))
            };
            let own = subst
                .iter()
                .find(|(o, _)| *o == id.0)
                .map(|(_, a)| shown(a));
            let ty = subst.iter().find(|(o, _)| *o != id.0);
            f.name = match (ty, hir.owner) {
                (Some((_, a)), Some(sid)) => {
                    let tname = &program.struct_def(sid).name;
                    let method = hir.name.rsplit('.').next().unwrap_or(&hir.name);
                    format!("{tname}{}.{method}{}", shown(a), own.unwrap_or_default())
                }
                _ => format!("{}{}", hir.name, own.unwrap_or_default()),
            };
            fns.push(f);
            next += 1;
        }
        let tests: Vec<usize> = (0..cx.synths.len())
            .filter(|k| {
                matches!(
                    cx.synths[*k].0,
                    Synth::UnknownTest(_) | Synth::UnknownName | Synth::Same(Ty::Unknown)
                )
            })
            .collect();
        if tests.is_empty() || tests_saw == Some(cx.unknown_tags.len()) {
            break;
        }
        tests_saw = Some(cx.unknown_tags.len());
        for k in tests {
            cx.cur_subst = Vec::new();
            let (what, id) = cx.synths[k].clone();
            synth_fns[k] = cx.synth_function(&what, id);
        }
    }
    cx.cur_subst = Vec::new();
    let mut worker_entries: Vec<FnId> = (0..worker_fns.len())
        .map(|i| FnId((fns.len() + i) as u32))
        .collect();
    let inline_worker_entry = program
        .uses_inline_workers
        .then(|| worker_entries.pop().expect("pushed"));
    fns.extend(worker_fns);
    // The synthesized functions come last; calls of them get their real ids.
    let first_synth = fns.len() as u32;
    if !synth_fns.is_empty() {
        let first = first_synth;
        fns.extend(synth_fns);
        for f in &mut fns {
            for b in &mut f.blocks {
                if let Terminator::Call {
                    callee: Callee::Fn(id),
                    ..
                } = &mut b.term
                    && id.0 >= SYNTH_BASE
                    && id.0 < SYNTH_BASE + cx.synths.len() as u32
                {
                    *id = FnId(first + id.0 - SYNTH_BASE);
                }
            }
        }
    }
    // A generator's environment also holds its frame: start in state 0, locals unset.
    for f in &mut fns {
        for b in &mut f.blocks {
            for st in &mut b.stmts {
                if let Rvalue::Closure(id, ops) = &mut st.rvalue
                    && let Some(slots) = cx.gen_frames.get(id)
                {
                    ops.push(Operand::Const(Const::Int(0, IntTy::I64)));
                    ops.extend(
                        slots[1..]
                            .iter()
                            .map(|t| Operand::Const(Const::Undef(t.clone()))),
                    );
                }
            }
        }
    }
    fix_default_arg_types(&mut fns);
    cx.build_fn_values(&mut fns);
    let itables = cx.build_itables(&mut fns);
    let globals = program
        .globals
        .iter()
        .zip(&types.globals)
        .map(|(g, t)| mir::GlobalDecl {
            name: g.name.clone(),
            ty: t.clone(),
            span: Some(g.span),
        })
        .chain(
            cx.synth_globals
                .iter()
                .map(|(_, name, ty)| mir::GlobalDecl {
                    name: name.clone(),
                    ty: ty.clone(),
                    span: None,
                }),
        )
        .collect();
    let structs = program
        .structs
        .iter()
        .map(|s| mir::StructLayout {
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect(),
            weak: s.fields.iter().map(|f| f.weak).collect(),
            ephemeron: s.fields.iter().map(|f| f.ephemeron).collect(),
            is_class: s.is_class,
            meta: mir::ClassMeta {
                base: s.base,
                base_args: s.base_args.clone(),
                vtable: s.vtable.clone(),
            },
        })
        .collect();
    let enums = program
        .enums
        .iter()
        .map(|e| mir::EnumLayout {
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|v| mir::VariantLayout {
                    name: v.name.clone(),
                    fields: v
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect(),
                    has_parens: v.has_parens,
                })
                .collect(),
        })
        .collect();
    let exports = exports_of(&cx, pending_exports, first_synth);
    check_externs(program, types, file_id, &mut cx.diags);
    // C variadic externs and the wrappers of their calls (`Synth::CVariadic`, which come
    // last: `first_synth` on).
    let mut c_variadic: Vec<(FnId, usize)> = Vec::new();
    let mut externs: Vec<(FnId, String)> = Vec::new();
    for e in &program.externs {
        externs.push((e.func, e.symbol.clone()));
        if program.func(e.func).c_variadic {
            c_variadic.push((e.func, types.sigs[e.func.0 as usize].params.len()));
        }
    }
    for (k, (what, _)) in cx.synths.iter().enumerate() {
        if let Synth::CVariadic(f, _) = what {
            let id = FnId(first_synth + k as u32);
            let symbol = program
                .externs
                .iter()
                .find(|e| e.func == *f)
                .map(|e| e.symbol.clone())
                .expect("an extern");
            externs.push((id, symbol));
            c_variadic.push((id, types.sigs[f.0 as usize].params.len()));
        }
    }
    let mut mir = mir::Program {
        c_variadic,
        exports,
        externs,
        links: program.links.clone(),
        file: file.name.clone(),
        files: cx
            .loc_files
            .borrow()
            .iter()
            .map(|f| sources.file(*f).name.clone())
            .collect(),
        fns,
        entry: program.entry,
        worker_entries,
        inline_worker_entry,
        globals,
        structs,
        enums,
        itables,
        itable_tags: std::mem::take(&mut cx.itable_tags),
        sources: Vec::new(),
    };
    erase_program(&mut mir);
    drop_unused_exit_hook(&mut mir);
    cx.diags.extend(crate::fold::fold_program(&mut mir));
    (mir, cx.diags)
}

/// Why `t` can't cross to JavaScript (spec §12.3): numbers, `bool`, `string`, structs of
/// those (copied as plain objects) and classes (handles) can.
/// Decorators kept for reflection: each one's name and its arguments' source text.
type Decorators = Vec<(String, Vec<String>)>;

/// The errors lowering finds in the signatures of `extern "C"` and `@export` functions,
/// without lowering anything: for front ends that stop before MIR (the linter).
pub fn check_signatures(
    program: &hir::Program,
    types: &Types,
    file_id: pikoc_diag::FileId,
) -> Vec<Diagnostic> {
    let mut diags: Vec<Diagnostic> = program
        .exports
        .iter()
        .filter_map(|e| export_problem(program, e, &types.sigs[e.func.0 as usize]))
        .collect();
    check_externs(program, types, file_id, &mut diags);
    diags
}

/// What an `extern "C"` function may take and return (spec §12.1): numbers, `bool`, pointers
/// (callbacks too), `@pod` structs (by value, through a C shim; not with C's `...`) and, as
/// parameters, `string` (a temporary C string). The core library's externs may return a pikoc
/// `string` from the runtime.
fn check_externs(
    p: &hir::Program,
    types: &Types,
    file_id: pikoc_diag::FileId,
    diags: &mut Vec<Diagnostic>,
) {
    for e in &p.externs {
        let f = p.func(e.func);
        let sig = &types.sigs[e.func.0 as usize];
        let core = f.span.file != file_id && f.name.starts_with("pikoc_");
        let pod = |sid: &StructId| {
            p.struct_def(*sid)
                .decorators
                .iter()
                .any(|(d, _)| d == "pod")
        };
        // (A callback's own signature has no shim: structs go by pointer there.)
        let by_value = |t: &Ty| matches!(t, Ty::Struct(..));
        let ok = |t: &Ty, ret: bool| match t {
            Ty::Ref(inner) => match &**inner {
                Ty::Fn(ps, r, _) => !ps.iter().any(by_value) && !by_value(r),
                _ => true,
            },
            Ty::Int(_) | Ty::Float(_) | Ty::Bool => true,
            Ty::Struct(sid, _, args) => args.is_empty() && pod(sid) && !f.c_variadic,
            Ty::Nullable(t) => matches!(**t, Ty::Ref(_)),
            Ty::Str => !ret || core,
            Ty::Void => ret,
            _ => false,
        };
        let bad = sig
            .params
            .iter()
            .find(|t| !ok(t, false))
            .or_else(|| (!ok(&sig.ret, true)).then_some(&sig.ret));
        if let Some(t) = bad {
            let hint = if *t == Ty::Str {
                "return `ptr<u8>` and copy it with `string.fromC(p)`"
            } else if matches!(t, Ty::Ref(_)) {
                "a callback takes and returns structs by pointer (`ptr<T>`)"
            } else if matches!(t, Ty::Struct(..)) && f.c_variadic {
                "a C variadic function takes structs by pointer"
            } else if matches!(t, Ty::Struct(..)) {
                "a struct crosses to C by value when it's a `@pod struct`"
            } else {
                "C takes numbers, `bool`, pointers, strings and `@pod` structs"
            };
            diags.push(
                Diagnostic::error(
                    codes::EXPORT_TYPE,
                    format!("`{}` can't have `{t}` in a C signature", f.name),
                )
                .primary(f.name_span, "declared here")
                .help(hint),
            );
        }
    }
}

/// Why the `@export` function `e` (of signature `sig`) can't cross to C or JavaScript, if it
/// can't (spec §12.4).
fn export_problem(p: &hir::Program, e: &hir::Export, sig: &FnSig) -> Option<Diagnostic> {
    let f = p.func(e.func);
    let mut bad = Vec::new();
    // (JavaScript gets an exception as one, #77.)
    if !f.throws.is_empty() && e.abi == hir::ExportAbi::C {
        bad.push("it throws: a function exported to C has to catch its errors".to_string());
    }
    if e.abi == hir::ExportAbi::C {
        // C (spec §12.4): numbers, `bool`, pointers, strings (`const char *` in, a `char *` the
        // caller frees out) and `@pod` structs by value (through a C shim); #76.
        let pod = |t: &Ty| match t {
            Ty::Struct(sid, _, args) => {
                args.is_empty()
                    && p.struct_def(*sid)
                        .decorators
                        .iter()
                        .any(|(d, _)| d == "pod")
            }
            _ => false,
        };
        for t in sig.params.iter().chain(std::iter::once(&sig.ret)) {
            let ok = matches!(
                t,
                Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Ref(_) | Ty::Str
            ) || pod(t)
                || matches!(t, Ty::Nullable(p) if matches!(**p, Ty::Ref(_)))
                || (*t == Ty::Void && std::ptr::eq(t, &sig.ret));
            if !ok {
                bad.push(format!(
                    "`{t}` can't cross to C (numbers, `bool` and pointers can)"
                ));
            }
        }
    }
    if e.abi == hir::ExportAbi::Js {
        for t in &sig.params {
            if let Err(why) = js_cross(p, t) {
                bad.push(why);
            }
        }
        // (An async function's value resolves its JavaScript promise, #77.)
        match promise_args(p, &sig.ret) {
            Some((t, _)) if t != Ty::Void => {
                if let Err(why) = js_cross(p, &t) {
                    bad.push(format!("its promise's value: {why}"));
                }
            }
            Some(_) => {}
            None if sig.ret != Ty::Void => {
                if let Err(why) = js_cross(p, &sig.ret) {
                    bad.push(why);
                }
            }
            None => {}
        }
    }
    if f.rest || f.defaults.iter().any(Option::is_some) {
        bad.push("default and rest parameters can't be exported yet".into());
    }
    let why = bad.first()?;
    Some(
        Diagnostic::error(
            codes::EXPORT_TYPE,
            format!("`{}` can't be exported: {why}", e.name),
        )
        .primary(e.span, "exported here"),
    )
}

/// The `@export` functions that can cross (the others get their errors), and the members of
/// the classes JavaScript gets handles to: their wrappers, for linear memory and (JavaScript)
/// for WasmGC, as synthesized functions. Returns, per item, the two wrappers' ids.
fn register_exports(cx: &mut Cx) -> Vec<(FnId, Option<FnId>)> {
    let p = cx.program;
    for e in &p.exports {
        let sig = cx.types.sigs[e.func.0 as usize].clone();
        if let Some(d) = export_problem(p, e, &sig) {
            cx.diags.push(d);
            continue;
        }
        cx.export_items.push(ExportItem {
            func: e.func,
            abi: e.abi,
            name: e.name.clone(),
            span: e.span,
            member: None,
            array: None,
            promise_value: None,
            promise_key: None,
        });
    }
    // Handle classes (#77): what the JavaScript side reaches from the exports, members' types
    // included.
    let mut classes: Vec<StructId> = Vec::new();
    let mut k = 0;
    // (Through arrays, nullables and structs: they cross with handles in them.)
    fn note(p: &hir::Program, t: &Ty, classes: &mut Vec<StructId>, seen: &mut Vec<StructId>) {
        match t {
            Ty::Nullable(i) | Ty::Array(i) => note(p, i, classes, seen),
            Ty::Class(sid, _, args)
                if args.is_empty() && !classes.contains(sid) && promise_args(p, t).is_none() =>
            {
                classes.push(*sid);
            }
            Ty::Struct(sid, _, args) if args.is_empty() && !seen.contains(sid) => {
                seen.push(*sid);
                for f in &p.struct_def(*sid).fields {
                    note(p, &f.ty, classes, seen);
                }
            }
            Ty::Enum(eid, _, args) if args.is_empty() => {
                for v in &p.enum_def(*eid).variants {
                    for f in &v.fields {
                        note(p, &f.ty, classes, seen);
                    }
                }
            }
            _ => {}
        }
    }
    let note = |t: &Ty, classes: &mut Vec<StructId>| note(p, t, classes, &mut Vec::new());
    for it in &cx.export_items {
        if it.abi == hir::ExportAbi::Js {
            let sig = &cx.types.sigs[it.func.0 as usize];
            for t in sig.params.iter().chain([&sig.ret]) {
                note(t, &mut classes);
            }
        }
    }
    while k < classes.len() {
        let sid = classes[k];
        k += 1;
        let d = p.struct_def(sid);
        let this = p.struct_ty(sid);
        let members = d
            .methods
            .iter()
            .map(|(n, f)| (n, f, mir::MemberKind::Method))
            .chain(
                d.getters
                    .iter()
                    .map(|(n, f)| (n, f, mir::MemberKind::Getter)),
            )
            .chain(
                d.setters
                    .iter()
                    .map(|(n, f)| (n, f, mir::MemberKind::Setter)),
            );
        for (name, f, kind) in members {
            let hf = p.func(*f);
            let hidden = name.starts_with("__")
                || name == "constructor"
                || d.private.contains(name)
                || d.protected.contains(name)
                || !hf.generics.is_empty()
                || hf.generator
                || hf.rest
                || hf.defaults.iter().any(Option::is_some);
            if hidden {
                continue;
            }
            let sig = &cx.types.sigs[f.0 as usize];
            let crosses = sig.params.iter().all(|t| js_cross(p, t).is_ok())
                && match promise_args(p, &sig.ret) {
                    Some((t, _)) => t == Ty::Void || js_cross(p, &t).is_ok(),
                    None => sig.ret == Ty::Void || js_cross(p, &sig.ret).is_ok(),
                };
            if !crosses {
                continue;
            }
            for t in sig.params.iter().chain([&sig.ret]) {
                note(t, &mut classes);
            }
            let slot = if kind == mir::MemberKind::Method {
                d.virtual_slots
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, s)| *s)
            } else {
                None
            };
            let tag = match kind {
                mir::MemberKind::Method => "",
                mir::MemberKind::Getter => "get$",
                mir::MemberKind::Setter => "set$",
            };
            cx.export_items.push(ExportItem {
                func: *f,
                abi: hir::ExportAbi::Js,
                name: format!("{}${tag}{name}", d.name),
                span: d.name_span,
                member: Some((this.clone(), name.clone(), kind, slot)),
                array: None,
                promise_value: None,
                promise_key: None,
            });
        }
    }
    // Arrays shared with JavaScript (#77): each element type that crosses gets the operations
    // the glue's proxies call.
    fn arrays_in(p: &hir::Program, t: &Ty, out: &mut Vec<Ty>, seen: &mut Vec<StructId>) {
        match t {
            Ty::Array(e) => {
                if !out.contains(e) {
                    out.push((**e).clone());
                }
                arrays_in(p, e, out, seen);
            }
            Ty::Nullable(i) => arrays_in(p, i, out, seen),
            Ty::Struct(sid, _, args) if args.is_empty() && !seen.contains(sid) => {
                seen.push(*sid);
                for f in &p.struct_def(*sid).fields {
                    arrays_in(p, &f.ty, out, seen);
                }
            }
            Ty::Enum(eid, _, args) if args.is_empty() => {
                for v in &p.enum_def(*eid).variants {
                    for f in &v.fields {
                        arrays_in(p, &f.ty, out, seen);
                    }
                }
            }
            _ => {}
        }
    }
    let mut elems: Vec<Ty> = Vec::new();
    let mut k = 0;
    while k < cx.export_items.len() {
        let it = &cx.export_items[k];
        k += 1;
        if it.abi != hir::ExportAbi::Js || it.array.is_some() {
            continue;
        }
        let sig = it.sig(cx);
        let value = promise_args(p, &sig.ret).map(|(t, _)| t);
        for t in sig
            .params
            .iter()
            .chain([value.as_ref().unwrap_or(&sig.ret)])
        {
            arrays_in(p, t, &mut elems, &mut Vec::new());
        }
    }
    for (key, elem) in elems.iter().enumerate() {
        use mir::ArrayOp::*;
        for (op, f) in [
            (New, "__jsArrNew"),
            (Len, "__jsArrLen"),
            (Get, "__jsArrGet"),
            (Set, "__jsArrSet"),
            (Push, "__jsArrPush"),
            (Truncate, "__jsArrTruncate"),
        ] {
            cx.export_items.push(ExportItem {
                func: cx.core_fn(f),
                abi: hir::ExportAbi::Js,
                name: format!(
                    "__arr{key}${}",
                    f.trim_start_matches("__jsArr").to_lowercase()
                ),
                span: p.func(p.entry).span,
                member: None,
                array: Some((key, elem.clone(), op)),
                promise_value: None,
                promise_key: None,
            });
        }
    }
    // Async exports' promises (#77): their values are read once they settle.
    let mut promises: Vec<Ty> = Vec::new();
    for i in 0..cx.export_items.len() {
        let it = &cx.export_items[i];
        if it.abi != hir::ExportAbi::Js || it.array.is_some() {
            continue;
        }
        let ret = it.sig(cx).ret;
        if !matches!(promise_args(p, &ret), Some((t, _)) if t != Ty::Void) {
            continue;
        }
        let key = match promises.iter().position(|t| *t == ret) {
            Some(k) => k,
            None => {
                promises.push(ret.clone());
                let Ty::Class(sid, ..) = &ret else {
                    unreachable!("a promise")
                };
                let m = p.struct_def(*sid).method("__jsValue").expect("core method");
                cx.export_items.push(ExportItem {
                    func: m,
                    abi: hir::ExportAbi::Js,
                    name: format!("__prom{}$value", promises.len() - 1),
                    span: p.func(p.entry).span,
                    member: None,
                    array: None,
                    promise_value: Some((promises.len() - 1, ret.clone())),
                    promise_key: None,
                });
                promises.len() - 1
            }
        };
        cx.export_items[i].promise_key = Some(key);
    }
    (0..cx.export_items.len())
        .map(|i| {
            let wrapper = cx.synth(Synth::Export(i, false));
            let gc = (cx.export_items[i].abi == hir::ExportAbi::Js)
                .then(|| cx.synth(Synth::Export(i, true)));
            (wrapper, gc)
        })
        .collect()
}

/// The program's exports, once the synthesized functions have their ids (`first_synth` on).
fn exports_of(cx: &Cx, pending: Vec<(FnId, Option<FnId>)>, first_synth: u32) -> Vec<mir::Export> {
    let p = cx.program;
    let fix = |f: FnId| FnId(first_synth + f.0 - SYNTH_BASE);
    pending
        .into_iter()
        .zip(&cx.export_items)
        .map(|((wrapper, gc), e)| {
            let f = p.func(e.func);
            let sig = &e.sig(cx);
            let js = e.abi == hir::ExportAbi::Js;
            let promise = if js && e.promise_value.is_none() {
                promise_args(p, &sig.ret)
            } else {
                None
            };
            let mut params: Vec<(String, Ty)> = Vec::new();
            if let Some(this) = e.this_ty() {
                params.push(("this".into(), this.clone()));
            }
            for (l, t) in f.params.iter().zip(&sig.params) {
                params.push((f.local(*l).name.clone(), t.clone()));
            }
            mir::Export {
                wrapper: fix(wrapper),
                gc_wrapper: gc.map(fix),
                func: e.func,
                name: e.name.clone(),
                abi: e.abi,
                params,
                ret: sig.ret.clone(),
                promise: promise.map(|(t, _)| t),
                promise_key: e.promise_key,
                promise_value: e.promise_value.as_ref().map(|(k, _)| *k),
                member: e
                    .member
                    .as_ref()
                    .map(|(t, name, kind, _)| (t.to_string(), name.clone(), *kind)),
                array: e.array.as_ref().map(|(k, _, op)| (*k, *op)),
            }
        })
        .collect()
}

/// `T` and `E` of `Promise<T, E>` (an async function's result).
fn promise_args(p: &hir::Program, t: &Ty) -> Option<(Ty, Ty)> {
    match t {
        Ty::Class(sid, _, args)
            if args.len() == 2
                && p.struct_def(*sid).name == "Promise"
                && p.prelude_files.contains(&p.struct_def(*sid).name_span.file) =>
        {
            Some((args[0].clone(), args[1].clone()))
        }
        _ => None,
    }
}

/// Why a value of type `t` can't cross to JavaScript, if it can't (spec §12.3, #77). What
/// crosses is converted to its JavaScript form, nothing as JSON text: numbers, `bool`,
/// strings (a `char` is a one-character string), class instances (handles), arrays (shared: the
/// glue's live proxies), structs (objects), enums (a unit variant's name, `{ Name: { … } }`
/// for one with fields) and nullables of those (`null`).
pub fn js_cross(p: &hir::Program, t: &Ty) -> Result<(), String> {
    match js_problem(p, t, &mut Vec::new()) {
        None => Ok(()),
        Some(why) => Err(why),
    }
}

fn js_problem(p: &hir::Program, t: &Ty, seen: &mut Vec<StructId>) -> Option<String> {
    match t {
        Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Str | Ty::Char => None,
        Ty::Class(_, _, args) if args.is_empty() => None,
        Ty::Array(e) if has_value(e) => js_problem(p, e, seen),
        Ty::Nullable(e) if has_value(e) => js_problem(p, e, seen),
        Ty::Lits(..) | Ty::Distinct(..) | Ty::Immutable(_) => js_problem(p, &t.erase(), seen),
        Ty::Struct(sid, name, args) if args.is_empty() => {
            if seen.contains(sid) {
                return None;
            }
            seen.push(*sid);
            p.struct_def(*sid).fields.iter().find_map(|f| {
                js_problem(p, &f.ty, seen).map(|why| format!("field `{name}.{}`: {why}", f.name))
            })
        }
        Ty::Enum(eid, name, args) if args.is_empty() => {
            p.enum_def(*eid).variants.iter().find_map(|v| {
                v.fields.iter().find_map(|f| {
                    js_problem(p, &f.ty, seen)
                        .map(|why| format!("variant `{name}.{}`: {why}", v.name))
                })
            })
        }
        _ => Some(format!(
            "`{t}` can't cross to JavaScript (numbers, `bool`, strings, classes, and structs, arrays, enums and nullables of those can)"
        )),
    }
}

/// Whether a JavaScript export takes or gives `t` through a buffer on linear memory: a value
/// aggregate (a struct, an enum, a nullable of a value type).
fn js_by_ptr(t: &Ty) -> bool {
    match t {
        Ty::Struct(..) | Ty::Enum(..) => true,
        Ty::Nullable(inner) => !inner.is_ref(),
        Ty::Lits(..) | Ty::Distinct(..) | Ty::Immutable(_) => js_by_ptr(&t.erase()),
        _ => false,
    }
}

impl FnBuilder<'_, '_> {
    /// The body of `Synth::Export(i, gc)` (spec §12.4): converts the arguments, calls the
    /// exported function and converts its result.
    ///
    /// - C: a `@pod` struct comes through a pointer (a C shim passes it by value, #76), a
    ///   string as a `const char *` and goes back as a `malloc`ed copy.
    /// - JavaScript: structs of direct values come through pointers on linear memory; values
    ///   with arrays, enums or nullables in them as JSON text (#77). An async function takes
    ///   the id of the JavaScript promise it settles (with its value as JSON) instead of
    ///   returning. An exception (also a bad JSON argument) is thrown in JavaScript.
    fn export_body(&mut self, i: usize, gc: bool) -> (String, Vec<Local>, Ty) {
        let p = self.cx.program;
        let e = self.cx.export_items[i].clone();
        let span = e.span;
        let f = p.func(e.func);
        let sig = e.sig(self.cx);
        let js = e.abi == hir::ExportAbi::Js;
        // (Value aggregates through buffers on linear memory; C's `@pod` structs too, #76.)
        let by_ptr = |t: &Ty| {
            !gc && if js {
                js_by_ptr(t)
            } else {
                matches!(t, Ty::Struct(..))
            }
        };
        let c_str = |t: &Ty| !js && *t == Ty::Str;
        let c_ptr = Ty::Ref(Box::new(Ty::Int(IntTy::U8)));
        let promise = if js && e.promise_value.is_none() {
            promise_args(p, &sig.ret)
        } else {
            None
        };
        let named = |b: &mut Self, ty: Ty, name: &str| {
            let l = b.temp(ty);
            b.locals[l.0 as usize].name = Some(name.to_string());
            l
        };
        let mut params = Vec::new();
        let out = (promise.is_none() && by_ptr(&sig.ret)).then(|| {
            let l = named(self, Ty::Ref(Box::new(sig.ret.clone())), "out");
            params.push(l);
            l
        });
        let promise_id = promise.as_ref().map(|_| {
            let l = named(self, Ty::INT, "promise");
            params.push(l);
            l
        });
        // A handle class's member, or a promise whose value is read: the instance (#77).
        let this = e.this_ty().map(|t| {
            let l = named(self, t.clone(), "this");
            params.push(l);
            l
        });
        // The parameters as they arrive, then what each becomes.
        let mut arrived = Vec::new();
        for (k, t) in sig.params.iter().enumerate() {
            let name = f
                .params
                .get(k)
                .map(|pl| f.local(*pl).name.clone())
                .unwrap_or_default();
            let abi = if by_ptr(t) {
                Ty::Ref(Box::new(t.clone()))
            } else if c_str(t) {
                c_ptr.clone()
            } else {
                t.clone()
            };
            let l = named(self, abi, &name);
            params.push(l);
            arrived.push((l, t.clone()));
        }
        // (An async export returns its promise: the glue reads the value once it settles.)
        let abi_ret = if out.is_some() {
            Ty::Void
        } else if c_str(&sig.ret) {
            c_ptr.clone()
        } else {
            sig.ret.clone()
        };
        // An exception anywhere below goes to JavaScript.
        let handler = js.then(|| {
            let h = self.new_block();
            self.handlers.push(h);
            h
        });
        let mut args: Vec<Operand> = this
            .into_iter()
            .map(|l| Operand::Copy(Place::local(l)))
            .collect();
        for (l, t) in &arrived {
            let v = Operand::Copy(Place::local(*l));
            args.push(if by_ptr(t) {
                Operand::Copy(Place::deref(*l))
            } else if c_str(t) {
                let id = self.cx.core_fn("pikoc_str_from_c");
                self.call_fn_value(id, vec![v], Ty::Str, span)
            } else {
                v
            });
        }
        let r = match &e.member {
            // (Overridden in a subclass: the instance's own method.)
            Some((.., Some(slot))) => {
                let loc = self.loc(span);
                let dest = has_value(&sig.ret).then(|| Place::local(self.temp(sig.ret.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Virtual {
                        slot: *slot,
                        decl: e.func,
                    },
                    args,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                dest.map_or(Operand::Const(Const::Void), Operand::Copy)
            }
            _ => {
                // (An array operation, a promise's value: the core function's instance.)
                let subst = e.subst();
                let callee = if subst.is_empty() {
                    e.func
                } else {
                    self.cx.instance(e.func, subst)
                };
                self.call_fn_value(callee, args, sig.ret.clone(), span)
            }
        };
        let value = if let (Some((t, err)), Some(id)) = (&promise, promise_id) {
            let pid = Operand::Copy(Place::local(id));
            let Ty::Class(sid, ..) = &sig.ret else {
                unreachable!("a promise")
            };
            let m = p
                .struct_def(*sid)
                .method("__jsSettle")
                .expect("core method");
            let f = self.cx.instance(
                m,
                vec![(Ty::type_owner(*sid), vec![t.clone(), err.clone()])],
            );
            let held = self.rvalue_to_temp(Rvalue::Use(r), sig.ret.clone(), span);
            self.call_fn_value(f, vec![held.clone(), pid], Ty::Void, span);
            Some(held)
        } else if let Some(o) = out {
            self.assign(Place::deref(o), Rvalue::Use(r), span);
            None
        } else if c_str(&sig.ret) {
            let id = self.cx.core_fn("pikoc_str_dup");
            Some(self.call_fn_value(id, vec![r], c_ptr.clone(), span))
        } else {
            has_value(&sig.ret).then_some(r)
        };
        self.terminate(Terminator::Return(value));
        if let Some(h) = handler {
            self.handlers.pop();
            self.switch_to(h);
            let (raw, tag) = self.take_exception(span);
            let (class, msg) = self.exception_text(&raw, &tag, span, false);
            let throw = self.cx.core_fn("__jsThrow");
            self.call_fn_value(throw, vec![class, msg], Ty::Void, span);
            let undef = has_value(&abi_ret).then(|| Operand::Const(Const::Undef(abi_ret.clone())));
            self.terminate(Terminator::Return(undef));
        }
        let kind = if gc { "export gc" } else { "export" };
        (format!("{}<{kind}>", e.name), params, abi_ret)
    }
}

/// Without timers, microtasks or a `FinalizationRegistry` there's no loop to run at exit: the
/// entry's call of `__runEventLoop` becomes a jump (so it and what it uses aren't compiled).
fn drop_unused_exit_hook(p: &mut mir::Program) {
    let Some(hook) = p
        .fns
        .iter()
        .position(|f| f.library && f.name == "__runEventLoop")
        .map(|i| FnId(i as u32))
    else {
        return;
    };
    // (Generic classes' functions are instantiated per type: any live one of the class's.)
    let live = mir::live_functions(p);
    let used = p.fns.iter().zip(&live).any(|(f, l)| {
        *l && f.library
            && [
                "FinalizationRegistry",
                "setTimeout",
                "setInterval",
                "queueMicrotask",
                "Worker",
                "__workerOnMessage",
                "__ioSubmit",
            ]
            .iter()
            .any(|n| f.name.starts_with(n))
    });
    if used {
        return;
    }
    let blocks = &mut p.fns[p.entry.0 as usize].blocks;
    for i in 0..blocks.len() {
        if let Terminator::Call {
            callee: Callee::Fn(f),
            next,
            ..
        } = &blocks[i].term
            && *f == hook
        {
            let next = *next;
            // (With it goes the look for an error it let through.)
            let check = &mut blocks[next.0 as usize];
            if let Terminator::Branch { else_, .. } = check.term
                && matches!(
                    check.stmts.last().map(|s| &s.rvalue),
                    Some(Rvalue::ExceptionPending)
                )
            {
                check.stmts.pop();
                check.term = Terminator::Goto(else_);
            }
            blocks[i].term = Terminator::Goto(next);
        }
    }
}

/// Replaces types the backends don't know (literal types, unions, narrowed variants) with
/// their runtime representation everywhere in the program.
fn erase_program(p: &mut mir::Program) {
    for g in &mut p.globals {
        g.ty = g.ty.erase();
    }
    for s in &mut p.structs {
        for (_, t) in &mut s.fields {
            *t = t.erase();
        }
    }
    for e in &mut p.enums {
        for v in &mut e.variants {
            for (_, t) in &mut v.fields {
                *t = t.erase();
            }
        }
    }
    let erase_op = |o: &mut Operand| {
        if let Operand::Const(Const::Null(t)) = o {
            *t = t.erase();
        }
    };
    for f in &mut p.fns {
        f.ret = f.ret.erase();
        for l in &mut f.locals {
            l.ty = l.ty.erase();
        }
        for b in &mut f.blocks {
            for st in &mut b.stmts {
                match &mut st.rvalue {
                    Rvalue::Tuple(t, ops) | Rvalue::ArrayNew(t, ops) => {
                        *t = t.erase();
                        ops.iter_mut().for_each(erase_op);
                    }
                    Rvalue::WrapSome(o, t)
                    | Rvalue::Cast(o, t)
                    | Rvalue::BitCast(o, t)
                    | Rvalue::WorkerTake(t, o) => {
                        *t = t.erase();
                        erase_op(o);
                    }
                    Rvalue::Use(o) => erase_op(o),
                    Rvalue::Variant(_, _, ops) => ops.iter_mut().for_each(erase_op),
                    Rvalue::Aggregate(t, ops) => {
                        *t = t.erase();
                        ops.iter_mut().for_each(erase_op)
                    }
                    Rvalue::RawArenaAlloc(t, a, b) => {
                        *t = t.erase();
                        erase_op(a);
                        erase_op(b);
                    }
                    Rvalue::New(t) | Rvalue::TakeException(t) | Rvalue::SizeOf(t, _) => {
                        *t = t.erase()
                    }
                    Rvalue::SetException(o, _) => erase_op(o),
                    _ => {}
                }
            }
            match &mut b.term {
                Terminator::Return(Some(o)) => erase_op(o),
                Terminator::Call { args, .. } => args.iter_mut().for_each(erase_op),
                _ => {}
            }
        }
    }
}

/// Whether the debug format can show values of type `t` (`seen`: the structs and enums being
/// checked further up, which recursive types reach again).
fn debuggable(p: &hir::Program, t: &Ty, seen: &mut Vec<Ty>) -> bool {
    match t {
        Ty::Fn(..) | Ty::Ref(_) | Ty::Iface(..) | Ty::Unknown => false,
        Ty::Nullable(e)
        | Ty::Array(e)
        | Ty::Fixed(e, _)
        | Ty::FixedN(e, _)
        | Ty::Lits(e, _)
        | Ty::Distinct(_, _, e)
        | Ty::Immutable(e) => debuggable(p, e, seen),
        Ty::Tuple(ts) => ts.iter().all(|t| debuggable(p, t, seen)),
        Ty::Union(_, ms) => ms.iter().all(|t| debuggable(p, t, seen)),
        Ty::Struct(..) | Ty::Enum(..) if seen.contains(t) => true,
        Ty::Struct(sid, _, args) => {
            seen.push(t.clone());
            let owner = Ty::type_owner(*sid);
            p.struct_def(*sid)
                .fields
                .iter()
                .all(|f| debuggable(p, &f.ty.subst(owner, args), seen))
        }
        Ty::Enum(eid, _, args) => {
            seen.push(t.clone());
            let owner = Ty::enum_owner(*eid);
            p.enums[eid.0 as usize].variants.iter().all(|v| {
                v.fields
                    .iter()
                    .all(|f| debuggable(p, &f.ty.subst(owner, args), seen))
            })
        }
        _ => true,
    }
}

/// Whether a function only exists in instances: it's generic, a method or constructor of a
/// generic type, or a closure inside such code.
fn in_generic_context(program: &hir::Program, id: FnId) -> bool {
    let f = program.func(id);
    if !f.generics.is_empty() {
        return true;
    }
    if f.this.is_some()
        && f.owner
            .is_some_and(|s| !program.struct_def(s).generics.is_empty())
    {
        return true;
    }
    match &f.closure {
        Some(c) => in_generic_context(program, c.parent),
        None => false,
    }
}

/// What implements an interface, for its itable: a struct or class (with its type
/// arguments when it's generic), or an enum (#51).
#[derive(Clone, PartialEq)]
enum Imp {
    Type(StructId, Vec<Ty>),
    Enum(EnumId, Vec<Ty>),
}

/// Type arguments for owners of type parameters (`Ty::Param`'s first field).
type Subst = Vec<(u32, Vec<Ty>)>;
/// An enum variant as JSON sees it (#58): its name, whether it's a unit variant (written as
/// its name), and its fields' JSON keys and types.
type JsonVariant = (String, bool, Vec<(String, Ty)>);

/// The type tables lowering reads: the program's, or a generic instance's substituted copy
/// (shared by the instances with the same substitution).
struct Cx<'a> {
    program: &'a hir::Program,
    /// The type checker's results, for the generic code: what depends on type parameters is
    /// read through `sig`, `expr_ty`, `local_tys`, … which apply `cur_subst` (#134).
    types: &'a Types,
    /// Generic instances: a function and the substitutions it's seen through (its own type
    /// parameters, and its type's for methods of generic types); instance `i` is MIR
    /// function `program.fns.len() + i`.
    instances: Vec<(FnId, Subst)>,
    /// The substitutions of the instance being lowered (closures inside it share them).
    cur_subst: Subst,
    /// Named functions used as values: (function, the adapter that takes an environment).
    fn_values: Vec<(FnId, FnId)>,
    /// Bound methods used as values (#151): (method, its vtable slot when it's virtual, the
    /// receiver's type, the adapter's placeholder id). The adapter's environment holds the
    /// receiver.
    bound_values: Vec<(FnId, Option<u32>, Ty, FnId)>,
    /// Function values taking fewer parameters than their expected type (#361): (the value's
    /// type, the expected type, the adapter's placeholder id). The adapter's environment holds
    /// the value; it calls it with the leading arguments and ignores the rest.
    padded_values: Vec<(Ty, Ty, FnId)>,
    /// The program's file (the entry module).
    file_id: pikoc_diag::FileId,
    /// Every file, for panic locations in modules and the core library (#3).
    sources: &'a SourceMap,
    /// The files panic locations are in, by `Loc::file` (the entry file first).
    loc_files: RefCell<Vec<pikoc_diag::FileId>>,
    diags: Vec<Diagnostic>,
    /// Spans already reported as not implemented (lowering has no such gaps right now).
    #[allow(dead_code)]
    reported: HashSet<(u32, u32)>,
    /// The (implementing type, interface) pairs that need an itable, by itable index.
    /// (implementer, its type arguments when it's generic (#51), interface).
    itables: Vec<(Imp, StructId)>,
    /// The `unknown` tag of each itable's implementing type.
    itable_tags: Vec<u32>,
    /// The MIR id of the function being lowered.
    cur_mir: FnId,
    /// Generator step functions (by MIR id): the frame slots after the captures in their
    /// environment (the state, then every saved local).
    gen_frames: HashMap<FnId, Vec<Ty>>,
    /// While lowering a thread's entry: the files whose top-level code it leaves out (the
    /// main entry leaves out the worker modules; a worker the entry module and the others).
    skip_files: HashSet<pikoc_diag::FileId>,
    /// Lowering the inline workers' entry: `__inlineWorkerMain()` runs before the loop.
    inline_entry: bool,
    /// The requested synthesized functions (see `Synth`) and their placeholder ids
    /// (`SYNTH_BASE + i`), fixed up once every function exists.
    synths: Vec<(Synth, FnId)>,
    /// Globals the lowering adds (after the program's): a key, the name and the type. The
    /// cached `TypeInfo` descriptions (#56), per type, the type it's seen as and the asking
    /// file (which decides whether private members show).
    synth_globals: Vec<(SynthGlobal, String, Ty)>,
    /// Top-level bindings a function can use before their declarations have run (see
    /// `early_globals`): each gets an "initialized" flag, checked where functions use it.
    early_globals: HashSet<hir::GlobalId>,
    /// Those of them declared without a value (`let x: T`): the flag is set when they get one.
    late_globals: HashSet<hir::GlobalId>,
    /// The types values of `unknown` were made from (#53), by tag (from 2: 0 is null, 1 a class
    /// object).
    unknown_tags: Vec<Ty>,
    /// What gets an export wrapper (`Synth::Export` indexes it): `@export` functions, then
    /// the methods, getters and setters of the classes JavaScript gets handles to (#77).
    export_items: Vec<ExportItem>,
}

/// A function JavaScript or C calls through a wrapper.
#[derive(Clone, Debug)]
struct ExportItem {
    func: FnId,
    abi: hir::ExportAbi,
    /// What the outside calls it (a method: `Class$name`).
    name: String,
    span: Span,
    /// A member of a handle class: the class, the member's name and kind, and its vtable slot.
    member: Option<(Ty, String, mir::MemberKind, Option<u32>)>,
    /// An operation of the arrays of element type `.1` (key `.0`) shared with JavaScript (#77):
    /// `func` is the core library's generic function, instantiated for the element type.
    array: Option<(usize, Ty, mir::ArrayOp)>,
    /// The value of a settled promise of type `.1` (key `.0`), what an async export's
    /// JavaScript promise resolves with (#77): `func` is `Promise.__jsValue`.
    promise_value: Option<(usize, Ty)>,
    /// An async export: the key of its promise type's `promise_value`.
    promise_key: Option<usize>,
}

impl ExportItem {
    /// The instance a member or a promise's value is read from (the wrapper's first
    /// parameter).
    fn this_ty(&self) -> Option<&Ty> {
        match (&self.member, &self.promise_value) {
            (Some((t, ..)), _) | (_, Some((_, t))) => Some(t),
            _ => None,
        }
    }

    /// The type arguments `func` is instantiated with (an array operation's element type, a
    /// promise's `T` and `E`).
    fn subst(&self) -> Vec<(u32, Vec<Ty>)> {
        match (&self.array, &self.promise_value) {
            (Some((_, elem, _)), _) => vec![(self.func.0, vec![elem.clone()])],
            (_, Some((_, Ty::Class(sid, _, args)))) => {
                vec![(Ty::type_owner(*sid), args.to_vec())]
            }
            _ => Vec::new(),
        }
    }

    /// The signature the wrapper calls (with `subst`).
    fn sig(&self, cx: &Cx) -> pikoc_sema::FnSig {
        let g = &cx.types.sigs[self.func.0 as usize];
        let subst = self.subst();
        let sub = |t: &Ty| {
            subst
                .iter()
                .fold(t.clone(), |t, (owner, args)| t.subst(*owner, args))
        };
        pikoc_sema::FnSig {
            params: g.params.iter().map(sub).collect(),
            ret: sub(&g.ret),
        }
    }
}

/// The core library's reflection functions, which calls replace with synthesized ones.
const REFLECT_FNS: &[&str] = &[
    "__jsonRead",
    "__jsonWrite",
    "__reflectType",
    "__reflectTypeOf",
    "__reflectGet",
    "__reflectSet",
    "__reflectShow",
    "__same",
];

/// The first placeholder id of a synthesized function.
const SYNTH_BASE: u32 = 0x4000_0000;

/// A function the compiler writes itself (no HIR), made on demand.
#[derive(Clone, PartialEq, Debug)]
enum Synth {
    /// A class instance's string form (`show_body`): `(this) -> string`.
    Show(Ty),
    /// Reflection metadata (spec §11.3): a `__TypeInfo<seen>` describing type `of`. `file` is
    /// the module asking (it sees its own private fields). `dynamic`: takes the `seen` value
    /// and describes its runtime class; otherwise takes nothing.
    Info {
        seen: Ty,
        of: Ty,
        file: pikoc_diag::FileId,
        dynamic: bool,
    },
    /// `(obj: T, id: int) -> V`: reads reflected field `id` (see `field_id`).
    Get(Ty, Ty),
    /// `(obj: T, id: int, value: V)`: writes reflected field `id`.
    Set(Ty, Ty),
    /// `(obj: T, id: int) -> string`: a reflected field's string form.
    FieldShow(Ty),
    /// `(v: T) -> string`: the debug text (`{v:?}`) of a type with classes in it (#11): a
    /// class's `toString`, or `Name { field: value, … }`; arrays, nullables, structs and tuples
    /// of them as the backends show them.
    Debug(Ty),
    /// `(r: __JsonReader) -> T`: reads a `T` from JSON (spec §11.4).
    JsonRead(Ty),
    /// `(w: __JsonWriter, v: T)`: writes `v` as JSON.
    JsonWrite(Ty),
    /// `(a: T, b: T) -> bool`: whether two values are the same for a test (`__same`): objects by
    /// their fields, whatever their `toString` says.
    Same(Ty),
    /// A call of C variadic extern `f` with extra arguments of these types: its parameters,
    /// then the extras (native code calls the C function; the interpreter panics).
    CVariadic(FnId, Vec<Ty>),
    /// The wrapper of export item `.0` (spec §12.4): what C or JavaScript calls. `.1`:
    /// the WasmGC build's (structs by value) rather than the linear-memory one's (structs
    /// through pointers, a struct result into a buffer given first).
    Export(usize, bool),
    /// `(u: unknown) -> T?`: what an `unknown` holds as class or interface type `T`, or null
    /// (#53). Built once the rest is lowered (it lists the types that went into `unknown`).
    UnknownTest(Ty),
    /// `(u: unknown) -> string`: `typeof` of what an `unknown` holds (#367). Built once the
    /// rest is lowered, like `UnknownTest`.
    UnknownName,
}

/// `s` as a JSON string literal (as `__jsonQuote` writes it).
fn json_quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 32 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A struct or class field's JSON key.
fn json_key(f: &hir::FieldDef) -> String {
    f.json_name.clone().unwrap_or_else(|| f.name.clone())
}

/// What a field accessor does.
enum Access {
    Get(Ty),
    Set(Ty),
    Show,
}

impl Access {
    fn new(set: bool, v: &Ty) -> Access {
        if set {
            Access::Set(v.clone())
        } else {
            Access::Get(v.clone())
        }
    }
}

/// The id reflection gives field `i` of struct or class `sid`: the class declaring it (for a
/// non-generic class, a base class for inherited fields) and the index, as `(class << 20) | i`.
fn field_id(p: &hir::Program, mut sid: StructId, i: usize) -> i64 {
    while p.struct_def(sid).generics.is_empty()
        && let Some(b) = p.struct_def(sid).base
        && p.struct_def(b).generics.is_empty()
        && p.struct_def(b).fields.len() > i
    {
        sid = b;
    }
    ((sid.0 as i64) << 20) | i as i64
}

/// The direct subclasses of class type `t` as instances (#56): `Sub<int>` for
/// `class Sub<T> extends Box<T>` and `t = Box<int>`, `IntBox` for `class IntBox extends
/// Box<int>`. A subclass whose type arguments `t` doesn't determine, or that extends another
/// instance of the base, isn't one.
fn subclass_instances(p: &hir::Program, t: &Ty) -> Vec<Ty> {
    let Ty::Class(sid, _, args) = t else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for i in 0..p.structs.len() {
        let s = StructId(i as u32);
        let d = p.struct_def(s);
        if !d.is_class || d.base != Some(*sid) {
            continue;
        }
        let owner = Ty::type_owner(s);
        let mut solved: Vec<Option<Ty>> = vec![None; d.generics.len()];
        let fits = d.base_args.len() == args.len()
            && d.base_args
                .iter()
                .zip(args.iter())
                .all(|(pat, a)| bind_params(pat, a, owner, &mut solved));
        if !fits {
            continue;
        }
        let Some(solved) = solved.into_iter().collect::<Option<Vec<Ty>>>() else {
            continue;
        };
        out.push(p.struct_ty(s).subst(owner, &solved));
    }
    out
}

/// Matches `pat` (in the type parameters of `owner`) against `t`, recording what each
/// parameter stands for; false when they don't match.
fn bind_params(pat: &Ty, t: &Ty, owner: u32, solved: &mut [Option<Ty>]) -> bool {
    match (pat, t) {
        (Ty::Param(o, i, _), _) if *o == owner => match &solved[*i as usize] {
            Some(prev) => prev == t,
            None => {
                solved[*i as usize] = Some(t.clone());
                true
            }
        },
        (Ty::Array(a), Ty::Array(b)) | (Ty::Nullable(a), Ty::Nullable(b)) => {
            bind_params(a, b, owner, solved)
        }
        (Ty::Class(a, _, xs), Ty::Class(b, _, ys))
        | (Ty::Struct(a, _, xs), Ty::Struct(b, _, ys))
        | (Ty::Iface(a, _, xs), Ty::Iface(b, _, ys)) => {
            a == b
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| bind_params(x, y, owner, solved))
        }
        _ => pat == t,
    }
}

/// `T.kind` (and `TypeInfo.kind`) for type `t`.
fn kind_name(t: &Ty) -> &'static str {
    match t {
        Ty::Struct(..) => "struct",
        Ty::Class(..) => "class",
        Ty::Iface(..) => "interface",
        Ty::Enum(..) | Ty::Union(..) => "enum",
        Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Void => "primitive",
        Ty::Array(_) => "array",
        Ty::Fixed(..) => "fixed array",
        Ty::Tuple(_) => "tuple",
        Ty::Nullable(_) => "nullable",
        Ty::Fn(..) => "function",
        _ => "other",
    }
}

impl Cx<'_> {
    /// `t` with the current instance's type arguments in place of its type parameters.
    fn sub(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        for (owner, args) in &self.cur_subst {
            t = t.subst(*owner, args);
        }
        t
    }

    /// Function `f`'s signature, in the current instance.
    fn sig(&self, f: FnId) -> pikoc_sema::FnSig {
        let g = &self.types.sigs[f.0 as usize];
        pikoc_sema::FnSig {
            params: g.params.iter().map(|t| self.sub(t)).collect(),
            ret: self.sub(&g.ret),
        }
    }

    /// The type of expression `e`, in the current instance.
    fn expr_ty(&self, e: hir::ExprId) -> Ty {
        self.sub(self.types.expr(e))
    }

    /// The types of function `f`'s locals, in the current instance.
    fn local_tys(&self, f: FnId) -> Vec<Ty> {
        self.types.locals[f.0 as usize]
            .iter()
            .map(|t| self.sub(t))
            .collect()
    }

    /// The type of local `l` of function `f`, in the current instance.
    fn local_ty(&self, f: FnId, l: hir::LocalId) -> Ty {
        self.sub(&self.types.locals[f.0 as usize][l.0 as usize])
    }

    /// The type expression `e` is widened to, if any, in the current instance.
    fn coercion(&self, e: hir::ExprId) -> Option<Ty> {
        self.types.coercions.get(&e).map(|t| self.sub(t))
    }

    /// The type arguments of the generic call `e`, in the current instance.
    fn instance_args(&self, e: hir::ExprId) -> Option<Vec<Ty>> {
        self.types
            .instances
            .get(&e)
            .map(|ts| ts.iter().map(|t| self.sub(t)).collect())
    }

    /// The receiver's type arguments of method call `e`, in the current instance.
    fn recv_args_of(&self, e: hir::ExprId) -> Option<Vec<Ty>> {
        self.types
            .recv_args
            .get(&e)
            .map(|ts| ts.iter().map(|t| self.sub(t)).collect())
    }

    /// The type `e`'s value has after coercion, in the current instance.
    fn final_ty(&self, e: hir::ExprId) -> Ty {
        self.sub(self.types.final_ty(e))
    }

    /// The cell type read by `e` (a reactive binding), in the current instance.
    fn cell_read(&self, e: hir::ExprId) -> Option<Ty> {
        self.types.cell_reads.get(&e).map(|t| self.sub(t))
    }

    /// The MIR function for generic `id` seen through `subst`.
    /// Whether MIR function `id` (a HIR function or a generic instance) declares `throws`.
    fn throws(&self, id: FnId) -> bool {
        let base = self.program.fns.len();
        let i = id.0 as usize;
        let h = if i < base {
            id
        } else if let Some((f, _)) = self.instances.get(i - base) {
            *f
        } else {
            // A JSON writer calls what may raise an unchecked error (a cycle's `TypeError`,
            // #363).
            return id.0 >= SYNTH_BASE
                && self
                    .synths
                    .get((id.0 - SYNTH_BASE) as usize)
                    .is_some_and(|(s, _)| matches!(s, Synth::JsonWrite(_)));
        };
        !self.types.fn_throws[h.0 as usize].is_empty() || self.types.unwinds[h.0 as usize]
    }

    /// The function giving the string form of a class instance of type `t` (spec §6.1):
    /// its runtime class's `toString(): string`, or the default `Name (field = value, …)`.
    fn show_fn(&mut self, t: &Ty) -> FnId {
        self.synth(Synth::Show(t.clone()))
    }

    /// Whether the debug form of a `t` is built in MIR: the backends have none for classes, nor for
    /// functions, references and interface values, wherever in it they are.
    fn debug_in_mir(&self, t: &Ty) -> bool {
        self.contains_class(t, &mut Vec::new()) || !debuggable(self.program, t, &mut Vec::new())
    }

    /// Whether `t` has a class value in it (through arrays, nullables, tuples and struct
    /// fields): its debug text is then built in MIR (`Synth::Debug`).
    fn contains_class(&self, t: &Ty, seen: &mut Vec<StructId>) -> bool {
        match t {
            Ty::Class(..) => true,
            Ty::Array(e) | Ty::Fixed(e, _) | Ty::Nullable(e) => self.contains_class(e, seen),
            Ty::Tuple(ts) => ts.iter().any(|t| self.contains_class(t, seen)),
            Ty::Immutable(inner) | Ty::Distinct(_, _, inner) => self.contains_class(inner, seen),
            Ty::Struct(sid, _, args) => {
                if seen.contains(sid) {
                    return false;
                }
                seen.push(*sid);
                let owner = Ty::type_owner(*sid);
                self.program
                    .struct_def(*sid)
                    .fields
                    .iter()
                    .any(|f| self.contains_class(&f.ty.subst(owner, args), seen))
            }
            _ => false,
        }
    }

    /// The id of synthesized function `what`, requesting it the first time.
    fn synth(&mut self, what: Synth) -> FnId {
        if let Some((_, f)) = self.synths.iter().find(|(x, _)| *x == what) {
            return *f;
        }
        let f = FnId(SYNTH_BASE + self.synths.len() as u32);
        self.synths.push((what, f));
        f
    }

    /// The global holding the cached description of `of` seen as `seen` from `file` (#56):
    /// `null` until first asked for.
    fn info_cache(&mut self, seen: &Ty, of: &Ty, file: pikoc_diag::FileId) -> hir::GlobalId {
        let base = self.program.globals.len();
        let key = SynthGlobal::TypeInfo(seen.clone(), of.clone(), file);
        if let Some(i) = self.synth_globals.iter().position(|(k, _, _)| *k == key) {
            return hir::GlobalId((base + i) as u32);
        }
        let ty = Ty::Nullable(Box::new(self.type_info_ty(seen)));
        let name = format!("__typeInfo{}", self.synth_globals.len());
        self.synth_globals.push((key, name, ty));
        hir::GlobalId((base + self.synth_globals.len() - 1) as u32)
    }

    /// The `bool` global that says whether top-level binding `g`'s declaration has run.
    fn inited_flag(&mut self, g: hir::GlobalId) -> hir::GlobalId {
        let base = self.program.globals.len();
        let key = SynthGlobal::Inited(g);
        if let Some(i) = self.synth_globals.iter().position(|(k, _, _)| *k == key) {
            return hir::GlobalId((base + i) as u32);
        }
        let name = format!("__inited_{}", self.program.global(g).name);
        self.synth_globals.push((key, name, Ty::Bool));
        hir::GlobalId((base + self.synth_globals.len() - 1) as u32)
    }

    /// Class `sid` without type arguments (an `InstanceOf` target that only names the class).
    fn bare_class(&self, sid: StructId) -> Ty {
        Ty::Class(
            sid,
            self.program.struct_def(sid).name.as_str().into(),
            Vec::new().into(),
        )
    }

    /// The type of global `g` (the program's or one the lowering added).
    fn global_ty(&self, g: hir::GlobalId) -> Ty {
        let n = self.types.globals.len();
        match self.types.globals.get(g.0 as usize) {
            Some(t) => t.clone(),
            None => self.synth_globals[g.0 as usize - n].2.clone(),
        }
    }

    /// The tag an `unknown` value made from a `t` has (#53): 0 null, 1 a class object (tested
    /// with `InstanceOf`), others one per type.
    fn unknown_tag(&mut self, t: &Ty) -> u32 {
        let t = t.erase();
        match t {
            Ty::Null => 0,
            // (A generic class's instance has its own: the object doesn't say its type
            // arguments.)
            Ty::Class(_, _, ref args) if args.is_empty() => 1,
            _ => match self.unknown_tags.iter().position(|x| *x == t) {
                Some(i) => i as u32 + 2,
                None => {
                    self.unknown_tags.push(t);
                    self.unknown_tags.len() as u32 + 1
                }
            },
        }
    }

    /// A core-library class (by its name there, like `__TypeInfo`).
    /// A core library global by name.
    fn core_global(&self, name: &str) -> hir::GlobalId {
        let i = self
            .program
            .globals
            .iter()
            .position(|g| g.name == name && self.program.prelude_files.contains(&g.span.file))
            .unwrap_or_else(|| panic!("core global `{name}`"));
        hir::GlobalId(i as u32)
    }

    /// A core library function by name (the first one declared, for overloads).
    fn core_fn(&self, name: &str) -> FnId {
        let i = self
            .program
            .fns
            .iter()
            .position(|f| f.name == name && self.program.prelude_files.contains(&f.span.file))
            .unwrap_or_else(|| panic!("core function `{name}`"));
        FnId(i as u32)
    }

    fn core_struct(&self, name: &str) -> StructId {
        let i = self
            .program
            .structs
            .iter()
            .position(|d| d.name == name)
            .unwrap_or_else(|| panic!("core class `{name}`"));
        StructId(i as u32)
    }

    /// A struct's `toString(): string` (no parameters): its string form without a spec (#57).
    fn struct_to_string(&self, t: &Ty) -> Option<FnId> {
        let Ty::Struct(sid, _, _) = t else {
            return None;
        };
        let m = self.program.struct_def(*sid).method("toString")?;
        let f = self.program.func(m);
        (f.params.is_empty() && f.generics.is_empty() && self.sig(m).ret.erase() == Ty::Str)
            .then_some(m)
    }

    /// A class's own or inherited `toString(): string` (callable without arguments: no
    /// parameters, or only defaulted ones, #9; doesn't throw).
    fn to_string_method(&self, sid: StructId) -> Option<FnId> {
        let m = self.program.struct_def(sid).method("toString")?;
        let sig = &self.sig(m);
        let f = self.program.func(m);
        let defaulted = sig.params.len() == f.defaults.iter().filter(|d| d.is_some()).count();
        (defaulted
            && !f.rest
            && sig.ret.erase() == Ty::Str
            && f.generics.is_empty()
            && f.this.is_some()
            && self.types.fn_throws[m.0 as usize].is_empty())
        .then_some(m)
    }

    /// Builds synthesized function `id`.
    fn synth_function(&mut self, what: &Synth, id: FnId) -> mir::Function {
        let entry = self.program.entry;
        let hir_fn = self.program.func(entry);
        // Messages point at the type's declaration.
        let about = match what {
            Synth::Show(t)
            | Synth::Get(t, _)
            | Synth::Set(t, _)
            | Synth::FieldShow(t)
            | Synth::Debug(t) => t,
            Synth::Info { of, .. } => of,
            Synth::JsonRead(t) | Synth::JsonWrite(t) | Synth::UnknownTest(t) | Synth::Same(t) => t,
            Synth::CVariadic(..) | Synth::Export(..) | Synth::UnknownName => &Ty::Void,
        };
        let span = match about {
            Ty::Struct(sid, _, _) | Ty::Class(sid, _, _) => self.program.struct_def(*sid).name_span,
            _ => hir_fn.span,
        };
        self.cur_mir = id;
        let mut b = FnBuilder {
            cx: self,
            hir_fn,
            fn_id: entry,
            locals: Vec::new(),
            blocks: vec![(Vec::new(), None)],
            term_locs: HashMap::new(),
            cur: BlockId(0),
            loops: Vec::new(),
            handlers: Vec::new(),
            finallies: Vec::new(),
            guards: Vec::new(),
            panicking: None,
            propagate: None,
            generator: None,
            read_early: HashSet::new(),
        };
        let (name, params, ret, value) = match what {
            Synth::Show(t) => {
                let this = b.temp(t.clone());
                let v = b.show_body(this, t, span);
                (format!("{t}.<show>"), vec![this], Ty::Str, Some(v))
            }
            Synth::Info {
                seen,
                of,
                file,
                dynamic,
            } => {
                let v = dynamic.then(|| b.temp(seen.clone()));
                let r = b.info_body(seen, of, *file, v, span);
                let ret = b.cx.type_info_ty(seen);
                (
                    format!("{of}.<typeinfo>"),
                    v.into_iter().collect(),
                    ret,
                    Some(r),
                )
            }
            Synth::Get(t, v) | Synth::Set(t, v) => {
                let obj = b.temp(t.clone());
                let fid = b.temp(Ty::INT);
                let set = matches!(what, Synth::Set(..));
                let value = set.then(|| b.temp(v.clone()));
                b.access_body(t, Access::new(set, v), obj, fid, value, span);
                let mut params = vec![obj, fid];
                params.extend(value);
                let (n, ret) = if set {
                    ("set", Ty::Void)
                } else {
                    ("get", v.clone())
                };
                (format!("{t}.<{n} {v}>"), params, ret, None)
            }
            Synth::JsonRead(t) => {
                let r = b.temp(b.cx.program.struct_ty(b.cx.core_struct("__JsonReader")));
                let v = b.json_read(r, t, span);
                (format!("{t}.<from json>"), vec![r], t.clone(), Some(v))
            }
            Synth::JsonWrite(t) => {
                let w = b.temp(b.cx.program.struct_ty(b.cx.core_struct("__JsonWriter")));
                let v = b.temp(t.clone());
                b.json_write(w, v, t, span);
                b.terminate(Terminator::Return(None));
                (format!("{t}.<to json>"), vec![w, v], Ty::Void, None)
            }
            Synth::Debug(t) => {
                let this = b.temp(t.clone());
                let v = b.debug_body(this, t, span);
                (format!("{t}.<debug>"), vec![this], Ty::Str, Some(v))
            }
            Synth::Same(t) => {
                let (x, y) = (b.temp(t.clone()), b.temp(t.clone()));
                b.same_body(x, y, t, span);
                (format!("{t}.<same>"), vec![x, y], Ty::Bool, None)
            }
            Synth::UnknownTest(t) => {
                let u = b.temp(Ty::Unknown);
                let v = b.unknown_test_body(u, t, span);
                (
                    format!("{t}.<from unknown>"),
                    vec![u],
                    t.clone().nullable(),
                    Some(v),
                )
            }
            Synth::UnknownName => {
                let u = b.temp(Ty::Unknown);
                let v = b.unknown_name_body(u, span);
                ("unknown.<typeof>".to_string(), vec![u], Ty::Str, Some(v))
            }
            Synth::FieldShow(t) => {
                let obj = b.temp(t.clone());
                let fid = b.temp(Ty::INT);
                b.access_body(t, Access::Show, obj, fid, None, span);
                (format!("{t}.<show field>"), vec![obj, fid], Ty::Str, None)
            }
            Synth::Export(i, gc) => {
                let (name, params, ret) = b.export_body(*i, *gc);
                (name, params, ret, None)
            }
            Synth::CVariadic(f, extra) => {
                let sig = b.cx.sig(*f);
                let name = b.cx.program.func(*f).name.clone();
                let params: Vec<Local> = sig
                    .params
                    .iter()
                    .chain(extra)
                    .map(|t| b.temp(t.clone()))
                    .collect();
                let loc = b.loc(b.cx.program.func(*f).span);
                let msg = format!("`{name}` is a C function: it needs a native build");
                b.terminate(Terminator::Panic {
                    msg: Operand::Const(Const::Str(msg)),
                    loc,
                });
                let tys: Vec<String> = extra.iter().map(|t| t.to_string()).collect();
                (
                    format!("{name}<...{}>", tys.join(", ")),
                    params,
                    sig.ret,
                    None,
                )
            }
        };
        if let Some(v) = value {
            b.terminate(Terminator::Return(Some(v)));
        }
        // An exception from a call (a JSON writer's unchecked `TypeError`, #363): back to the
        // caller with it pending. (Not `propagate_exception`: this builder stands in for the
        // entry function, which would report it as uncaught.)
        if let Some(pb) = b.propagate {
            b.switch_to(pb);
            let term = match &ret {
                Ty::Void | Ty::Never | Ty::Error => Terminator::Return(None),
                t => Terminator::Return(Some(Operand::Const(Const::Undef(t.clone())))),
            };
            b.terminate(term);
        }
        let blocks = b
            .blocks
            .into_iter()
            .enumerate()
            .map(|(i, (stmts, term))| mir::BasicBlock {
                term_loc: b.term_locs.get(&(i as u32)).copied().unwrap_or_default(),
                stmts,
                term: term.unwrap_or(Terminator::Unreachable),
            })
            .collect();
        // (Export wrappers are the program's own: always compiled, no caller locations.)
        let own = matches!(what, Synth::Export(..));
        mir::Function {
            name,
            library: !own,
            track_caller: !own,
            params,
            ret,
            locals: b.locals,
            blocks,
        }
    }

    /// `__TypeInfo<seen>`.
    fn type_info_ty(&self, seen: &Ty) -> Ty {
        let sid = self.core_struct("__TypeInfo");
        self.program
            .struct_ty(sid)
            .subst(Ty::type_owner(sid), std::slice::from_ref(seen))
    }

    /// The type of field `field` of core class `class` seen through type arguments `args`.
    fn core_field_ty(&self, class: &str, field: &str, args: &[Ty]) -> (u32, Ty) {
        let sid = self.core_struct(class);
        let (i, f) = self
            .program
            .struct_def(sid)
            .field(field)
            .expect("core field");
        (i as u32, f.ty.subst(Ty::type_owner(sid), args))
    }

    fn instance(&mut self, id: FnId, subst: Subst) -> FnId {
        let base = self.program.fns.len();
        match self
            .instances
            .iter()
            .position(|(f, a)| *f == id && *a == subst)
        {
            Some(i) => FnId((base + i) as u32),
            None if subst
                .iter()
                .flat_map(|(_, args)| args)
                .any(pikoc_sema::expansive::too_big) =>
            {
                let f = self.program.func(id);
                if self.reported.insert((f.name_span.start, f.name_span.end)) {
                    self.diags.push(
                        Diagnostic::error(
                            codes::ENDLESS_GENERIC,
                            format!("`{}` would need endlessly many versions of itself", f.name),
                        )
                        .primary(
                            f.name_span,
                            "it gets to itself with a bigger type each time",
                        )
                        .note("a generic function is compiled once per set of type arguments")
                        .help("call it with the same type arguments, or take an `unknown`"),
                    );
                }
                id
            }
            None => {
                self.instances.push((id, subst));
                FnId((base + self.instances.len() - 1) as u32)
            }
        }
    }

    /// The adapter that lets named function `id` be called as a function value (it takes
    /// and ignores an environment). Ids are assigned after all instances.
    fn fn_value(&mut self, id: FnId) -> FnId {
        if let Some((_, a)) = self.fn_values.iter().find(|(f, _)| *f == id) {
            return *a;
        }
        // Placeholder id (high range); fixed up in `build_fn_values`.
        let a = FnId(u32::MAX - self.fn_values.len() as u32);
        self.fn_values.push((id, a));
        a
    }

    /// The adapter calling method `m` on the receiver its environment holds, so that `obj.m`
    /// can be a function value (#151).
    fn bound_value(&mut self, m: FnId, slot: Option<u32>, recv: Ty) -> FnId {
        if let Some((.., a)) = self
            .bound_values
            .iter()
            .find(|(f, s, r, _)| *f == m && *s == slot && *r == recv)
        {
            return *a;
        }
        let a =
            FnId(u32::MAX - (self.fn_values.len() + self.bound_values.len()) as u32 - 1_000_000);
        self.bound_values.push((m, slot, recv, a));
        a
    }

    /// The adapter giving a function value of type `from` the expected type `to`, which takes
    /// more parameters (#361).
    fn padded_value(&mut self, from: &Ty, to: &Ty) -> FnId {
        if let Some((.., a)) = self
            .padded_values
            .iter()
            .find(|(f, t, _)| f == from && t == to)
        {
            return *a;
        }
        let a = FnId(u32::MAX - self.padded_values.len() as u32 - 2_000_000);
        self.padded_values.push((from.clone(), to.clone(), a));
        a
    }

    /// Appends the function-value adapters and patches references to them.
    fn build_fn_values(&mut self, fns: &mut Vec<mir::Function>) {
        let mut map = HashMap::new();
        for (from, to, placeholder) in self.padded_values.clone() {
            let real = FnId(fns.len() as u32);
            map.insert(placeholder, real);
            let (Ty::Fn(fps, _, _), Ty::Fn(tps, tr, _)) = (&from, &to) else {
                unreachable!("padded values are functions")
            };
            let mut locals = vec![LocalDecl {
                ty: Ty::Ref(Box::new(Ty::Tuple(vec![from.clone()]))),
                name: Some("env".into()),
            }];
            for t in tps.iter() {
                locals.push(LocalDecl {
                    ty: t.clone(),
                    name: None,
                });
            }
            let params: Vec<Local> = (0..=tps.len() as u32).map(Local).collect();
            locals.push(LocalDecl {
                ty: from.clone(),
                name: Some("f".into()),
            });
            let inner = Local(locals.len() as u32 - 1);
            let ret = (**tr).clone();
            let result = has_value(&ret).then(|| {
                locals.push(LocalDecl {
                    ty: ret.clone(),
                    name: None,
                });
                Local(locals.len() as u32 - 1)
            });
            let mut args = vec![Operand::Copy(Place::local(inner))];
            args.extend(
                params[1..=fps.len()]
                    .iter()
                    .map(|l| Operand::Copy(Place::local(*l))),
            );
            fns.push(mir::Function {
                name: "<padded>".into(),
                library: true,
                track_caller: false,
                params,
                ret,
                locals,
                blocks: vec![
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: vec![mir::Statement {
                            place: Place::local(inner),
                            rvalue: Rvalue::Use(Operand::Copy(Place::deref(Local(0)).field(0))),
                            loc: Loc::default(),
                        }],
                        term: Terminator::Call {
                            callee: Callee::Indirect,
                            args,
                            dest: result.map(Place::local),
                            next: BlockId(1),
                            loc: Loc::default(),
                        },
                    },
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: Vec::new(),
                        term: Terminator::Return(result.map(|r| Operand::Copy(Place::local(r)))),
                    },
                ],
            });
        }
        for (m, slot, recv, placeholder) in self.bound_values.clone() {
            let real = FnId(fns.len() as u32);
            map.insert(placeholder, real);
            let sig = self.types.sigs[m.0 as usize].clone();
            let mut locals = vec![LocalDecl {
                ty: Ty::Ref(Box::new(Ty::Tuple(vec![recv.clone()]))),
                name: Some("env".into()),
            }];
            for t in &sig.params {
                locals.push(LocalDecl {
                    ty: t.clone(),
                    name: None,
                });
            }
            let params: Vec<Local> = (0..=sig.params.len() as u32).map(Local).collect();
            locals.push(LocalDecl {
                ty: recv.clone(),
                name: Some("this".into()),
            });
            let this = Local(locals.len() as u32 - 1);
            let result = has_value(&sig.ret).then(|| {
                locals.push(LocalDecl {
                    ty: sig.ret.clone(),
                    name: None,
                });
                Local(locals.len() as u32 - 1)
            });
            let mut args = vec![Operand::Copy(Place::local(this))];
            args.extend(params[1..].iter().map(|l| Operand::Copy(Place::local(*l))));
            // Called as a value, every argument is given.
            for d in &self.program.func(m).defaults {
                if d.is_some() {
                    args.push(Operand::Const(Const::Bool(true)));
                }
            }
            let callee = match slot {
                Some(slot) => Callee::Virtual { slot, decl: m },
                None => Callee::Fn(m),
            };
            fns.push(mir::Function {
                name: format!("{}<bound>", self.program.func(m).name),
                library: true,
                track_caller: false,
                params,
                ret: sig.ret.clone(),
                locals,
                blocks: vec![
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: vec![mir::Statement {
                            place: Place::local(this),
                            rvalue: Rvalue::Use(Operand::Copy(Place::deref(Local(0)).field(0))),
                            loc: Loc::default(),
                        }],
                        term: Terminator::Call {
                            callee,
                            args,
                            dest: result.map(Place::local),
                            next: BlockId(1),
                            loc: Loc::default(),
                        },
                    },
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: Vec::new(),
                        term: Terminator::Return(result.map(|r| Operand::Copy(Place::local(r)))),
                    },
                ],
            });
        }
        for (f, placeholder) in self.fn_values.clone() {
            let real = FnId(fns.len() as u32);
            map.insert(placeholder, real);
            let sig = self.sig(f);
            let mut locals = vec![LocalDecl {
                ty: Ty::Ref(Box::new(Ty::Tuple(Vec::new()))),
                name: Some("env".into()),
            }];
            for t in &sig.params {
                locals.push(LocalDecl {
                    ty: t.clone(),
                    name: None,
                });
            }
            let result = has_value(&sig.ret).then(|| {
                locals.push(LocalDecl {
                    ty: sig.ret.clone(),
                    name: None,
                });
                Local(locals.len() as u32 - 1)
            });
            let params: Vec<Local> = (0..=sig.params.len() as u32).map(Local).collect();
            let mut args: Vec<Operand> = params[1..]
                .iter()
                .map(|l| Operand::Copy(Place::local(*l)))
                .collect();
            // Called as a value, every argument is given.
            for d in &self.program.func(f).defaults {
                if d.is_some() {
                    args.push(Operand::Const(Const::Bool(true)));
                }
            }
            fns.push(mir::Function {
                name: format!("{}<value>", self.program.func(f).name),
                library: true,
                track_caller: false,
                params,
                ret: sig.ret.clone(),
                locals,
                blocks: vec![
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: Vec::new(),
                        term: Terminator::Call {
                            callee: Callee::Fn(f),
                            args,
                            dest: result.map(Place::local),
                            next: BlockId(1),
                            loc: Loc::default(),
                        },
                    },
                    mir::BasicBlock {
                        term_loc: Default::default(),
                        stmts: Vec::new(),
                        term: Terminator::Return(result.map(|r| Operand::Copy(Place::local(r)))),
                    },
                ],
            });
        }
        if map.is_empty() {
            return;
        }
        for f in fns.iter_mut() {
            for b in &mut f.blocks {
                for st in &mut b.stmts {
                    if let Rvalue::Closure(id, _) = &mut st.rvalue
                        && let Some(real) = map.get(id)
                    {
                        *id = *real;
                    }
                }
            }
        }
    }

    /// The itable index for `imp` (a struct or class) used as interface `iface`.
    fn itable(&mut self, imp: StructId, args: &[Ty], iface: StructId) -> u32 {
        let key = Imp::Type(imp, args.to_vec());
        if let Some(i) = self
            .itables
            .iter()
            .position(|(a, b)| *a == key && *b == iface)
        {
            return i as u32;
        }
        // A generic implementer's methods, and a generic interface's defaults, are instances:
        // made now, while lowering still lowers the instances it asks for (`build_itables` runs
        // after).
        let idef = self.program.struct_def(iface);
        let wanted: Vec<(String, FnId)> = idef.methods.clone();
        for (name, ifn) in wanted {
            match self.impl_method(imp, iface, ifn, &name) {
                Some(f) if !args.is_empty() => {
                    self.instance(f, vec![(Ty::type_owner(imp), args.to_vec())]);
                }
                Some(_) => {}
                None => {
                    let d = if self.program.struct_def(iface).methods_named(&name).len() > 1 {
                        ifn
                    } else {
                        self.default_method(imp, &name).unwrap_or(ifn)
                    };
                    self.default_entry(imp, args, d);
                }
            }
        }
        let mut ty = self.program.struct_ty(imp);
        if let Ty::Class(_, _, a) | Ty::Struct(_, _, a) = &mut ty {
            *a = args.to_vec().into();
        }
        let tag = self.unknown_tag(&ty);
        self.itable_tags.push(tag);
        self.itables.push((key, iface));
        self.itables.len() as u32 - 1
    }

    /// The itable index for enum `eid` used as interface `iface` (#51). A generic interface's
    /// defaults it doesn't override are instances, made now as for structs.
    fn enum_itable(&mut self, eid: EnumId, args: &[Ty], iface: StructId) -> u32 {
        let key = Imp::Enum(eid, args.to_vec());
        if let Some(i) = self
            .itables
            .iter()
            .position(|(a, b)| *a == key && *b == iface)
        {
            return i as u32;
        }
        // (A generic enum's methods are instances for its arguments, made now, #51.)
        let wanted: Vec<(String, FnId)> = self.program.struct_def(iface).methods.clone();
        for (name, ifn) in wanted {
            match self.types.enum_impl_methods.get(&(eid, ifn)).copied() {
                Some(m) => {
                    self.enum_method_instance(m, args);
                }
                None => {
                    let d = self.enum_default(eid, &name).unwrap_or(ifn);
                    self.enum_default_entry(eid, args, d);
                }
            }
        }
        let name = self.program.enums[eid.0 as usize].name.as_str().into();
        let tag = self.unknown_tag(&Ty::Enum(eid, name, args.to_vec().into()));
        self.itable_tags.push(tag);
        self.itables.push((key, iface));
        self.itables.len() as u32 - 1
    }

    /// The default of `name` among the interfaces enum `eid` implements.
    fn enum_default(&self, eid: EnumId, name: &str) -> Option<FnId> {
        self.program
            .structs
            .iter()
            .enumerate()
            .filter(|(j, d)| {
                d.is_interface
                    && self
                        .program
                        .enum_iface_args(eid, StructId(*j as u32))
                        .is_some()
            })
            .filter_map(|(_, d)| d.method(name).filter(|f| !d.abstract_fns.contains(f)))
            .next()
    }

    /// An interface default as enum `eid`'s itable entry: its instance when its interface is
    /// generic.
    fn enum_default_entry(&mut self, eid: EnumId, args: &[Ty], d: FnId) -> FnId {
        let f = self.program.func(d);
        let Some(k) = f.this.map(|t| t.1).or(f.owner) else {
            return d;
        };
        if self.program.struct_def(k).generics.is_empty() {
            return d;
        }
        let kargs = self.enum_iface_args_for(eid, args, k);
        self.instance(d, vec![(Ty::type_owner(k), kargs)])
    }

    /// The type arguments of interface `k` as `eid<args>` implements it.
    fn enum_iface_args_for(&self, eid: EnumId, args: &[Ty], k: StructId) -> Vec<Ty> {
        self.program
            .enum_iface_args(eid, k)
            .unwrap_or_default()
            .iter()
            .map(|t| t.subst(Ty::enum_owner(eid), args))
            .collect()
    }

    /// Enum method `m` for the enum's type arguments `args` (the method's first type
    /// parameters are the enum's): itself, or its instance.
    fn enum_method_instance(&mut self, m: FnId, args: &[Ty]) -> FnId {
        if args.is_empty() {
            m
        } else {
            self.instance(m, vec![(m.0, args.to_vec())])
        }
    }

    /// The itable entry for the interface default `d` when `imp<args>` doesn't implement the
    /// method: `d` itself, or its instance when its interface is generic (#51).
    fn default_entry(&mut self, imp: StructId, args: &[Ty], d: FnId) -> FnId {
        match self.program.method_subst(imp, args, d) {
            Some(subst) => self.instance(d, vec![subst]),
            None => d,
        }
    }

    /// The generic function an instance id stands for (other ids are themselves).
    fn generic_of(&self, f: FnId) -> FnId {
        let base = self.program.fns.len();
        match (f.0 as usize).checked_sub(base) {
            Some(i) if i < self.instances.len() => self.instances[i].0,
            _ => f,
        }
    }

    /// The method of `imp` implementing interface method `ifn` (named `name`), if it has one.
    fn impl_method(&self, imp: StructId, iface: StructId, ifn: FnId, name: &str) -> Option<FnId> {
        let def = self.program.struct_def(imp);
        let idef = self.program.struct_def(iface);
        let chosen = self.types.impl_methods.get(&(imp, ifn)).copied();
        // With overloads, only the one the type checker paired implements it.
        let overloaded = idef.methods_named(name).len() > 1 || def.methods_named(name).len() > 1;
        let single = if overloaded { None } else { def.method(name) };
        chosen.or(single)
    }

    /// Builds every requested itable. An implementer's method gets an adapter function that
    /// takes the interface value, unpacks the object and calls the method (virtually if it's
    /// virtual); a method the type doesn't define uses the interface's default.
    fn build_itables(&mut self, fns: &mut Vec<mir::Function>) -> Vec<Vec<FnId>> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.itables.len() {
            let (imp, iface) = self.itables[i].clone();
            let (imp, imp_args) = match imp {
                Imp::Type(s, a) => (s, a),
                Imp::Enum(eid, eargs) => {
                    let idef = self.program.struct_def(iface);
                    let mut entries = Vec::new();
                    for (name, ifn) in idef.methods.clone() {
                        let entry = match self.types.enum_impl_methods.get(&(eid, ifn)).copied() {
                            Some(m) => {
                                let id = FnId(fns.len() as u32);
                                let m = self.enum_method_instance(m, &eargs);
                                let adapter = self.enum_adapter(eid, &eargs, iface, ifn, m);
                                fns.push(adapter);
                                id
                            }
                            None => {
                                let d = self.enum_default(eid, &name).unwrap_or(ifn);
                                self.enum_default_entry(eid, &eargs, d)
                            }
                        };
                        entries.push(entry);
                    }
                    out.push(entries);
                    i += 1;
                    continue;
                }
            };
            let idef = self.program.struct_def(iface);
            let def = self.program.struct_def(imp);
            let mut entries = Vec::new();
            for (name, ifn) in &idef.methods {
                let entry = match self.impl_method(imp, iface, *ifn, name) {
                    Some(f) => {
                        let slot = def
                            .slot_of(f)
                            .filter(|_| def.is_class && imp_args.is_empty());
                        // (A generic implementer's method: its instance, made by `itable`.)
                        let f = if imp_args.is_empty() {
                            f
                        } else {
                            self.instance(f, vec![(Ty::type_owner(imp), imp_args.clone())])
                        };
                        let id = FnId(fns.len() as u32);
                        let adapter = self.adapter(imp, &imp_args, iface, *ifn, f, slot, fns);
                        fns.push(adapter);
                        id
                    }
                    // (An overloaded name: the interface method's own default, by its id.)
                    None if idef.methods_named(name).len() > 1 => {
                        self.default_entry(imp, &imp_args, *ifn)
                    }
                    None => {
                        let d = self.default_method(imp, name).unwrap_or(*ifn);
                        self.default_entry(imp, &imp_args, d)
                    }
                };
                entries.push(entry);
            }
            out.push(entries);
            i += 1;
        }
        out
    }

    /// The default implementation of `name` among the interfaces `imp` implements.
    fn default_method(&self, imp: StructId, name: &str) -> Option<FnId> {
        self.program
            .structs
            .iter()
            .enumerate()
            .filter(|(j, d)| d.is_interface && self.program.implements(imp, StructId(*j as u32)))
            .filter_map(|(_, d)| d.method(name).filter(|f| !d.abstract_fns.contains(f)))
            .next()
    }

    /// `fn(self: Iface, args…) { return method(IfaceData(self), args…) }`
    #[allow(clippy::too_many_arguments)]
    fn adapter(
        &mut self,
        imp: StructId,
        imp_args: &[Ty],
        iface: StructId,
        ifn: FnId,
        method: FnId,
        slot: Option<u32>,
        fns: &[mir::Function],
    ) -> mir::Function {
        let mut sig = self.sig(ifn);
        // A generic interface's method, with the type arguments `imp` implements it with (#51).
        if let Some((o, targs)) = self.program.method_subst(imp, imp_args, ifn) {
            sig.params = sig.params.iter().map(|p| p.subst(o, &targs)).collect();
            sig.ret = sig.ret.subst(o, &targs);
        }
        let sig = &sig;
        let def = self.program.struct_def(imp);
        let imp_ty = match self.program.struct_ty(imp) {
            Ty::Class(s, n, _) if !imp_args.is_empty() => Ty::Class(s, n, imp_args.into()),
            Ty::Struct(s, n, _) if !imp_args.is_empty() => Ty::Struct(s, n, imp_args.into()),
            t => t,
        };
        let data_ty = if def.is_class {
            imp_ty
        } else {
            Ty::Ref(Box::new(imp_ty))
        };
        let mut locals = vec![LocalDecl {
            ty: self.program.struct_ty(iface),
            name: Some("self".into()),
        }];
        for t in &sig.params {
            locals.push(LocalDecl {
                ty: t.clone(),
                name: None,
            });
        }
        let data = Local(locals.len() as u32);
        locals.push(LocalDecl {
            ty: data_ty,
            name: None,
        });
        let ret = sig.ret.clone();
        let result = has_value(&ret).then(|| {
            locals.push(LocalDecl {
                ty: ret.clone(),
                name: None,
            });
            Local(locals.len() as u32 - 1)
        });
        let params: Vec<Local> = (0..=sig.params.len() as u32).map(Local).collect();
        let mut args = vec![Operand::Copy(Place::local(data))];
        args.extend(params[1..].iter().map(|l| Operand::Copy(Place::local(*l))));
        let callee = match slot {
            Some(slot) => Callee::Virtual { slot, decl: method },
            None => Callee::Fn(method),
        };
        let _ = fns;
        let blocks = vec![
            mir::BasicBlock {
                term_loc: Default::default(),
                stmts: vec![mir::Statement {
                    place: Place::local(data),
                    rvalue: Rvalue::IfaceData(Operand::Copy(Place::local(Local(0)))),
                    loc: Loc::default(),
                }],
                term: Terminator::Call {
                    callee,
                    args,
                    dest: result.map(Place::local),
                    next: BlockId(1),
                    loc: Loc::default(),
                },
            },
            mir::BasicBlock {
                term_loc: Default::default(),
                stmts: Vec::new(),
                term: Terminator::Return(result.map(|r| Operand::Copy(Place::local(r)))),
            },
        ];
        mir::Function {
            library: true,
            track_caller: true,
            name: format!(
                "{}.{}<{}>",
                def.name,
                self.program
                    .func(self.generic_of(method))
                    .name
                    .rsplit('.')
                    .next()
                    .unwrap_or("?"),
                self.program.struct_def(iface).name
            ),
            params,
            ret,
            locals,
            blocks,
        }
    }

    /// `fn(self: Iface, args…) { return method(*IfaceData(self), args…) }` for an enum's
    /// method (`this` by value, from the box the interface value holds, #51).
    fn enum_adapter(
        &mut self,
        eid: EnumId,
        eargs: &[Ty],
        iface: StructId,
        ifn: FnId,
        method: FnId,
    ) -> mir::Function {
        let mut sig = self.sig(ifn);
        let decl = self.program.func(ifn);
        if let Some(k) = decl.this.map(|t| t.1).or(decl.owner)
            && !self.program.struct_def(k).generics.is_empty()
        {
            let targs = self.enum_iface_args_for(eid, eargs, k);
            let o = Ty::type_owner(k);
            sig.params = sig.params.iter().map(|p| p.subst(o, &targs)).collect();
            sig.ret = sig.ret.subst(o, &targs);
        }
        let enum_ty = Ty::Enum(
            eid,
            self.program.enum_def(eid).name.as_str().into(),
            eargs.into(),
        );
        let mut locals = vec![LocalDecl {
            ty: self.program.struct_ty(iface),
            name: Some("self".into()),
        }];
        for t in &sig.params {
            locals.push(LocalDecl {
                ty: t.clone(),
                name: None,
            });
        }
        let data = Local(locals.len() as u32);
        locals.push(LocalDecl {
            ty: Ty::Ref(Box::new(enum_ty)),
            name: None,
        });
        let ret = sig.ret.clone();
        let result = has_value(&ret).then(|| {
            locals.push(LocalDecl {
                ty: ret.clone(),
                name: None,
            });
            Local(locals.len() as u32 - 1)
        });
        let params: Vec<Local> = (0..=sig.params.len() as u32).map(Local).collect();
        let this = Place {
            base: mir::Base::Deref(data),
            proj: Vec::new(),
        };
        let mut args = vec![Operand::Copy(this)];
        args.extend(params[1..].iter().map(|l| Operand::Copy(Place::local(*l))));
        let blocks = vec![
            mir::BasicBlock {
                term_loc: Default::default(),
                stmts: vec![mir::Statement {
                    place: Place::local(data),
                    rvalue: Rvalue::IfaceData(Operand::Copy(Place::local(Local(0)))),
                    loc: Loc::default(),
                }],
                term: Terminator::Call {
                    callee: Callee::Fn(method),
                    args,
                    dest: result.map(Place::local),
                    next: BlockId(1),
                    loc: Loc::default(),
                },
            },
            mir::BasicBlock {
                term_loc: Default::default(),
                stmts: Vec::new(),
                term: Terminator::Return(result.map(|r| Operand::Copy(Place::local(r)))),
            },
        ];
        mir::Function {
            library: true,
            track_caller: true,
            name: format!(
                "{}.{}<{}>",
                self.program.enum_def(eid).name,
                self.program
                    .func(self.generic_of(method))
                    .name
                    .rsplit('.')
                    .next()
                    .unwrap_or("?"),
                self.program.struct_def(iface).name
            ),
            params,
            ret,
            locals,
            blocks,
        }
    }

    #[allow(dead_code)]
    fn not_implemented(&mut self, span: Span, what: &str) {
        if !self.reported.insert((span.start, span.end)) {
            return;
        }
        self.diags.push(
            Diagnostic::error(
                codes::NOT_IMPLEMENTED,
                format!("{what} isn't implemented yet"),
            )
            .primary(span, "not supported by this compiler version"),
        );
    }

    fn function(&mut self, id: FnId) -> mir::Function {
        let f = self.program.func(id);
        let sig = self.sig(id);
        let local_tys = self.local_tys(id);
        let mut b = FnBuilder {
            cx: self,
            hir_fn: f,
            fn_id: id,
            locals: Vec::new(),
            blocks: vec![(Vec::new(), None)],
            term_locs: HashMap::new(),
            cur: BlockId(0),
            loops: Vec::new(),
            handlers: Vec::new(),
            finallies: Vec::new(),
            guards: Vec::new(),
            panicking: None,
            propagate: None,
            generator: None,
            read_early: HashSet::new(),
        };
        for (i, (l, t)) in f.locals.iter().zip(local_tys.iter()).enumerate() {
            // A struct's `this` is passed by reference (a class's is already one).
            let is_this = f.this.is_some_and(|(this, sid)| {
                let d = b.cx.program.struct_def(sid);
                this.0 as usize == i && !d.is_class && !d.is_interface
            });
            // A boxed variable's local holds a reference to its heap cell.
            let ty = if is_this || l.boxed {
                Ty::Ref(Box::new(t.clone()))
            } else {
                t.clone()
            };
            b.locals.push(LocalDecl {
                ty,
                name: Some(l.name.clone()),
            });
        }
        // Parameters arrive by value; a boxed one moves into its cell first.
        let mut params: Vec<Local> = Vec::new();
        let mut env = None;
        if let Some(info) = &f.closure {
            let tys: Vec<Ty> = info
                .captures
                .iter()
                .map(|c| b.locals[c.inner.0 as usize].ty.clone())
                .collect();
            let e = b.temp(Ty::Ref(Box::new(Ty::Tuple(tys))));
            params.push(e);
            env = Some(e);
        } else if let Some((this, _)) = f.this {
            params.push(Local(this.0));
        }
        for p in &f.params {
            if f.local(*p).boxed {
                let t = local_tys[p.0 as usize].clone();
                let incoming = b.temp(t.clone());
                params.push(incoming);
                b.assign(
                    Place::local(Local(p.0)),
                    Rvalue::BoxNew(t, Operand::Copy(Place::local(incoming))),
                    f.span,
                );
            } else {
                params.push(Local(p.0));
            }
        }
        // `void` parameters a closure was given beyond its own (`() => …` as a `(v: void) => R`,
        // #88): received and ignored.
        if f.closure.is_some() {
            for t in sig.params.iter().skip(f.params.len()) {
                params.push(b.temp(t.clone()));
            }
        }
        // A flag per defaulted parameter: whether the caller gave it.
        let mut defaulted = Vec::new();
        for (k, d) in f.defaults.iter().enumerate() {
            if d.is_some() {
                let flag = b.temp(Ty::Bool);
                params.push(flag);
                defaulted.push((k, flag));
            }
        }
        if let (Some(e), Some(info)) = (env, &f.closure) {
            // The captures, from the environment.
            for (i, c) in info.captures.iter().enumerate() {
                b.assign(
                    Place::local(Local(c.inner.0)),
                    Rvalue::Use(Operand::Copy(Place::deref(e).field(i as u32))),
                    f.span,
                );
            }
        }
        for (k, flag) in defaulted {
            // `if (!given) param = default`
            let fill = b.new_block();
            let go_on = b.new_block();
            b.terminate(Terminator::Branch {
                cond: Operand::Copy(Place::local(flag)),
                then: go_on,
                else_: fill,
            });
            b.switch_to(fill);
            let d = f.defaults[k].as_ref().expect("defaulted");
            let v = b.expr(d);
            let p = b.place(Var::Local(f.params[k]));
            b.assign(p, Rvalue::Use(v), d.span);
            b.terminate(Terminator::Goto(go_on));
            b.switch_to(go_on);
        }
        // A generator: dispatch on the state first (filled in once the body is lowered).
        let dispatch = match (f.generator, env, &f.closure) {
            (true, Some(e), Some(info)) => {
                b.generator = Some(GenState {
                    env: e,
                    captures: info.captures.len() as u32,
                    yields: Vec::new(),
                });
                let d = b.new_block();
                let start = b.new_block();
                b.terminate(Terminator::Goto(d));
                b.switch_to(start);
                Some((d, start))
            }
            _ => None,
        };
        let value = b.block(&f.body);
        if let Some((d, start)) = dispatch {
            b.finish_generator(d, start, &sig.ret, f.span);
        }
        let ret = if f.is_entry {
            Ty::Void
        } else {
            sig.ret.clone()
        };
        if f.is_entry {
            b.exit_hooks(f.span);
        }
        let term = match ret {
            Ty::Void | Ty::Never | Ty::Error => Terminator::Return(None),
            // No value where one is needed: the body diverged, so the end can't be reached.
            _ if value == Operand::Const(Const::Void) => Terminator::Unreachable,
            _ => Terminator::Return(Some(value)),
        };
        b.terminate(term);
        if let Some(pb) = b.propagate {
            b.switch_to(pb);
            b.propagate_exception(&ret, f.span);
        }
        let blocks = b
            .blocks
            .into_iter()
            .enumerate()
            .map(|(i, (stmts, term))| mir::BasicBlock {
                term_loc: b.term_locs.get(&(i as u32)).copied().unwrap_or_default(),
                stmts,
                term: term.unwrap_or(Terminator::Unreachable),
            })
            .collect();
        mir::Function {
            name: f.name.clone(),
            library: f.span.file != b.cx.file_id,
            // Core library and `std/` code: its panics are reported at the program's call
            // into it (decision 322).
            track_caller: b.cx.program.prelude_files.contains(&f.span.file)
                || b.cx.program.std_files.contains(&f.span.file),
            // A method's `this` reference (or a closure's environment) comes first.
            params,
            ret,
            locals: b.locals,
            blocks,
        }
    }
}

/// A bounds check that must run before an element place is used: `idx` against the length
/// of the array at `base`.
#[derive(Clone)]
struct Check {
    idx: Local,
    base: Place,
    span: Span,
}

#[derive(Clone)]
struct LoopTarget {
    brk: BlockId,
    cont: BlockId,
    result: Option<Place>,
}

struct FnBuilder<'c, 'a> {
    cx: &'c mut Cx<'a>,
    hir_fn: &'a hir::Function,
    fn_id: FnId,
    locals: Vec<LocalDecl>,
    blocks: Vec<(Vec<mir::Statement>, Option<Terminator>)>,
    /// Where each block's `return` is (coverage, #70), by block.
    term_locs: HashMap<u32, Loc>,
    cur: BlockId,
    loops: Vec<LoopTarget>,
    /// Where a raised exception goes: the enclosing `try`s' dispatch blocks, innermost last.
    handlers: Vec<BlockId>,
    /// The enclosing `finally` blocks, innermost last, with the loop and handler depths
    /// outside their `try` (`return`, `break` and `continue` run them on the way out).
    /// The expressions live in the HIR, which outlives the builder.
    finallies: Vec<(Fin, usize, usize)>,
    /// The handlers of the panic guards around the code being lowered, outermost first: a
    /// generator's `yield` leaves them (the step returns) and re-arms them on resuming.
    guards: Vec<BlockId>,
    /// In a `finally` that runs for a panic: the block that lets the panic go on.
    panicking: Option<BlockId>,
    /// The block that passes an exception on to the caller (made when first needed).
    propagate: Option<BlockId>,
    /// A generator step function's state machine.
    generator: Option<GenState>,
    /// Operands to copy as they're read: a later one may change what they were read from.
    read_early: HashSet<hir::ExprId>,
}

/// A field whose assignment calls code: there's no place to write to.
enum Through {
    /// `rec.name` of a `Map<string, V>`: `rec.get("name")`, `rec.set("name", …)` (#383).
    Record {
        recv: Operand,
        key: Operand,
        get: FnId,
        set: FnId,
        ty: Ty,
        map: Ty,
    },
    /// A property with accessors.
    Accessor {
        recv: Operand,
        getter: Option<FnId>,
        setter: FnId,
        ty: Ty,
    },
    /// `obj[i]` of a type with `operator []` and `operator []=`.
    Element {
        /// The object, or the struct's place.
        object: Place,
        object_ty: Ty,
        index: Operand,
        get: Option<FnId>,
        set: FnId,
        ty: Ty,
    },
    /// A field, at `path`, of a struct in a reactive cell.
    CellField {
        cell: Operand,
        cell_ty: Ty,
        whole: Ty,
        path: Vec<u32>,
    },
}

/// Code that runs whenever control leaves a region (`return`, `break`, `continue`).
#[derive(Clone, Copy)]
enum Fin {
    /// A `finally` block (its `try` is also a panic guard) and the number of guards outside
    /// it.
    Finally(*const Expr, usize),
    /// An `arena` block: its named locals (`a..b`) and the temporaries from `c` on are
    /// cleared, then it's closed.
    Arena(usize, usize, usize, Span),
    /// A `for-of` over an iterator that's left early: `it.return()` (the iterator's local and
    /// its `return` method), so a generator runs its `finally` blocks (#424).
    IterReturn(Local, FnId, Span),
}

/// A generator step function: its environment holds the captures, then the state (0: not
/// started, `k`: after the `k`th yield, -1: done), then a slot per local.
struct GenState {
    env: Local,
    captures: u32,
    /// Per `yield`: the block that saves the frame and returns the value (filled in at the
    /// end, when every local is known), the value, and where the next call resumes.
    yields: Vec<(BlockId, Local, BlockId)>,
}

fn has_value(t: &Ty) -> bool {
    !matches!(t, Ty::Void | Ty::Never | Ty::Error)
}

/// Whether `<`/`>` on values of `t` compare them as values (field by field, or through a struct's
/// own `compareTo`) rather than as primitives.
fn orders_by_value(t: &Ty) -> bool {
    match t.erase() {
        Ty::Struct(..) | Ty::Enum(..) | Ty::Tuple(_) | Ty::Fixed(..) | Ty::Range(_) => true,
        Ty::Nullable(inner) => orders_by_value(&inner),
        _ => false,
    }
}

fn bin_op(op: ast::BinOp) -> mir::BinOp {
    use ast::BinOp as A;
    use mir::BinOp as M;
    match op {
        A::Add => M::Add,
        A::Sub => M::Sub,
        A::Mul => M::Mul,
        A::Div => M::Div,
        A::Rem => M::Rem,
        A::Pow => M::Pow,
        A::Shl => M::Shl,
        A::Shr => M::Shr,
        A::UShr => M::UShr,
        A::BitAnd => M::BitAnd,
        A::BitOr => M::BitOr,
        A::BitXor => M::BitXor,
        A::Eq => M::Eq,
        A::Ne => M::Ne,
        A::Lt => M::Lt,
        A::Le => M::Le,
        A::Gt => M::Gt,
        A::Ge => M::Ge,
        A::And | A::Or | A::Nullish => unreachable!("lowered as control flow"),
    }
}

impl FnBuilder<'_, '_> {
    fn loc(&self, span: Span) -> Loc {
        // The file's index in `Program::files` (added on first use).
        let file = {
            let mut files = self.cx.loc_files.borrow_mut();
            match files.iter().position(|f| *f == span.file) {
                Some(i) => i,
                None => {
                    files.push(span.file);
                    files.len() - 1
                }
            }
        };
        let (line, col) = self.cx.sources.file(span.file).line_col(span.start);
        Loc {
            line: line as u32,
            col: col as u32,
            file: file as u32,
            span: Some(span),
        }
    }

    fn ty(&self, e: &Expr) -> Ty {
        self.cx.expr_ty(e.id)
    }

    /// Whether a top-level statement belongs to a module this thread's entry leaves out.
    /// (Static initializers run in every thread.)
    fn skipped(&self, s: &Stmt) -> bool {
        let span = match s {
            Stmt::Let { span, .. } => *span,
            Stmt::Expr(e) => {
                if let ExprKind::Call { callee, .. } = &e.kind
                    && let ExprKind::Fn(id) = callee.kind
                    && self.cx.program.static_inits.contains(&id)
                {
                    return false;
                }
                e.span
            }
        };
        self.cx.skip_files.contains(&span.file)
    }

    /// `T.name`, `T.kind`, `T.fields`, `T.methods` of a concrete type: constants (an array
    /// of `FieldInfo`/`MethodInfo` structs for the lists).
    fn type_info(&mut self, t: &Ty, member: hir::TypeMember, elem: &Ty, span: Span) -> Operand {
        use hir::TypeMember as M;
        let s = |v: String| Operand::Const(Const::Str(v));
        let def = match t {
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) | Ty::Iface(sid, _, args) => {
                Some((self.cx.program.struct_def(*sid), *sid, args.clone()))
            }
            _ => None,
        };
        // Private members only in the declaring module (spec §11.3).
        let visible = |n: &str, d: &hir::StructDef| {
            !n.starts_with("__") && (!d.private.contains(n) || d.name_span.file == span.file)
        };
        match member {
            M::Name => s(t.to_string()),
            M::Kind => s(kind_name(t).to_string()),
            M::Fields => {
                let fields: Vec<(String, String, Decorators)> = match &def {
                    Some((d, sid, args)) => d
                        .fields
                        .iter()
                        .filter(|f| visible(&f.name, d))
                        .map(|f| {
                            (
                                f.name.clone(),
                                f.ty.subst(Ty::type_owner(*sid), args).to_string(),
                                d.member_decorators
                                    .get(&f.name)
                                    .cloned()
                                    .unwrap_or_default(),
                            )
                        })
                        .collect(),
                    None => Vec::new(),
                };
                let dec_ty = self.info_decorator_ty("FieldInfo");
                let vals = fields
                    .into_iter()
                    .map(|(n, ty, ds)| {
                        let decs = self.decorator_infos(&dec_ty, &ds, span);
                        self.rvalue_to_temp(
                            Rvalue::Aggregate(elem.clone(), vec![s(n), s(ty), decs]),
                            elem.clone(),
                            span,
                        )
                    })
                    .collect();
                self.rvalue_to_temp(
                    Rvalue::ArrayNew(elem.clone(), vals),
                    Ty::Array(Box::new(elem.clone())),
                    span,
                )
            }
            M::Methods => {
                let names: Vec<(String, String, Decorators)> = match &def {
                    Some((d, sid, args)) => d
                        .methods
                        .iter()
                        .filter(|(n, _)| visible(n, d))
                        .map(|(n, f)| {
                            let sig = method_signature(
                                self.cx.program,
                                self.cx.types,
                                *f,
                                Ty::type_owner(*sid),
                                args,
                            );
                            (
                                n.clone(),
                                sig,
                                d.member_decorators.get(n).cloned().unwrap_or_default(),
                            )
                        })
                        .collect(),
                    None => Vec::new(),
                };
                let dec_ty = self.info_decorator_ty("MethodInfo");
                let vals = names
                    .into_iter()
                    .map(|(n, sig, ds)| {
                        let decs = self.decorator_infos(&dec_ty, &ds, span);
                        self.rvalue_to_temp(
                            Rvalue::Aggregate(elem.clone(), vec![s(n), s(sig), decs]),
                            elem.clone(),
                            span,
                        )
                    })
                    .collect();
                self.rvalue_to_temp(
                    Rvalue::ArrayNew(elem.clone(), vals),
                    Ty::Array(Box::new(elem.clone())),
                    span,
                )
            }
        }
    }

    /// A type written in the code, seen through the current instance's type arguments.
    fn mono(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        for (owner, args) in &self.cx.cur_subst {
            t = t.subst(*owner, args);
        }
        t
    }

    /// `arena { body }`: opens an arena, and closes it on every way out (the end, `return`,
    /// `break`/`continue`, exceptions); panics close it in the runtime.
    fn arena_block(
        &mut self,
        body: &hir::Block,
        named: (usize, usize),
        ty: Ty,
        span: Span,
    ) -> Operand {
        let result = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        self.builtin_call(Builtin::ArenaEnter, span);
        let first = (named.0, named.1, self.locals.len());
        let outer_handlers = self.handlers.len();
        self.finallies.push((
            Fin::Arena(first.0, first.1, first.2, span),
            self.loops.len(),
            outer_handlers,
        ));
        let on_exception = self.new_block();
        self.handlers.push(on_exception);
        let v = self.block(body);
        if let Some(r) = &result {
            self.assign(r.clone(), Rvalue::Use(v), span);
        }
        self.handlers.pop();
        self.finallies.pop();
        self.arena_exit(first, span);
        let done = self.new_block();
        self.terminate(Terminator::Goto(done));
        // An exception leaves the block: close the arena (moving the exception out of it) and
        // pass it on.
        self.switch_to(on_exception);
        self.clear_arena_locals(first, span);
        self.builtin_call(Builtin::ArenaExitRescue, span);
        let target = self.raise_target();
        self.terminate(Terminator::Goto(target));
        self.switch_to(done);
        match result {
            Some(r) => Operand::Copy(r),
            None => Operand::Const(Const::Void),
        }
    }

    /// Clears the locals an `arena` block declared (its named locals and its temporaries;
    /// they'd point into freed memory, and the runtime checks no root still does) and closes
    /// the arena.
    fn arena_exit(&mut self, locals: (usize, usize, usize), span: Span) {
        self.clear_arena_locals(locals, span);
        self.builtin_call(Builtin::ArenaExit, span);
    }

    fn clear_arena_locals(&mut self, (a, b, temps): (usize, usize, usize), span: Span) {
        for i in (a..b).chain(temps..self.locals.len()) {
            let t = self.locals[i].ty.clone();
            if self.cx.program.holds_refs(&t) {
                self.assign(
                    Place::local(Local(i as u32)),
                    Rvalue::Use(Operand::Const(Const::Undef(t))),
                    span,
                );
            }
        }
    }

    fn builtin_call(&mut self, b: Builtin, span: Span) {
        let loc = self.loc(span);
        let next = self.new_block();
        self.terminate(Terminator::Call {
            callee: Callee::Builtin(b),
            args: Vec::new(),
            dest: None,
            next,
            loc,
        });
        self.switch_to(next);
    }

    /// `object` (a `ptr<T>`) in a local, to read or write through.
    fn ptr_local(&mut self, object: &Expr) -> Local {
        let t = self.ty_of(object);
        let v = self.expr(object);
        let l = self.temp(t);
        self.assign(Place::local(l), Rvalue::Use(v), object.span);
        l
    }

    fn temp(&mut self, ty: Ty) -> Local {
        self.locals.push(LocalDecl { ty, name: None });
        Local(self.locals.len() as u32 - 1)
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push((Vec::new(), None));
        BlockId(self.blocks.len() as u32 - 1)
    }

    fn switch_to(&mut self, b: BlockId) {
        self.cur = b;
    }

    fn assign(&mut self, place: Place, rvalue: Rvalue, span: Span) {
        let loc = self.loc(span);
        self.blocks[self.cur.0 as usize]
            .0
            .push(mir::Statement { place, rvalue, loc });
    }

    /// Ends the current block (unless it already ended).
    fn terminate(&mut self, term: Terminator) {
        if self.blocks[self.cur.0 as usize].1.is_some() {
            return;
        }
        let throws = match &term {
            Terminator::Call {
                callee:
                    Callee::Fn(id) | Callee::Virtual { decl: id, .. } | Callee::Iface { decl: id, .. },
                ..
            } => self.cx.throws(*id),
            // A function value may throw whatever its type says, or (generic) anything.
            Terminator::Call {
                callee: Callee::Indirect,
                ..
            } => true,
            _ => false,
        };
        let Terminator::Call {
            callee,
            args,
            dest,
            next,
            loc,
        } = term
        else {
            self.blocks[self.cur.0 as usize].1 = Some(term);
            return;
        };
        if !throws {
            self.blocks[self.cur.0 as usize].1 = Some(Terminator::Call {
                callee,
                args,
                dest,
                next,
                loc,
            });
            return;
        }
        // A throwing call: afterwards, a pending exception goes to the handler.
        let check = self.new_block();
        self.blocks[self.cur.0 as usize].1 = Some(Terminator::Call {
            callee,
            args,
            dest,
            next: check,
            loc,
        });
        let pending = self.temp(Ty::Bool);
        let target = self.raise_target();
        let blk = &mut self.blocks[check.0 as usize];
        blk.0.push(mir::Statement {
            place: Place::local(pending),
            rvalue: Rvalue::ExceptionPending,
            loc,
        });
        blk.1 = Some(Terminator::Branch {
            cond: Operand::Copy(Place::local(pending)),
            then: target,
            else_: next,
        });
    }

    /// Where an exception raised here goes.
    fn raise_target(&mut self) -> BlockId {
        if let Some(h) = self.handlers.last() {
            return *h;
        }
        match self.propagate {
            Some(b) => b,
            None => {
                let b = self.new_block();
                self.propagate = Some(b);
                b
            }
        }
    }

    /// The propagate block: return to the caller with the exception pending, or at the top
    /// level, report it and exit.
    fn propagate_exception(&mut self, ret: &Ty, span: Span) {
        let top = self.hir_fn.is_entry || self.cx.program.static_inits.contains(&self.fn_id);
        if !top {
            let term = match ret {
                Ty::Void | Ty::Never | Ty::Error => Terminator::Return(None),
                t => Terminator::Return(Some(Operand::Const(Const::Undef(t.clone())))),
            };
            self.terminate(term);
            return;
        }
        let Some(err) = self.cx.program.error_class else {
            self.terminate(Terminator::Unreachable);
            return;
        };
        let _ = err;
        let (raw, tag) = self.take_exception(span);
        let (class, msg) = self.exception_text(&raw, &tag, span, true);
        self.terminate(Terminator::Uncaught { class, msg });
    }

    /// Takes the pending exception: the `Error` object or the boxed throwable, and its tag.
    fn take_exception(&mut self, span: Span) -> (Place, Place) {
        let tag = Place::local(self.temp(Ty::Int(IntTy::U32)));
        self.assign(tag.clone(), Rvalue::ExceptionTag, span);
        let err = self.cx.program.error_class.expect("prelude");
        let err_ty = self.cx.program.struct_def(err).self_ty(err);
        let raw = Place::local(self.temp(err_ty.clone()));
        self.assign(raw.clone(), Rvalue::TakeException(err_ty), span);
        (raw, tag)
    }

    fn set_exception(&mut self, v: Operand, tag: Operand, span: Span) {
        let t = self.temp(Ty::Void);
        self.assign(Place::local(t), Rvalue::SetException(v, tag), span);
    }

    fn tag_is(&mut self, tag: &Place, k: u32, span: Span) -> Operand {
        self.rvalue_to_temp(
            Rvalue::Binary(
                mir::BinOp::Eq,
                Operand::Copy(tag.clone()),
                Operand::Const(Const::Int(k as i128, IntTy::U32)),
            ),
            Ty::Bool,
            span,
        )
    }

    /// A taken exception's type name and message.
    /// `frames`: an `Error`'s message followed by its stack's frame lines (an uncaught error's
    /// report, #364), else the message alone (`try!`, a JavaScript export's thrown error).
    fn exception_text(
        &mut self,
        raw: &Place,
        tag: &Place,
        span: Span,
        frames: bool,
    ) -> (Operand, Operand) {
        let p = self.cx.program;
        let err = p.error_class.expect("prelude");
        let name = Place::local(self.temp(Ty::Str));
        let msg = Place::local(self.temp(Ty::Str));
        let done = self.new_block();
        // Lightweight throwables, by tag.
        for (i, t) in p.throwables().into_iter().enumerate() {
            let is = self.tag_is(tag, i as u32 + 1, span);
            let yes = self.new_block();
            let no = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            let boxed = self.temp(Ty::Ref(Box::new(t.clone())));
            self.assign(
                Place::local(boxed),
                Rvalue::Use(Operand::Copy(raw.clone())),
                span,
            );
            let (tname, text) = match &t {
                Ty::Struct(sid, n, _) => {
                    let m = p
                        .struct_def(*sid)
                        .method("message")
                        .expect("checked by conformance");
                    let v = self.call_fn_value(
                        m,
                        vec![Operand::Copy(Place::local(boxed))],
                        Ty::Str,
                        span,
                    );
                    (n.to_string(), v)
                }
                Ty::Enum(_, n, _) => {
                    let spec = pikoc_sema::format::parse("?").expect("valid spec");
                    let v = self.rvalue_to_temp(
                        Rvalue::Format(Operand::Copy(Place::deref(boxed)), spec),
                        Ty::Str,
                        span,
                    );
                    (n.to_string(), v)
                }
                _ => (String::new(), Operand::Const(Const::Str(String::new()))),
            };
            self.assign(
                name.clone(),
                Rvalue::Use(Operand::Const(Const::Str(tname))),
                span,
            );
            self.assign(msg.clone(), Rvalue::Use(text), span);
            self.terminate(Terminator::Goto(done));
            self.switch_to(no);
        }
        // An `Error`: its class (the subclasses of `Error`, deepest first) and `message`.
        let mut classes: Vec<(usize, StructId)> = (0..p.structs.len())
            .map(|i| StructId(i as u32))
            .filter(|s| {
                let d = p.struct_def(*s);
                d.is_class && d.generics.is_empty() && p.is_subclass(*s, err)
            })
            .map(|s| {
                let mut depth = 0;
                let mut c = s;
                while let Some(b) = p.struct_def(c).base {
                    depth += 1;
                    c = b;
                }
                (depth, s)
            })
            .collect();
        classes.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.0.cmp(&b.1.0)));
        // Its message, then where it was made, as Node prints an uncaught error's stack (#364).
        let text = if frames {
            let f = self.cx.core_fn("__uncaughtText");
            self.call_fn_value(f, vec![Operand::Copy(raw.clone())], Ty::Str, span)
        } else {
            Operand::Copy(raw.field(0))
        };
        self.assign(msg.clone(), Rvalue::Use(text), span);
        for (_, s) in classes {
            let is = self.rvalue_to_temp(
                Rvalue::InstanceOf(Operand::Copy(raw.clone()), self.cx.bare_class(s)),
                Ty::Bool,
                span,
            );
            let yes = self.new_block();
            let no = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            let n = p.struct_def(s).name.clone();
            self.assign(
                name.clone(),
                Rvalue::Use(Operand::Const(Const::Str(n.as_str().into()))),
                span,
            );
            self.terminate(Terminator::Goto(done));
            self.switch_to(no);
        }
        self.terminate(Terminator::Unreachable);
        self.switch_to(done);
        (Operand::Copy(name), Operand::Copy(msg))
    }

    /// `break` and `continue` of a loop outside a `finally` that runs for a panic: the panic goes
    /// on instead.
    fn resume_panic(&mut self) -> bool {
        match self.panicking {
            Some(resume) if self.loops.is_empty() => {
                self.diverge(Terminator::Goto(resume));
                true
            }
            _ => false,
        }
    }

    /// Runs the enclosing `finally` blocks (innermost first) whose `try` is inside the
    /// innermost `min_loops` loops… i.e. those entered at a loop depth of at least
    /// `min_loops`, on the way out of them.
    fn run_finallies(&mut self, min_loops: usize) {
        let saved_f = self.finallies.clone();
        let saved_h = self.handlers.clone();
        let saved_g = self.guards.clone();
        let saved_l = self.loops.clone();
        for i in (0..saved_f.len()).rev() {
            let (fin, loops, handlers) = saved_f[i];
            if loops < min_loops {
                break;
            }
            self.finallies.truncate(i);
            self.handlers.truncate(handlers);
            // (A `break` in it leaves the loop around the `try`, not one inside.)
            self.loops.truncate(loops);
            match fin {
                Fin::Finally(fin, outer_guards) => {
                    self.guards.truncate(outer_guards);
                    self.unguard();
                    // SAFETY: the expression is part of the HIR, which outlives this builder.
                    let fin = unsafe { &*fin };
                    self.expr(fin);
                }
                Fin::Arena(a, b, c, span) => self.arena_exit((a, b, c), span),
                Fin::IterReturn(it, m, span) => self.iter_return(it, m, span),
            }
        }
        self.finallies = saved_f;
        self.handlers = saved_h;
        self.guards = saved_g;
        self.loops = saved_l;
    }

    /// `it.return()` on a `for-of`'s iterator that's left early (#424).
    fn iter_return(&mut self, it: Local, m: FnId, span: Span) {
        let it_ty = self.locals[it.0 as usize].ty.clone();
        let opt = it_ty
            .type_args()
            .first()
            .cloned()
            .unwrap_or(Ty::Void)
            .nullable();
        // `return(value = null)`: the value, and the flag saying it was given.
        let args = vec![
            Operand::Copy(Place::local(it)),
            Operand::Const(Const::Null(opt.clone())),
            Operand::Const(Const::Bool(true)),
        ];
        self.call_fn_value(m, args, opt, span);
    }

    /// Ends a generator's step: `null` from now on.
    fn generator_done(&mut self, span: Span) {
        let g = self.generator.as_ref().expect("a generator");
        let state = Place::deref(g.env).field(g.captures);
        self.assign(
            state,
            Rvalue::Use(Operand::Const(Const::Int(-1, IntTy::I64))),
            span,
        );
        let ret = self.cx.sig(self.hir_fn_id()).ret;
        self.terminate(Terminator::Return(Some(Operand::Const(Const::Null(ret)))));
    }

    /// The HIR function being lowered.
    fn hir_fn_id(&self) -> FnId {
        self.fn_id
    }

    /// The frame slots of every local (except the environment) after the state.
    fn frame_locals(&self) -> Vec<(Local, u32)> {
        let g = self.generator.as_ref().expect("a generator");
        let mut out = Vec::new();
        let mut slot = g.captures + 1;
        for (i, l) in self.locals.iter().enumerate() {
            if i as u32 == g.env.0 || !has_value(&l.ty) {
                continue;
            }
            out.push((Local(i as u32), slot));
            slot += 1;
        }
        out
    }

    /// Fills in the dispatch, the saves at each `yield`, and the end of a generator.
    fn finish_generator(&mut self, dispatch: BlockId, start: BlockId, ret: &Ty, span: Span) {
        // Falling off the end finishes it.
        if self.blocks[self.cur.0 as usize].1.is_none() {
            self.generator_done(span);
        }
        let frame = self.frame_locals();
        let (env, captures, yields) = {
            let g = self.generator.as_ref().expect("a generator");
            (g.env, g.captures, g.yields.clone())
        };
        let state_place = Place::deref(env).field(captures);
        // The yields share one save of the frame, and one restore (else the code grows with their
        // number times the variables').
        let leave = self.new_block();
        let out = self.temp(ret.clone());
        for (k, (save, value, _)) in yields.iter().enumerate() {
            self.switch_to(*save);
            self.assign(
                state_place.clone(),
                Rvalue::Use(Operand::Const(Const::Int(k as i128 + 1, IntTy::I64))),
                span,
            );
            let elem = self.locals[value.0 as usize].ty.clone();
            let v = self.convert(Operand::Copy(Place::local(*value)), &elem, ret, span);
            self.assign(Place::local(out), Rvalue::Use(v), span);
            self.terminate(Terminator::Goto(leave));
        }
        self.switch_to(leave);
        for (l, slot) in &frame {
            self.assign(
                Place::deref(env).field(*slot),
                Rvalue::Use(Operand::Copy(Place::local(*l))),
                span,
            );
        }
        self.terminate(Terminator::Return(Some(Operand::Copy(Place::local(out)))));
        // Dispatch: 0 starts, k resumes after yield k (restoring the frame), else done.
        self.switch_to(dispatch);
        let state = self.rvalue_to_temp(
            Rvalue::Use(Operand::Copy(state_place.clone())),
            Ty::Int(IntTy::I64),
            span,
        );
        let targets: Vec<(i128, Option<BlockId>)> = std::iter::once((0, None))
            .chain(
                yields
                    .iter()
                    .enumerate()
                    .map(|(k, (_, _, resume))| (k as i128 + 1, Some(*resume))),
            )
            .collect();
        for (k, resume) in targets {
            let is = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    state.clone(),
                    Operand::Const(Const::Int(k, IntTy::I64)),
                ),
                Ty::Bool,
                span,
            );
            let yes = self.new_block();
            let no = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            match resume {
                None => {
                    self.terminate(Terminator::Goto(start));
                    self.switch_to(no);
                    for (l, slot) in &frame {
                        self.assign(
                            Place::local(*l),
                            Rvalue::Use(Operand::Copy(Place::deref(env).field(*slot))),
                            span,
                        );
                    }
                }
                Some(r) => self.terminate(Terminator::Goto(r)),
            }
            self.switch_to(no);
        }
        self.terminate(Terminator::Return(Some(Operand::Const(Const::Null(
            ret.clone(),
        )))));
        // The environment's full type, for the closure that creates it.
        let mut slots = vec![Ty::Int(IntTy::I64)];
        slots.extend(
            frame
                .iter()
                .map(|(l, _)| self.locals[l.0 as usize].ty.clone()),
        );
        if let Ty::Ref(t) = &self.locals[env.0 as usize].ty
            && let Ty::Tuple(caps) = &**t
        {
            let mut all: Vec<Ty> = caps.to_vec();
            all.extend(slots.iter().cloned());
            self.locals[env.0 as usize].ty = Ty::Ref(Box::new(Ty::Tuple(all)));
        }
        let me = self.cx.cur_mir;
        self.cx.gen_frames.insert(me, slots);
    }

    /// Leaves the innermost panic-guarded region.
    fn unguard(&mut self) {
        let next = self.new_block();
        self.terminate(Terminator::Unguard(next));
        self.switch_to(next);
    }

    /// `try body catch (…) … finally { … }`
    fn try_expr(
        &mut self,
        body: &Expr,
        catches: &[hir::CatchClause],
        finally: Option<&Expr>,
        disposing: bool,
        ty: Ty,
        span: Span,
    ) -> Operand {
        let result = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let outer_handlers = self.handlers.len();
        let dispatch = self.new_block();
        let done = self.new_block();
        if let Some(f) = finally {
            self.finallies.push((
                Fin::Finally(f as *const Expr, self.guards.len()),
                self.loops.len(),
                outer_handlers,
            ));
            // A panic in the body or a catch clause runs `finally` on its way out.
            let body = self.new_block();
            let handler = self.new_block();
            self.terminate(Terminator::Guard { body, handler });
            // Whatever way it leaves by (`return`, `break`, an error), the panic goes on (spec §7.5).
            let resume = self.new_block();
            let saved_h = std::mem::replace(&mut self.handlers, vec![resume]);
            let saved_f = std::mem::take(&mut self.finallies);
            let saved_l = std::mem::take(&mut self.loops);
            let saved_g = std::mem::take(&mut self.guards);
            let saved_r = self.panicking.replace(resume);
            self.switch_to(handler);
            self.expr(f);
            self.terminate(Terminator::Goto(resume));
            self.switch_to(resume);
            self.terminate(Terminator::Resume);
            self.panicking = saved_r;
            self.handlers = saved_h;
            self.finallies = saved_f;
            self.loops = saved_l;
            self.guards = saved_g;
            self.guards.push(handler);
            self.switch_to(body);
        }
        self.handlers.push(dispatch);
        let v = self.expr(body);
        if let Some(r) = &result
            && self.ty(body) != Ty::Never
        {
            self.assign(r.clone(), Rvalue::Use(v), span);
        }
        self.handlers.pop();
        self.terminate(Terminator::Goto(done));
        // An exception in the body: try the catch clauses in order.
        self.switch_to(dispatch);
        let (exc, tag) = self.take_exception(span);
        // Exceptions in the catch clauses (and the rethrow) still run `finally`.
        let fin_exc = finally.map(|_| self.new_block());
        if let Some(b) = fin_exc {
            self.handlers.push(b);
        }
        for c in catches {
            let next = self.new_block();
            self.catch_pattern(&c.pat, &exc, &tag, next);
            let v = self.expr(&c.body);
            if let Some(r) = &result
                && self.ty(&c.body) != Ty::Never
            {
                self.assign(r.clone(), Rvalue::Use(v), c.span);
            }
            self.terminate(Terminator::Goto(done));
            self.switch_to(next);
        }
        // No clause matched: rethrow.
        self.set_exception(Operand::Copy(exc), Operand::Copy(tag), span);
        let target = self.raise_target();
        self.terminate(Terminator::Goto(target));
        if fin_exc.is_some() {
            self.handlers.pop();
            self.finallies.pop();
        }
        if finally.is_some() {
            self.guards.pop();
        }
        self.switch_to(done);
        if let Some(f) = finally {
            self.unguard();
            self.expr(f);
        }
        if let (Some(b), Some(f)) = (fin_exc, finally) {
            let after = self.new_block();
            self.terminate(Terminator::Goto(after));
            self.switch_to(b);
            self.unguard();
            let (held, htag) = self.take_exception(span);
            // `using`: an error from `dispose()` now joins the one on its way out (#381).
            let failed = disposing.then(|| self.new_block());
            if let Some(b) = failed {
                self.handlers.push(b);
            }
            self.expr(f);
            if failed.is_some() {
                self.handlers.pop();
            }
            self.set_exception(
                Operand::Copy(held.clone()),
                Operand::Copy(htag.clone()),
                span,
            );
            let target = self.raise_target();
            self.terminate(Terminator::Goto(target));
            if let Some(b) = failed {
                self.switch_to(b);
                let (d, dtag) = self.take_exception(span);
                // Both `Error`s (tag 0): `new SuppressedError(d, held)`; else `d`, as before.
                let both = {
                    let a = self.tag_is(&dtag, 0, span);
                    let b = self.tag_is(&htag, 0, span);
                    self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::BitAnd, a, b), Ty::Bool, span)
                };
                let (wrap, plain) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: both,
                    then: wrap,
                    else_: plain,
                });
                self.switch_to(wrap);
                let err = self.cx.program.error_class.expect("prelude");
                let err_ty = self.cx.program.struct_def(err).self_ty(err);
                let f = self.cx.core_fn("__suppressed");
                let s = self.call_fn_value(
                    f,
                    vec![Operand::Copy(d.clone()), Operand::Copy(held)],
                    err_ty,
                    span,
                );
                self.set_exception(s, Operand::Copy(dtag.clone()), span);
                let target = self.raise_target();
                self.terminate(Terminator::Goto(target));
                self.switch_to(plain);
                self.set_exception(Operand::Copy(d), Operand::Copy(dtag), span);
                let target = self.raise_target();
                self.terminate(Terminator::Goto(target));
            }
            self.switch_to(after);
        }
        match result {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// Matches a `catch` clause against the taken exception; continues at `fail` otherwise.
    fn catch_pattern(&mut self, pat: &hir::Pattern, exc: &Place, tag: &Place, fail: BlockId) {
        let span = pat.span;
        // `catch (e: E)` with `E = never`: nothing is thrown, it never matches.
        if let hir::PatKind::Type { ty, .. } = &pat.kind
            && matches!(self.mono(ty), Ty::Never)
        {
            self.terminate(Terminator::Goto(fail));
            let dead = self.new_block();
            self.switch_to(dead);
            return;
        }
        // (A type parameter, `catch (e: E)`, is the instance's type: #52.)
        let throwable = match &pat.kind {
            hir::PatKind::Type { ty, bind, fields } => {
                let ty = self.mono(ty);
                self.cx
                    .program
                    .throw_tag(&ty)
                    .map(|k| (k, ty, *bind, fields))
            }
            _ => None,
        };
        if let Some((k, ty, bind, fields)) = throwable {
            let is = self.tag_is(tag, k, span);
            let yes = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is,
                then: yes,
                else_: fail,
            });
            self.switch_to(yes);
            let boxed = self.temp(Ty::Ref(Box::new(ty)));
            self.assign(
                Place::local(boxed),
                Rvalue::Use(Operand::Copy(exc.clone())),
                span,
            );
            let place = Place::deref(boxed);
            if let Some(l) = bind {
                self.bind(l, &place, span);
            }
            // The taken exception isn't needed past here; clear it, so an `await` in the clause
            // (which saves every local into the async frame, where the slot is an `Error`)
            // doesn't save a boxed throwable as one (WasmGC casts it; #52).
            let err = self.cx.program.error_class.expect("prelude");
            let err_ty = self.cx.program.struct_def(err).self_ty(err);
            self.assign(
                exc.clone(),
                Rvalue::Use(Operand::Const(Const::Undef(err_ty))),
                span,
            );
            if let Some(fps) = fields {
                let idx = self.cx.types.pat_fields[&pat.id].clone();
                for (f, i) in fps.iter().zip(idx) {
                    self.match_pattern(&f.pat, &place.field(i), fail);
                }
            }
            return;
        }
        if !matches!(pat.kind, hir::PatKind::Wild) {
            // Everything else looks at an `Error` object.
            let is = self.tag_is(tag, 0, span);
            let yes = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is,
                then: yes,
                else_: fail,
            });
            self.switch_to(yes);
        }
        self.match_pattern(pat, exc, fail);
    }

    /// Ends the current block and continues in a fresh, unreachable one.
    fn diverge(&mut self, term: Terminator) {
        self.terminate(term);
        let dead = self.new_block();
        self.switch_to(dead);
    }

    fn place(&self, v: Var) -> Place {
        match v {
            Var::Local(l)
                if self.hir_fn.this.is_some_and(|(this, sid)| {
                    let d = self.cx.program.struct_def(sid);
                    this == l && !d.is_class && !d.is_interface
                }) =>
            {
                Place::deref(Local(l.0))
            }
            Var::Local(l) if self.hir_fn.local(l).boxed => Place::deref(Local(l.0)),
            Var::Local(l) => Place::local(Local(l.0)),
            Var::Global(g) => Place::global(g),
        }
    }

    /// `v`'s place, for code that reads or writes it. A top-level binding that a function can
    /// reach before the binding's declaration has run (`f(); let x = 0; function f() { x }`) is
    /// checked first: using it then panics, as JavaScript throws a `ReferenceError`.
    fn var_place(&mut self, v: Var, span: Span) -> Place {
        if let Var::Global(g) = v
            && !self.hir_fn.is_entry
            && self.cx.early_globals.contains(&g)
        {
            let flag = self.cx.inited_flag(g);
            let ok = Operand::Copy(Place::global(flag));
            let name = self.cx.program.global(g).name.clone();
            let msg = if self.cx.late_globals.contains(&g) {
                format!("`{name}` used before it was assigned")
            } else {
                format!("`{name}` used before its declaration ran")
            };
            self.panic_unless(ok, &msg, span);
        }
        self.place(v)
    }

    fn var_ty(&self, v: Var) -> Ty {
        match v {
            Var::Local(l) => self.cx.local_ty(self.fn_id, l),
            Var::Global(g) => self.cx.types.globals[g.0 as usize].clone(),
        }
    }

    /// The type of an expression's value (after coercion).
    fn ty_of(&self, e: &Expr) -> Ty {
        self.cx.final_ty(e.id)
    }

    fn place_ty(&self, p: &Place) -> Ty {
        let mut t = match p.base {
            mir::Base::Local(l) => self.locals[l.0 as usize].ty.clone(),
            mir::Base::Global(g) => self.cx.global_ty(g),
            mir::Base::Deref(l) => match &self.locals[l.0 as usize].ty {
                Ty::Ref(inner) => (**inner).clone(),
                other => unreachable!("deref of {other}"),
            },
        };
        for pr in &p.proj {
            t = mir::project(&t, pr, |f| match f {
                mir::FieldRef::Struct(sid, i) => {
                    self.cx.program.struct_def(sid).fields[i].ty.clone()
                }
                mir::FieldRef::Variant(eid, v, i) => {
                    self.cx.program.enum_def(eid).variants[v as usize].fields[i]
                        .ty
                        .clone()
                }
            });
        }
        t
    }

    /// A place holding the value of `e`: variables, field paths and elements directly,
    /// anything else in a temporary. Bounds checks run before it returns.
    fn place_of(&mut self, e: &Expr) -> Place {
        let mut checks = Vec::new();
        let p = self.place_deferred(e, &mut checks);
        self.emit_checks(&checks);
        p
    }

    /// Like [`Self::place_of`], but leaves the bounds checks in `checks` (an assignment checks
    /// after evaluating its value, which might change the array).
    fn place_deferred(&mut self, e: &Expr, checks: &mut Vec<Check>) -> Place {
        let p = self.place_deferred_now(e, checks);
        // The object of `x.f = { x = y; 1 }`: the `x` before (a struct is a place to write to).
        if self.read_early.contains(&e.id) && self.ty(e).is_ref() {
            let v = self.rvalue_to_temp(Rvalue::Use(Operand::Copy(p)), self.ty(e), e.span);
            let Operand::Copy(p) = v else {
                unreachable!("rvalue_to_temp gives a place")
            };
            return p;
        }
        p
    }

    fn place_deferred_now(&mut self, e: &Expr, checks: &mut Vec<Check>) -> Place {
        if let Some(cell_ty) = self.cx.cell_read(e.id) {
            // A reactive binding's value (spec §16.2), not the cell.
            let cell = self.place_deferred_raw(e, checks);
            let v = self.cell_get(Operand::Copy(cell), &cell_ty, e.span);
            let p = Place::local(self.temp(self.ty(e)));
            self.assign(p.clone(), Rvalue::Use(v), e.span);
            return p;
        }
        self.place_deferred_raw(e, checks)
    }

    /// The place of `e` itself (a reactive binding's cell).
    fn place_deferred_raw(&mut self, e: &Expr, checks: &mut Vec<Check>) -> Place {
        match &e.kind {
            ExprKind::Var(v) if self.cx.types.narrowed.contains(&e.id) => {
                let t = self.ty(e);
                self.narrowed_place(*v, &t, e.span)
            }
            ExprKind::Var(v) => self.var_place(*v, e.span),
            ExprKind::Member { object, .. }
                if matches!(self.ty_of(object), Ty::Struct(..) | Ty::Class(..))
                    && self.cx.types.fields.contains_key(&e.id) =>
            {
                let i = self.cx.types.fields[&e.id];
                self.place_deferred(object, checks).field(i)
            }
            ExprKind::Member { object, .. } if self.cx.types.variant_fields.contains_key(&e.id) => {
                let (v, i) = self.cx.types.variant_fields[&e.id];
                self.place_deferred(object, checks).variant_field(v, i)
            }
            ExprKind::Member { object, name, .. } if matches!(self.ty_of(object), Ty::Range(_)) => {
                let i = if name == "start" { 0 } else { 1 };
                self.place_deferred(object, checks).field(i)
            }
            ExprKind::Index { object, index, .. } if self.ty_of(object) != Ty::Str => {
                self.index_place(object, index, checks)
            }
            // `np!.x = v` writes into the nullable's own value, not into a copy of it (#423).
            ExprKind::NonNull(inner) if matches!(self.ty_of(inner), Ty::Nullable(_)) => {
                let p = self.place_deferred(inner, checks);
                let is_null =
                    self.rvalue_to_temp(Rvalue::IsNull(Operand::Copy(p.clone())), Ty::Bool, e.span);
                let ok =
                    self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, is_null), Ty::Bool, e.span);
                self.panic_unless(ok, panics::NULL_UNWRAP, e.span);
                p.payload()
            }
            _ => match self.expr(e) {
                Operand::Copy(p) => p,
                c @ Operand::Const(_) => {
                    let ty = self.ty_of(e);
                    let t = self.temp(ty);
                    self.assign(Place::local(t), Rvalue::Use(c), e.span);
                    Place::local(t)
                }
            },
        }
    }

    /// `object[index]` for tuples (a constant index), fixed and growable arrays.
    fn index_place(&mut self, object: &Expr, index: &Expr, checks: &mut Vec<Check>) -> Place {
        let base = self.place_deferred(object, checks);
        if let Ty::Tuple(_) = self.ty_of(object) {
            let ExprKind::Int(i, _) = index.kind else {
                unreachable!("type-checked tuple index")
            };
            return base.field(i as u32);
        }
        let v = self.expr(index);
        let idx = self.temp(Ty::INT);
        self.assign(Place::local(idx), Rvalue::Use(v), index.span);
        checks.push(Check {
            idx,
            base: base.clone(),
            span: object.span.to(index.span),
        });
        base.index(idx)
    }

    /// Panics with "index out of bounds" unless each index is below its array's length.
    fn emit_checks(&mut self, checks: &[Check]) {
        for c in checks {
            let len = match self.place_ty(&c.base) {
                Ty::Fixed(_, n) => Operand::Const(Const::Int(n as i128, IntTy::I64)),
                _ => self.rvalue_to_temp(
                    Rvalue::ArrayLen(Operand::Copy(c.base.clone())),
                    Ty::INT,
                    c.span,
                ),
            };
            let ok = self.rvalue_to_temp(
                Rvalue::InBounds(Operand::Copy(Place::local(c.idx)), len),
                Ty::Bool,
                c.span,
            );
            self.panic_unless(ok, panics::INDEX, c.span);
        }
    }

    /// Continues if `ok` is true; panics with `msg` otherwise.
    fn panic_unless(&mut self, ok: Operand, msg: &str, span: Span) {
        let pass = self.new_block();
        let fail = self.new_block();
        self.terminate(Terminator::Branch {
            cond: ok,
            then: pass,
            else_: fail,
        });
        self.switch_to(fail);
        let loc = self.loc(span);
        self.terminate(Terminator::Panic {
            msg: Operand::Const(Const::Str(msg.into())),
            loc,
        });
        self.switch_to(pass);
    }

    /// Reads a place; through an array element, into a temporary (later code might shrink or
    /// grow the array).
    fn read_place(&mut self, p: Place, span: Span) -> Operand {
        if p.has_index() {
            let ty = self.place_ty(&p);
            if !has_value(&ty) {
                return Operand::Const(Const::Void);
            }
            return self.rvalue_to_temp(Rvalue::Use(Operand::Copy(p)), ty, span);
        }
        Operand::Copy(p)
    }

    fn target_place(&mut self, t: &hir::Target, checks: &mut Vec<Check>, span: Span) -> Place {
        match t {
            hir::Target::Var(v) => self.var_place(*v, span),
            hir::Target::Field { id, object, .. } => {
                let i = self.cx.types.fields[id];
                self.place_deferred(object, checks).field(i)
            }
            hir::Target::Index { object, index, .. } => self.index_place(object, index, checks),
        }
    }

    /// `a.wrappingAdd(b)`, `a.saturatingAdd(b)`, `a.checkedAdd(b)` and the same for `Sub`/`Mul`
    /// (spec §2.2, #60), over `Wrapping` and `Overflows`.
    fn int_arith(&mut self, object: &Expr, name: &str, arg: &Expr, ty: Ty, span: Span) -> Operand {
        let op = if name.ends_with("Add") {
            mir::BinOp::Add
        } else if name.ends_with("Sub") {
            mir::BinOp::Sub
        } else {
            mir::BinOp::Mul
        };
        let Ty::Int(it) = self.ty_of(object).erase() else {
            unreachable!("integer arithmetic on an integer")
        };
        let t = Ty::Int(it);
        let a = self.expr(object);
        let a = self.rvalue_to_temp(Rvalue::Use(a), t.clone(), span);
        let b = self.expr(arg);
        let b = self.rvalue_to_temp(Rvalue::Use(b), t.clone(), span);
        let wrapped = || Rvalue::Wrapping(op, a.clone(), b.clone());
        if name.starts_with("wrapping") {
            return self.rvalue_to_temp(wrapped(), t, span);
        }
        let over = self.rvalue_to_temp(Rvalue::Overflows(op, a.clone(), b.clone()), Ty::Bool, span);
        let out = Place::local(self.temp(ty.clone()));
        let (yes, no, done) = (self.new_block(), self.new_block(), self.new_block());
        self.terminate(Terminator::Branch {
            cond: over,
            then: yes,
            else_: no,
        });
        self.switch_to(no);
        if name.starts_with("checked") {
            let w = self.rvalue_to_temp(wrapped(), t.clone(), span);
            self.assign(out.clone(), Rvalue::WrapSome(w, ty.clone()), span);
        } else {
            self.assign(out.clone(), wrapped(), span);
        }
        self.terminate(Terminator::Goto(done));
        self.switch_to(yes);
        let int = |v: i128| Operand::Const(Const::Int(v, it));
        if name.starts_with("checked") {
            self.assign(
                out.clone(),
                Rvalue::Use(Operand::Const(Const::Null(ty))),
                span,
            );
        } else if !it.signed() {
            // Unsigned: only past the top, or below 0 for `Sub`.
            let v = if op == mir::BinOp::Sub { 0 } else { it.max() };
            self.assign(out.clone(), Rvalue::Use(int(v)), span);
        } else {
            // Signed: the end the true result lies past. `Add`: `b`'s sign; `Sub`: the opposite
            // of `b`'s; `Mul`: whether the signs differ.
            let up = match op {
                mir::BinOp::Add => self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Gt, b.clone(), int(0)),
                    Ty::Bool,
                    span,
                ),
                mir::BinOp::Sub => self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Lt, b.clone(), int(0)),
                    Ty::Bool,
                    span,
                ),
                _ => {
                    let an = self.rvalue_to_temp(
                        Rvalue::Binary(mir::BinOp::Lt, a.clone(), int(0)),
                        Ty::Bool,
                        span,
                    );
                    let bn = self.rvalue_to_temp(
                        Rvalue::Binary(mir::BinOp::Lt, b.clone(), int(0)),
                        Ty::Bool,
                        span,
                    );
                    self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, an, bn), Ty::Bool, span)
                }
            };
            let (hi, lo) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: up,
                then: hi,
                else_: lo,
            });
            self.switch_to(hi);
            self.assign(out.clone(), Rvalue::Use(int(it.max())), span);
            self.terminate(Terminator::Goto(done));
            self.switch_to(lo);
            self.assign(out.clone(), Rvalue::Use(int(it.min())), span);
        }
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        Operand::Copy(out)
    }

    fn rvalue_to_temp(&mut self, rv: Rvalue, ty: Ty, span: Span) -> Operand {
        let t = self.temp(ty);
        self.assign(Place::local(t), rv, span);
        Operand::Copy(Place::local(t))
    }

    // ------------------------------------------------------------ blocks

    fn block(&mut self, b: &hir::Block) -> Operand {
        let top = self.hir_fn.is_entry && std::ptr::eq(b, &self.hir_fn.body);
        if top {
            // Not yet declared (also keeps the flags from being folded to constants).
            let mut early: Vec<hir::GlobalId> = self.cx.early_globals.iter().copied().collect();
            early.sort_by_key(|g| g.0);
            for g in early {
                let flag = self.cx.inited_flag(g);
                let f = Rvalue::Use(Operand::Const(Const::Bool(false)));
                self.assign(Place::global(flag), f, self.hir_fn.name_span);
            }
        }
        for s in &b.stmts {
            if top && self.skipped(s) {
                continue;
            }
            match s {
                Stmt::Let {
                    var: Var::Local(l),
                    init,
                    span,
                } if self.hir_fn.local(*l).boxed => {
                    // A captured `let`: a new cell for this binding.
                    let t = self.var_ty(Var::Local(*l));
                    let v = match init {
                        Some(init) => self.expr(init),
                        None if matches!(t, Ty::Nullable(_)) => {
                            self.convert(Operand::Const(Const::Void), &Ty::Null, &t, *span)
                        }
                        None => Operand::Const(Const::Void),
                    };
                    self.assign(Place::local(Local(l.0)), Rvalue::BoxNew(t, v), *span);
                }
                Stmt::Let { var, init, span } => {
                    if let Some(init) = init {
                        let v = self.expr(init);
                        if has_value(&self.var_ty(*var)) {
                            let p = self.place(*var);
                            self.assign(p, Rvalue::Use(v), *span);
                        }
                    } else if let t @ Ty::Nullable(_) = self.var_ty(*var) {
                        // (Only a nullable one can be read before it's assigned.)
                        let null = Operand::Const(Const::Void);
                        let v = self.convert(null, &Ty::Null, &t, *span);
                        let p = self.place(*var);
                        self.assign(p, Rvalue::Use(v), *span);
                    }
                    if let Var::Global(g) = var
                        && self.cx.early_globals.contains(g)
                        && !self.cx.late_globals.contains(g)
                    {
                        let flag = self.cx.inited_flag(*g);
                        let t = Rvalue::Use(Operand::Const(Const::Bool(true)));
                        self.assign(Place::global(flag), t, *span);
                    }
                }
                Stmt::Expr(e) => {
                    self.expr(e);
                }
            }
        }
        match &b.tail {
            Some(t) if top && self.cx.skip_files.contains(&t.span.file) => {
                Operand::Const(Const::Void)
            }
            Some(t) => self.expr(t),
            None => Operand::Const(Const::Void),
        }
    }

    // ------------------------------------------------------------ expressions

    /// Lowers `e` and applies its recorded coercion.
    fn expr(&mut self, e: &Expr) -> Operand {
        let v = self.converted(e);
        if let Operand::Copy(_) = v
            && self.read_early.contains(&e.id)
        {
            let t = self.ty_of(e);
            if has_value(&t) {
                return self.rvalue_to_temp(Rvalue::Use(v), t, e.span);
            }
        }
        v
    }

    fn order(&self) -> crate::order::Order<'_> {
        crate::order::Order {
            program: self.cx.program,
            types: self.cx.types,
            f: self.hir_fn,
        }
    }

    fn converted(&mut self, e: &Expr) -> Operand {
        let early = self.order().read_early(e);
        self.read_early.extend(early);
        let mut v = self.expr_inner(e);
        if let Some(cell) = self.cx.cell_read(e.id) {
            v = self.cell_get(v, &cell, e.span);
            let t = self.reactive_arg(&cell).expect("a cell");
            if self.deep_object(&t) {
                let p = Place::local(self.temp(t.clone()));
                self.assign(p.clone(), Rvalue::Use(v), e.span);
                v = Operand::Copy(p);
                self.object_hook("__trackObject", v.clone(), &t, e.span);
            }
        }
        match self.cx.coercion(e.id) {
            Some(to) => {
                let from = self.ty(e);
                self.convert(v, &from, &to, e.span)
            }
            None => v,
        }
    }

    /// `v` (a `from`) as an `unknown` (#53): `null` without a payload, a class object as
    /// itself, anything else in a box, each with its type's tag.
    fn box_unknown(&mut self, v: Operand, from: &Ty, span: Span) -> Operand {
        match from.erase() {
            Ty::Unknown => v,
            Ty::Null => self.rvalue_to_temp(
                Rvalue::ToUnknown(Operand::Const(Const::Void), 0),
                Ty::Unknown,
                span,
            ),
            Ty::Nullable(inner) => {
                let res = Place::local(self.temp(Ty::Unknown));
                let is_null = self.rvalue_to_temp(Rvalue::IsNull(v.clone()), Ty::Bool, span);
                let (null_bb, some_bb, join) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: null_bb,
                    else_: some_bb,
                });
                self.switch_to(null_bb);
                self.assign(
                    res.clone(),
                    Rvalue::ToUnknown(Operand::Const(Const::Void), 0),
                    span,
                );
                self.terminate(Terminator::Goto(join));
                self.switch_to(some_bb);
                let x = self.rvalue_to_temp(Rvalue::Unwrap(v), (*inner).clone(), span);
                let u = self.box_unknown(x, &inner, span);
                self.assign(res.clone(), Rvalue::Use(u), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                Operand::Copy(res)
            }
            // (What it is, not that it was seen through the interface: decision 415.)
            Ty::Iface(..) => self.rvalue_to_temp(Rvalue::IfaceToUnknown(v), Ty::Unknown, span),
            t @ Ty::Class(..) => {
                let tag = self.cx.unknown_tag(&t);
                self.rvalue_to_temp(Rvalue::ToUnknown(v, tag), Ty::Unknown, span)
            }
            t => {
                let tag = self.cx.unknown_tag(&t);
                let boxed = if has_value(&t) {
                    self.rvalue_to_temp(Rvalue::BoxNew(t.clone(), v), Ty::Ref(Box::new(t)), span)
                } else {
                    Operand::Const(Const::Void)
                };
                self.rvalue_to_temp(Rvalue::ToUnknown(boxed, tag), Ty::Unknown, span)
            }
        }
    }

    /// What the `unknown` value `u` holds as class or interface type `t`, or null (#53).
    fn unknown_test(&mut self, u: Operand, t: &Ty, span: Span) -> Operand {
        let f = self.cx.synth(Synth::UnknownTest(t.erase()));
        let r = Place::local(self.temp(t.erase().nullable()));
        self.call_into(f, vec![u], r.clone(), span);
        Operand::Copy(r)
    }

    /// The body of `Synth::UnknownTest(t)`: the tags that can hold a `t`, each with how to get
    /// it (#53). A class: an object of it or a subclass (`InstanceOf`; a generic one's
    /// instances by their tags). An interface: a value of it, or of a class or struct
    /// implementing it (as the interface).
    fn unknown_test_body(&mut self, u: Local, t: &Ty, span: Span) -> Operand {
        let p = self.cx.program;
        let res = Place::local(self.temp(t.clone().nullable()));
        self.assign(
            res.clone(),
            Rvalue::Use(Operand::Const(Const::Null(t.clone().nullable()))),
            span,
        );
        let done = self.new_block();
        let uo = || Operand::Copy(Place::local(u));
        let tag = self.rvalue_to_temp(Rvalue::UnknownTag(uo()), Ty::Int(IntTy::U32), span);
        // (Each candidate: the tag it has, the class to check with `InstanceOf` for tag 1, and
        // the type the payload is.)
        let mut cands: Vec<(u32, Option<Ty>, Ty)> = Vec::new();
        let depth = |mut c: StructId| {
            let mut d = 0;
            while let Some(b) = p.struct_def(c).base {
                d += 1;
                c = b;
            }
            d
        };
        let (want_sid, want_args, iface) = match t {
            Ty::Class(s, _, a) => (*s, a.to_vec(), false),
            Ty::Iface(s, _, a) => (*s, a.to_vec(), true),
            _ => unreachable!("unknown test for {t}"),
        };
        // Whether class or struct `s` (as `args`) is a `t`: a subclass, or an implementer.
        let fits = |s: StructId, args: &[Ty]| -> bool {
            let owner = Ty::type_owner(s);
            let seen = if iface {
                p.implements(s, want_sid)
                    .then(|| p.iface_args(s, want_sid))
                    .flatten()
            } else {
                p.base_args_of(s, want_sid)
            };
            seen.is_some_and(|a| {
                a.iter().map(|x| x.subst(owner, args)).collect::<Vec<_>>() == want_args
            })
        };
        // Non-generic classes (tag 1), deepest first so a subclass's own table is used.
        let mut classes: Vec<StructId> = (0..p.structs.len())
            .map(|i| StructId(i as u32))
            .filter(|s| {
                let d = p.struct_def(*s);
                d.is_class && !d.is_interface && d.generics.is_empty() && fits(*s, &[])
            })
            .collect();
        classes.sort_by_key(|s| std::cmp::Reverse(depth(*s)));
        if !iface && p.struct_def(want_sid).generics.is_empty() {
            // (A non-generic class: one check covers its subclasses.)
            classes = vec![want_sid];
        }
        for c in classes {
            let ct = p.struct_ty(c);
            cands.push((1, Some(ct.clone()), ct));
        }
        // The types with tags of their own: generic class instances, structs.
        for x in self.cx.unknown_tags.clone() {
            match &x {
                Ty::Class(s, _, a) | Ty::Struct(s, _, a)
                    if (!a.is_empty() || matches!(x, Ty::Struct(..))) && fits(*s, a) =>
                {
                    let k = self.cx.unknown_tag(&x);
                    cands.push((k, None, x.clone()));
                }
                // An enum implementing the interface.
                Ty::Enum(eid, _, a)
                    if iface
                        && p.enum_iface_args(*eid, want_sid).is_some_and(|ia| {
                            let owner = Ty::enum_owner(*eid);
                            ia.iter().map(|x| x.subst(owner, a)).collect::<Vec<_>>() == want_args
                        }) =>
                {
                    let k = self.cx.unknown_tag(&x);
                    cands.push((k, None, x.clone()));
                }
                _ => {}
            }
        }
        for (k, class, held) in cands {
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    tag.clone(),
                    Operand::Const(Const::Int(k as i128, IntTy::U32)),
                ),
                Ty::Bool,
                span,
            );
            let (yes, no) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: eq,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            let value = self.unknown_value(uo(), &held, span);
            if let Some(c) = class {
                let is = self.rvalue_to_temp(
                    Rvalue::InstanceOf(Operand::Copy(value.clone()), c),
                    Ty::Bool,
                    span,
                );
                let hit = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: is,
                    then: hit,
                    else_: no,
                });
                self.switch_to(hit);
            }
            let v = self.convert(Operand::Copy(value), &held, t, span);
            self.assign(res.clone(), Rvalue::WrapSome(v, t.clone().nullable()), span);
            self.terminate(Terminator::Goto(done));
            self.switch_to(no);
        }
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        Operand::Copy(res)
    }

    /// The body of `Synth::UnknownName`: the name of the type of what `u` holds, by its tag
    /// (#367). Tag 0 is null; tag 1 an object of a non-generic class (the deepest class it is
    /// an instance of); the others name their type.
    fn unknown_name_body(&mut self, u: Local, span: Span) -> Operand {
        let p = self.cx.program;
        let res = Place::local(self.temp(Ty::Str));
        let done = self.new_block();
        let uo = || Operand::Copy(Place::local(u));
        let tag = self.rvalue_to_temp(Rvalue::UnknownTag(uo()), Ty::Int(IntTy::U32), span);
        let set = |b: &mut Self, s: String| {
            b.assign(
                res.clone(),
                Rvalue::Use(Operand::Const(Const::Str(s))),
                span,
            );
            b.terminate(Terminator::Goto(done));
        };
        let depth = |mut c: StructId| {
            let mut d = 0;
            while let Some(b) = p.struct_def(c).base {
                d += 1;
                c = b;
            }
            d
        };
        let mut classes: Vec<StructId> = (0..p.structs.len())
            .map(|i| StructId(i as u32))
            .filter(|s| {
                let d = p.struct_def(*s);
                d.is_class && !d.is_interface && d.generics.is_empty()
            })
            .collect();
        classes.sort_by_key(|s| std::cmp::Reverse(depth(*s)));
        let mut cands: Vec<(u32, Ty)> = vec![(0, Ty::Null)];
        cands.extend(classes.into_iter().map(|c| (1, p.struct_ty(c))));
        for x in self.cx.unknown_tags.clone() {
            let k = self.cx.unknown_tag(&x);
            cands.push((k, x));
        }
        for (k, held) in cands {
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    tag.clone(),
                    Operand::Const(Const::Int(k as i128, IntTy::U32)),
                ),
                Ty::Bool,
                span,
            );
            let (yes, no) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: eq,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            if k == 1 {
                let value = self.unknown_value(uo(), &held, span);
                let is = self.rvalue_to_temp(
                    Rvalue::InstanceOf(Operand::Copy(value), held.clone()),
                    Ty::Bool,
                    span,
                );
                let hit = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: is,
                    then: hit,
                    else_: no,
                });
                self.switch_to(hit);
            }
            set(self, held.erase().to_string());
            self.switch_to(no);
        }
        set(self, "unknown".to_string());
        self.switch_to(done);
        Operand::Copy(res)
    }

    /// Whether the `unknown` value `u` holds a `t`, and where the value then is (#53; a class
    /// or interface through `Synth::UnknownTest`, the rest by tag).
    fn unknown_narrow(&mut self, u: Operand, t: &Ty, span: Span) -> (Operand, Place) {
        if matches!(t.erase(), Ty::Class(..) | Ty::Iface(..)) {
            let r = self.unknown_test(u, t, span);
            let null = self.rvalue_to_temp(Rvalue::IsNull(r.clone()), Ty::Bool, span);
            let ok = self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, null), Ty::Bool, span);
            let v = Place::local(self.temp(t.clone()));
            // (Read only where `ok`: unwrapping null is never done.)
            let (yes, done) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: ok.clone(),
                then: yes,
                else_: done,
            });
            self.switch_to(yes);
            self.assign(v.clone(), Rvalue::Unwrap(r), span);
            self.terminate(Terminator::Goto(done));
            self.switch_to(done);
            return (ok, v);
        }
        let ok = self.unknown_is(u.clone(), t, span);
        if *t == Ty::Null {
            return (ok, Place::local(self.temp(Ty::Unknown)));
        }
        // (Read only where `ok`: the payload is another type's otherwise.)
        let v = Place::local(self.temp(t.clone()));
        // (For a literal type, or an array of one, the tag is its base type's: the value is
        // looked at too.)
        let all = lits_in(t).then(|| Place::local(self.temp(Ty::Bool)));
        if let Some(all) = &all {
            self.assign(all.clone(), Rvalue::Use(ok.clone()), span);
        }
        let (yes, done) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Branch {
            cond: ok.clone(),
            then: yes,
            else_: done,
        });
        self.switch_to(yes);
        let inner = self.unknown_value(u, t, span);
        self.assign(v.clone(), Rvalue::Use(Operand::Copy(inner)), span);
        if let Some(all) = &all {
            let is = self.lits_ok(Operand::Copy(v.clone()), t, span);
            self.assign(all.clone(), Rvalue::Use(is), span);
        }
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        (all.map_or(ok, Operand::Copy), v)
    }

    /// Whether `v` is one of a literal type's values.
    fn is_one_of(&mut self, v: &Operand, base: &Ty, vals: &[LitVal], span: Span) -> Operand {
        let mut any = Operand::Const(Const::Bool(false));
        for l in vals {
            let c = match l {
                LitVal::Int(n) => int_const(*n, &base.erase()),
                LitVal::Bool(b) => Operand::Const(Const::Bool(*b)),
                LitVal::Str(s) => Operand::Const(Const::Str(s.to_string())),
            };
            let eq = Rvalue::Binary(mir::BinOp::Eq, v.clone(), c);
            let eq = self.rvalue_to_temp(eq, Ty::Bool, span);
            any = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::BitOr, any, eq), Ty::Bool, span);
        }
        any
    }

    /// Whether the literal types in `t` (itself, or in arrays, tuples and nullables) have only
    /// their values in `v`, which holds a `t` otherwise.
    fn lits_ok(&mut self, v: Operand, t: &Ty, span: Span) -> Operand {
        if !lits_in(t) {
            return Operand::Const(Const::Bool(true));
        }
        let int = |n: i128| Operand::Const(Const::Int(n, IntTy::I64));
        match t {
            Ty::Lits(base, vals) => self.is_one_of(&v, base, vals, span),
            Ty::Nullable(inner) => {
                let ok = Place::local(self.temp(Ty::Bool));
                let null = self.rvalue_to_temp(Rvalue::IsNull(v.clone()), Ty::Bool, span);
                self.assign(ok.clone(), Rvalue::Use(null.clone()), span);
                let (some, done) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: null,
                    then: done,
                    else_: some,
                });
                self.switch_to(some);
                let x = self.rvalue_to_temp(Rvalue::Unwrap(v), (**inner).clone(), span);
                let one = self.lits_ok(x, inner, span);
                self.assign(ok.clone(), Rvalue::Use(one), span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(ok)
            }
            Ty::Tuple(ts) => {
                let all = self.temp(t.clone());
                self.assign(Place::local(all), Rvalue::Use(v), span);
                let mut ok = Operand::Const(Const::Bool(true));
                for (i, t) in ts.iter().enumerate().filter(|(_, t)| lits_in(t)) {
                    let x = Operand::Copy(Place::local(all).field(i as u32));
                    let one = self.lits_ok(x, t, span);
                    let both = Rvalue::Binary(mir::BinOp::BitAnd, ok, one);
                    ok = self.rvalue_to_temp(both, Ty::Bool, span);
                }
                ok
            }
            // Element by element, up to the first that isn't one of them.
            Ty::Array(elem) | Ty::Fixed(elem, _) => {
                let xs = self.temp(t.clone());
                self.assign(Place::local(xs), Rvalue::Use(v), span);
                let n = match t {
                    Ty::Fixed(_, n) => int(*n as i128),
                    _ => {
                        let len = Rvalue::ArrayLen(Operand::Copy(Place::local(xs)));
                        self.rvalue_to_temp(len, Ty::INT, span)
                    }
                };
                let i = self.temp(Ty::INT);
                self.assign(Place::local(i), Rvalue::Use(int(0)), span);
                let ok = Place::local(self.temp(Ty::Bool));
                let yes = Rvalue::Use(Operand::Const(Const::Bool(true)));
                self.assign(ok.clone(), yes, span);
                let (head, body, next) = (self.new_block(), self.new_block(), self.new_block());
                let done = self.new_block();
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let at = || Operand::Copy(Place::local(i));
                let more = Rvalue::Binary(mir::BinOp::Lt, at(), n);
                let more = self.rvalue_to_temp(more, Ty::Bool, span);
                self.terminate(Terminator::Branch {
                    cond: more,
                    then: body,
                    else_: done,
                });
                self.switch_to(body);
                let x = Rvalue::Use(Operand::Copy(Place::local(xs).index(i)));
                let x = self.rvalue_to_temp(x, (**elem).clone(), span);
                let one = self.lits_ok(x, elem, span);
                self.assign(ok.clone(), Rvalue::Use(one), span);
                self.terminate(Terminator::Branch {
                    cond: Operand::Copy(ok.clone()),
                    then: next,
                    else_: done,
                });
                self.switch_to(next);
                let step = Rvalue::Binary(mir::BinOp::Add, at(), int(1));
                self.assign(Place::local(i), step, span);
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                Operand::Copy(ok)
            }
            _ => Operand::Const(Const::Bool(true)),
        }
    }

    /// `v as to` where `to` has a literal type in it: a panic unless it holds only its values.
    fn check_literal(&mut self, v: Operand, from: &Ty, to: &Ty, span: Span) -> Operand {
        if !lits_in(to) || from.widens_to(to) {
            return v;
        }
        let v = self.rvalue_to_temp(Rvalue::Use(v), to.clone(), span);
        let ok = self.lits_ok(v.clone(), to, span);
        let (done, bad) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Branch {
            cond: ok,
            then: done,
            else_: bad,
        });
        self.switch_to(bad);
        self.panic_with(format!("the value isn't a `{to}`"), span);
        self.terminate(Terminator::Unreachable);
        self.switch_to(done);
        v
    }

    /// Whether the `unknown` value `u` holds a `t` by its tag (#53; not a class or interface:
    /// `unknown_narrow`).
    fn unknown_is(&mut self, u: Operand, t: &Ty, span: Span) -> Operand {
        if *t == Ty::Unknown {
            return Operand::Const(Const::Bool(true));
        }
        let want = self.cx.unknown_tag(t);
        let tag = self.rvalue_to_temp(Rvalue::UnknownTag(u.clone()), Ty::Int(IntTy::U32), span);
        self.rvalue_to_temp(
            Rvalue::Binary(
                mir::BinOp::Eq,
                tag,
                Operand::Const(Const::Int(want as i128, IntTy::U32)),
            ),
            Ty::Bool,
            span,
        )
    }

    /// The value an `unknown` holding a `t` holds, as a place (#53; after `unknown_is`).
    fn unknown_value(&mut self, u: Operand, t: &Ty, span: Span) -> Place {
        if *t == Ty::Unknown {
            let p = Place::local(self.temp(Ty::Unknown));
            self.assign(p.clone(), Rvalue::Use(u), span);
            return p;
        }
        if let Ty::Class(..) = t.erase() {
            let p = Place::local(self.temp(t.clone()));
            self.assign(p.clone(), Rvalue::FromUnknown(u, t.erase()), span);
            return p;
        }
        if !has_value(t) {
            let p = Place::local(self.temp(t.clone()));
            self.assign(p.clone(), Rvalue::Use(Operand::Const(Const::Void)), span);
            return p;
        }
        let r = self.temp(Ty::Ref(Box::new(t.erase())));
        self.assign(
            Place::local(r),
            Rvalue::FromUnknown(u, Ty::Ref(Box::new(t.erase()))),
            span,
        );
        Place::deref(r)
    }

    fn convert(&mut self, v: Operand, from: &Ty, to: &Ty, span: Span) -> Operand {
        if from == to || *from == Ty::Never {
            return v;
        }
        // A reactive cell read as its value (spec §16.2): `__get()`, then the value's own
        // conversion.
        if let Some(inner) = self.reactive_arg(from)
            && self.reactive_arg(to).is_none()
        {
            let v = self.cell_get(v, from, span);
            return self.convert(v, &inner, to, span);
        }
        if *to == Ty::Unknown {
            return self.box_unknown(v, from, span);
        }
        if *from == Ty::Null {
            return Operand::Const(Const::Null(to.clone()));
        }
        // Upcasts between object references (and their nullable forms) keep the pointer, and
        // so do interface upcasts (the parent's methods are a prefix of the child's).
        let class_ref = |t: &Ty| match t {
            Ty::Class(..) => true,
            Ty::Nullable(i) => matches!(**i, Ty::Class(..)),
            _ => false,
        };
        if class_ref(from) && class_ref(to) {
            return v;
        }
        // A function taking fewer parameters than expected (#361): an adapter that ignores the
        // rest. (Its result: the same reference when it's an upcast.)
        if let (Ty::Fn(p1, ..), Ty::Fn(p2, ..)) = (from, to)
            && p1.len() < p2.len()
        {
            let a = self.cx.padded_value(from, to);
            return self.rvalue_to_temp(Rvalue::Closure(a, vec![v]), to.clone(), span);
        }
        // A function returning a subclass reference is the same function value.
        if let (Ty::Fn(p1, r1, _), Ty::Fn(p2, r2, _)) = (from, to)
            && p1 == p2
            && class_ref(r1)
            && class_ref(r2)
        {
            return v;
        }
        if matches!((from, to), (Ty::Iface(..), Ty::Iface(..))) {
            return v;
        }
        // Literal types are their base type at runtime; a narrowed variant is its enum.
        if from.erase() == to.erase() {
            return v;
        }
        // A union into a wider one (#314): each member, by its tag, into the wider union.
        if let (Ty::Union(_, fms), Ty::Union(..)) = (from, to) {
            let vp = match v {
                Operand::Copy(p) => p,
                other => {
                    let p = Place::local(self.temp(from.clone()));
                    self.assign(p.clone(), Rvalue::Use(other), span);
                    p
                }
            };
            let res = Place::local(self.temp(to.clone()));
            let tag = self.rvalue_to_temp(
                Rvalue::Tag(Operand::Copy(vp.clone())),
                Ty::Int(IntTy::U32),
                span,
            );
            let join = self.new_block();
            for (i, m) in fms.iter().enumerate() {
                let yes = self.new_block();
                let no = self.new_block();
                let eq = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        tag.clone(),
                        Operand::Const(Const::Int(i as i128, IntTy::U32)),
                    ),
                    Ty::Bool,
                    span,
                );
                self.terminate(Terminator::Branch {
                    cond: eq,
                    then: yes,
                    else_: no,
                });
                self.switch_to(yes);
                let part = Operand::Copy(vp.variant_field(i as u32, 0));
                let c = self.convert(part, m, to, span);
                self.assign(res.clone(), Rvalue::Use(c), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(no);
            }
            self.terminate(Terminator::Goto(join));
            self.switch_to(join);
            return Operand::Copy(res);
        }
        if let Ty::Union(eid, ms) = to {
            let i = ms
                .iter()
                .position(|m| m == from)
                .or_else(|| ms.iter().position(|m| from.widens_to(m)))
                .or_else(|| ms.iter().position(|m| m.erase() == from.erase()))
                // A subclass goes into its base class's member (#1), a class or struct into
                // an interface it implements.
                .or_else(|| {
                    ms.iter().position(|m| match (from, m) {
                        (Ty::Class(a, _, _), Ty::Class(b, _, _)) => {
                            self.cx.program.is_subclass(*a, *b)
                        }
                        (Ty::Class(a, _, _) | Ty::Struct(a, _, _), Ty::Iface(i, _, _)) => {
                            self.cx.program.implements(*a, *i)
                        }
                        _ => false,
                    })
                })
                // A function taking fewer parameters (#361): the member whose leading
                // parameters and result are its own (#383).
                .or_else(|| {
                    ms.iter().position(|m| match (from.erase(), m.erase()) {
                        (Ty::Fn(ps, r, _), Ty::Fn(mps, mr, _)) => {
                            ps.len() <= mps.len()
                                && ps
                                    .iter()
                                    .zip(mps.iter())
                                    .all(|(a, b)| a.erase() == b.erase())
                                && r.erase() == mr.erase()
                        }
                        _ => false,
                    })
                })
                .unwrap_or(0);
            let member = ms[i].clone();
            let inner = self.convert(v, from, &member, span);
            return self.rvalue_to_temp(
                Rvalue::Variant(*eid, i as u32, vec![inner]),
                to.clone(),
                span,
            );
        }
        // An array or a string as an `Iterable`: wrapped in a class that is one.
        if let (Ty::Array(_) | Ty::Str, Ty::Iface(iface, _, _)) = (from, to)
            && Some(*iface) == self.cx.program.iterable_iface
        {
            let (name, subst) = match from {
                Ty::Array(t) => ("__arrayIterable", vec![(**t).clone()]),
                _ => ("__stringIterable", vec![Ty::Char]),
            };
            let f = self.cx.core_fn(name);
            let f = self.cx.instance(f, vec![(f.0, subst)]);
            return self.call_fn_value(f, vec![v], to.clone(), span);
        }
        if let (Ty::Enum(eid, _, args), Ty::Iface(iface, _, _)) = (from, to) {
            let it = self.cx.enum_itable(*eid, args, *iface);
            return self.rvalue_to_temp(Rvalue::ToIface(v, it), to.clone(), span);
        }
        if let (Ty::Class(imp, _, args) | Ty::Struct(imp, _, args), Ty::Iface(iface, _, _)) =
            (from, to)
        {
            let it = self.cx.itable(*imp, args, *iface);
            return self.rvalue_to_temp(Rvalue::ToIface(v, it), to.clone(), span);
        }
        match (from, to) {
            (Ty::Nullable(a), Ty::Nullable(b)) => {
                // Null stays null; a value converts.
                let res = Place::local(self.temp(to.clone()));
                let is_null = self.rvalue_to_temp(Rvalue::IsNull(v.clone()), Ty::Bool, span);
                let null_bb = self.new_block();
                let some_bb = self.new_block();
                let join = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: null_bb,
                    else_: some_bb,
                });
                self.switch_to(null_bb);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Null(to.clone()))),
                    span,
                );
                self.terminate(Terminator::Goto(join));
                self.switch_to(some_bb);
                let inner = self.rvalue_to_temp(Rvalue::Unwrap(v), (**a).clone(), span);
                let c = self.convert(inner, a, b, span);
                self.assign(res.clone(), Rvalue::WrapSome(c, to.clone()), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                return Operand::Copy(res);
            }
            (_, Ty::Nullable(b)) => {
                let c = self.convert(v, from, b, span);
                return self.rvalue_to_temp(Rvalue::WrapSome(c, to.clone()), to.clone(), span);
            }
            _ => {}
        }
        match (&v, to) {
            (Operand::Const(Const::Int(n, _)), Ty::Int(it)) => Operand::Const(Const::Int(*n, *it)),
            (Operand::Const(Const::Int(n, _)), Ty::Float(ft)) => {
                Operand::Const(Const::Float(*n as f64, *ft))
            }
            _ => self.rvalue_to_temp(Rvalue::Cast(v, to.clone()), to.clone(), span),
        }
    }

    fn expr_inner(&mut self, e: &Expr) -> Operand {
        let ty = self.ty(e);
        match &e.kind {
            ExprKind::Int(v, _) => int_const(*v as i128, &ty.erase()),
            ExprKind::Float(v, _) => match ty.erase() {
                Ty::Float(ft) => Operand::Const(Const::Float(*v, ft)),
                _ => Operand::Const(Const::Void),
            },
            ExprKind::Str(s) => match ty {
                Ty::Char => Operand::Const(Const::Char(s.chars().next().unwrap_or('\0'))),
                _ => Operand::Const(Const::Str(s.clone())),
            },
            ExprKind::Bool(b) => Operand::Const(Const::Bool(*b)),
            // The coercion to the expected `T?` turns this into `Const::Null`.
            ExprKind::Null => Operand::Const(Const::Void),
            ExprKind::NonNull(inner) => {
                let v = self.expr(inner);
                if !matches!(self.ty_of(inner), Ty::Nullable(_)) {
                    return v;
                }
                let is_null = self.rvalue_to_temp(Rvalue::IsNull(v.clone()), Ty::Bool, e.span);
                let ok =
                    self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, is_null), Ty::Bool, e.span);
                self.panic_unless(ok, panics::NULL_UNWRAP, e.span);
                self.rvalue_to_temp(Rvalue::Unwrap(v), ty, e.span)
            }
            ExprKind::OptChain { tmp, base, rest } => self.opt_chain(*tmp, base, rest, ty, e.span),
            ExprKind::Variant {
                enum_,
                variant,
                args,
            } => {
                let n = self.cx.program.enum_def(*enum_).variants[*variant as usize]
                    .fields
                    .len();
                let mut ops: Vec<Option<Operand>> = vec![None; n];
                if let Some(args) = args {
                    let order = self.cx.types.variant_args[&e.id].clone();
                    // Evaluate in source order, store in declaration order.
                    for (a, slot) in args.iter().zip(order) {
                        let v = self.expr(&a.value);
                        ops[slot as usize] = Some(v);
                    }
                }
                let ops = ops
                    .into_iter()
                    .map(|o| o.expect("every field given"))
                    .collect();
                self.rvalue_to_temp(Rvalue::Variant(*enum_, *variant, ops), ty, e.span)
            }
            ExprKind::Match {
                scrutinee,
                arms,
                switch,
            } => self.match_expr(scrutinee, arms, switch.is_some(), ty, e.span),
            ExprKind::Is { expr, pat } => {
                let place = self.place_of(expr);
                let res = Place::local(self.temp(Ty::Bool));
                let no = self.new_block();
                let join = self.new_block();
                self.match_pattern(pat, &place, no);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Bool(true))),
                    e.span,
                );
                self.terminate(Terminator::Goto(join));
                self.switch_to(no);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Bool(false))),
                    e.span,
                );
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                Operand::Copy(res)
            }
            ExprKind::Var(v) if self.cx.types.narrowed.contains(&e.id) => {
                Operand::Copy(self.narrowed_place(*v, &ty, e.span))
            }
            ExprKind::TypeOf(inner) => {
                let t = self.ty_of(inner);
                let v = self.expr(inner);
                self.type_name(v, &t, e.span)
            }
            ExprKind::Unsafe(b) => self.block(b),
            ExprKind::Arena { body, first, end } => {
                self.arena_block(body, (*first as usize, *end as usize), ty, e.span)
            }
            ExprKind::RawArenaAlloc {
                ty: t,
                arena,
                count,
            } => {
                let h = self.expr(arena);
                let n = self.expr(count);
                let t = self.mono(t);
                self.rvalue_to_temp(Rvalue::RawArenaAlloc(t, h, n), ty, e.span)
            }
            ExprKind::PtrOf(inner) => {
                let place = self.place_of(inner);
                self.rvalue_to_temp(Rvalue::Ref(place), ty, e.span)
            }
            ExprKind::SizeOf { ty: t, align } => {
                let t = self.mono(t);
                self.rvalue_to_temp(Rvalue::SizeOf(t, *align), ty, e.span)
            }
            ExprKind::BitCast(inner, to) => {
                let v = self.expr(inner);
                let to = self.mono(to);
                self.rvalue_to_temp(Rvalue::BitCast(v, to), ty, e.span)
            }
            ExprKind::Var(v) => Operand::Copy(self.var_place(*v, e.span)),
            ExprKind::Tailcall(inner) => {
                let ExprKind::Call { callee, args, .. } = &inner.kind else {
                    return Operand::Const(Const::Void);
                };
                let pending = !self.finallies.is_empty()
                    || !self.handlers.is_empty()
                    || !self.guards.is_empty();
                if pending && self.cx.reported.insert((e.span.start, e.span.end)) {
                    self.cx.diags.push(
                        Diagnostic::error(
                            codes::BAD_TAILCALL,
                            "`tailcall` leaves a `try`, `using`, `arena` or `for`-`of` that isn't done",
                        )
                        .primary(e.span, "can't be a guaranteed tail call")
                        .note("what they do at their end would have to run after the call")
                        .help("call it without `tailcall`, or after them"),
                    );
                }
                let id = match &callee.kind {
                    ExprKind::Fn(id) => *id,
                    _ => self.cx.types.overloads[&inner.id],
                };
                let ops = self.call_operands(inner, id, args);
                let loc = self.loc(e.span);
                self.diverge(Terminator::TailCall {
                    callee: id,
                    args: ops,
                    loc,
                });
                Operand::Const(Const::Void)
            }
            ExprKind::FnAddr(id) => self.rvalue_to_temp(Rvalue::FnAddr(*id), ty, e.span),
            ExprKind::Fn(id) if matches!(ty, Ty::Fn(..)) => {
                let a = self.cx.fn_value(*id);
                self.rvalue_to_temp(Rvalue::Closure(a, Vec::new()), ty, e.span)
            }
            // An overloaded function as a value: the overload the expected type chose (#151).
            ExprKind::Overloaded(_)
                if matches!(ty, Ty::Fn(..)) && self.cx.types.overloads.contains_key(&e.id) =>
            {
                let a = self.cx.fn_value(self.cx.types.overloads[&e.id]);
                self.rvalue_to_temp(Rvalue::Closure(a, Vec::new()), ty, e.span)
            }
            ExprKind::Closure(id) => {
                let info = self
                    .cx
                    .program
                    .func(*id)
                    .closure
                    .clone()
                    .expect("a closure");
                // A generator's step (also an async method's body) can run after the caller's
                // frame is gone: it gets its own copy of a struct `this` (#15).
                let escapes = self.cx.program.func(*id).generator;
                let caps: Vec<Operand> = info
                    .captures
                    .iter()
                    .map(|c| {
                        // By reference: the variable's cell; by value: its current value.
                        let l = c.outer;
                        // A struct method's `this` is a reference: the closure keeps it.
                        let struct_this = self.hir_fn.this.is_some_and(|(this, sid)| {
                            let d = self.cx.program.struct_def(sid);
                            this == l && !d.is_class && !d.is_interface
                        });
                        if struct_this && escapes {
                            let this_ty = match self.locals[l.0 as usize].ty.clone() {
                                Ty::Ref(t) => (*t).clone(),
                                t => t,
                            };
                            let value = Operand::Copy(Place {
                                base: mir::Base::Deref(Local(l.0)),
                                proj: Vec::new(),
                            });
                            return self.rvalue_to_temp(
                                Rvalue::BoxNew(this_ty.clone(), value),
                                Ty::Ref(Box::new(this_ty)),
                                e.span,
                            );
                        }
                        if c.by_ref || struct_this {
                            Operand::Copy(Place::local(Local(l.0)))
                        } else {
                            Operand::Copy(self.place(Var::Local(l)))
                        }
                    })
                    .collect();
                let fid = if in_generic_context(self.cx.program, *id) {
                    let subst = self.cx.cur_subst.clone();
                    self.cx.instance(*id, subst)
                } else {
                    *id
                };
                self.rvalue_to_temp(Rvalue::Closure(fid, caps), ty, e.span)
            }
            ExprKind::Comptime { f, limit } => {
                let fid = if in_generic_context(self.cx.program, *f) {
                    let subst = self.cx.cur_subst.clone();
                    self.cx.instance(*f, subst)
                } else {
                    *f
                };
                self.rvalue_to_temp(Rvalue::Comptime(fid, *limit), ty, e.span)
            }
            ExprKind::Fn(_) | ExprKind::Builtin(_) | ExprKind::Overloaded(_) | ExprKind::Error => {
                Operand::Const(Const::Void)
            }
            ExprKind::NamedArg { value, .. } | ExprKind::Spread(value) => self.expr(value),
            ExprKind::Unary(_, inner) if self.cx.types.op_calls.contains_key(&e.id) => {
                let m = self.cx.types.op_calls[&e.id];
                self.user_call(e, m, inner, &[], ty)
            }
            ExprKind::Unary(op, inner) => {
                if *op == ast::UnOp::Neg
                    && let ExprKind::Int(v, _) = inner.kind
                {
                    return int_const(-(v as i128), &ty);
                }
                let v = self.expr(inner);
                let op = match op {
                    ast::UnOp::Neg => mir::UnOp::Neg,
                    ast::UnOp::Not => mir::UnOp::Not,
                    ast::UnOp::BitNot => mir::UnOp::BitNot,
                    ast::UnOp::Plus => return v,
                    _ => unreachable!("resolved earlier"),
                };
                self.rvalue_to_temp(Rvalue::Unary(op, v), ty, e.span)
            }
            ExprKind::Binary(op, l, r) => self.binary(e, *op, l, r, ty),
            ExprKind::Assign { .. } | ExprKind::IncDec { .. }
                if self.cx.types.reactive_writes.contains(&e.id) =>
            {
                self.cell_write(e)
            }
            ExprKind::Assign {
                op: None,
                target: hir::Target::Index { object, index, .. },
                value,
            } if self.cx.types.op_calls.contains_key(&e.id) => {
                let m = self.cx.types.op_calls[&e.id];
                self.user_call(e, m, object, &[index, value], Ty::Void);
                Operand::Const(Const::Void)
            }
            ExprKind::Assign { target, .. } | ExprKind::IncDec { target, .. }
                if self.is_through(target) =>
            {
                self.write_through(e)
            }
            ExprKind::Assign {
                op: Some(_),
                target,
                value,
            } if self.cx.types.op_calls.contains_key(&e.id) => {
                // `v += w` with `operator +`: `v = v + w`.
                let m = self.cx.types.op_calls[&e.id];
                let mut checks = Vec::new();
                let place = self.target_place(target, &mut checks, e.span);
                self.emit_checks(&checks);
                let t = self.place_ty(&place);
                // (On a copy: evaluating `w` may change `v`, or move an array's elements.)
                let old = Place::local(self.temp(t.clone()));
                self.assign(
                    old.clone(),
                    Rvalue::Use(Operand::Copy(place.clone())),
                    e.span,
                );
                let recv = self.receiver(&old, &t, e.span);
                let mut ops = vec![recv];
                let rest = self.call_operands(e, m, std::slice::from_ref(&**value));
                ops.extend(rest);
                let v = self.call_fn_value(m, ops, t, e.span);
                // (And the array may have shrunk.)
                self.emit_checks(&checks);
                self.assign(place, Rvalue::Use(v), e.span);
                Operand::Const(Const::Void)
            }
            // The first value of a `let x: T` that functions use: from now on they can.
            ExprKind::Assign {
                op: None,
                target: hir::Target::Var(v @ Var::Global(g)),
                value,
            } if self.cx.late_globals.contains(g) => {
                let place = self.place(*v);
                let result = self.assign_to(e, &None, value, place, Vec::new());
                let flag = self.cx.inited_flag(*g);
                let t = Rvalue::Use(Operand::Const(Const::Bool(true)));
                self.assign(Place::global(flag), t, e.span);
                result
            }
            ExprKind::Assign { op, target, value } => {
                let mut checks = Vec::new();
                let place = self.target_place(target, &mut checks, e.span);
                let hook_place = place.clone();
                let result = self.assign_to(e, op, value, place, checks);
                self.place_hook("__triggerObject", &hook_place, e.span);
                result
            }
            ExprKind::IncDec {
                target,
                inc,
                prefix,
            } => {
                let mut checks = Vec::new();
                let place = self.target_place(target, &mut checks, e.span);
                self.emit_checks(&checks);
                let vt = self.place_ty(&place);
                let Ty::Int(it) = vt else {
                    return Operand::Const(Const::Void);
                };
                let old = self.rvalue_to_temp(
                    Rvalue::Use(Operand::Copy(place.clone())),
                    vt.clone(),
                    e.span,
                );
                let op = if *inc {
                    mir::BinOp::Add
                } else {
                    mir::BinOp::Sub
                };
                let new = self.rvalue_to_temp(
                    Rvalue::Binary(op, old.clone(), Operand::Const(Const::Int(1, it))),
                    vt,
                    e.span,
                );
                self.assign(place.clone(), Rvalue::Use(new.clone()), e.span);
                self.place_hook("__triggerObject", &place, e.span);
                if *prefix { new } else { old }
            }
            ExprKind::Call { callee, args, .. } => self.call(e, callee, args, ty),
            ExprKind::Member { object, .. } if self.ty_of(object) == Ty::Str => {
                let s = self.expr(object);
                self.rvalue_to_temp(Rvalue::StrLen(s), ty, e.span)
            }
            ExprKind::Member { object, .. } if matches!(self.ty_of(object), Ty::Array(_)) => {
                let a = self.expr(object);
                let at = self.ty_of(object);
                self.object_hook("__trackObject", a.clone(), &at, e.span);
                self.rvalue_to_temp(Rvalue::ArrayLen(a), ty, e.span)
            }
            ExprKind::Member { object, .. } if matches!(self.ty_of(object), Ty::Fixed(..)) => {
                let Ty::Fixed(_, n) = self.ty_of(object) else {
                    unreachable!()
                };
                self.expr(object);
                Operand::Const(Const::Int(n as i128, IntTy::I64))
            }
            // `obj.m` as a value (#151): a closure over the receiver.
            ExprKind::Member { object, name, .. }
                if self.cx.types.bound_methods.contains_key(&e.id) =>
            {
                let m = self.cx.types.bound_methods[&e.id];
                let rt = self.ty_of(object).clone();
                let slot = match &rt {
                    Ty::Class(sid, ..) => self.cx.program.struct_def(*sid).slot_of(m),
                    _ => None,
                };
                let recv = self.expr(object);
                let a = self.cx.bound_value(m, slot, rt);
                self.rvalue_to_temp(Rvalue::Closure(a, vec![recv]), ty, e.span)
            }
            // `rec.name`: `rec.get("name")` (#383).
            ExprKind::Member { object, name, .. } if self.cx.types.records.contains(&e.id) => {
                let rt = self.ty_of(object);
                let sid = self.cx.core_struct("Map");
                let get = self
                    .cx
                    .program
                    .struct_def(sid)
                    .method("get")
                    .expect("Map.get");
                let get = self.method_of(get, &rt);
                let recv = self.expr(object);
                let key = Operand::Const(Const::Str(name.clone()));
                self.call_fn_value(get, vec![recv, key], ty, e.span)
            }
            ExprKind::Member { object, .. } if self.cx.types.getters.contains_key(&e.id) => {
                let g = self.cx.types.getters[&e.id];
                let rt = self.ty_of(object);
                let g = self.method_of(g, &rt);
                let recv = self.expr(object);
                self.call_fn_value(g, vec![recv], ty, e.span)
            }
            ExprKind::Member { .. } => {
                // (The cell itself for a reactive field: `expr` reads it.)
                let mut checks = Vec::new();
                let place = self.place_deferred_raw(e, &mut checks);
                self.emit_checks(&checks);
                let v = self.read_place(place.clone(), e.span);
                self.place_hook("__trackObject", &place, e.span);
                v
            }
            ExprKind::CtorCall { args, .. } => {
                let hctor = self.cx.types.ctor_calls[&e.id];
                let ctor = self.method_target(e, hctor);
                let (this, _) = self.hir_fn.this.expect("inside a constructor");
                let mut ops = vec![Operand::Copy(self.place(hir::Var::Local(this)))];
                let rest = self.call_operands(e, hctor, args);
                ops.extend(rest);
                self.call_fn_value(ctor, ops, Ty::Void, e.span)
            }
            ExprKind::SuperCall { method, args } => {
                let (this, _) = self.hir_fn.this.expect("inside a method");
                let mut ops = vec![Operand::Copy(self.place(hir::Var::Local(this)))];
                let rest = self.call_operands(e, *method, args);
                ops.extend(rest);
                // (A generic base's method: its instance, #51.)
                let m = self.method_target(e, *method);
                self.call_fn_value(m, ops, ty, e.span)
            }
            ExprKind::InstanceOf { expr, class } => {
                let v = self.expr(expr);
                // (With its type arguments: each instance is a type of its own in WasmGC.)
                let c = self.mono(class);
                self.rvalue_to_temp(Rvalue::InstanceOf(v, c), Ty::Bool, e.span)
            }
            ExprKind::New { args, .. } => {
                let cty = ty.clone();
                let obj = self.rvalue_to_temp(Rvalue::New(cty.clone()), cty, e.span);
                let hctor = self.cx.types.ctor_calls[&e.id];
                let ctor = self.method_target(e, hctor);
                let mut ops = vec![obj.clone()];
                let rest = self.call_operands(e, hctor, args);
                ops.extend(rest);
                self.call_fn_value(ctor, ops, Ty::Void, e.span);
                obj
            }
            ExprKind::RestOf { object, .. } => {
                // The kept fields, copied from the object into the anonymous one (#53).
                let src_ty = self.ty_of(object);
                let v = self.expr(object);
                let src = self.temp(src_ty);
                self.assign(Place::local(src), Rvalue::Use(v), e.span);
                let ops: Vec<Operand> = self.cx.types.rest_fields[&e.id]
                    .iter()
                    .map(|i| Operand::Copy(Place::local(src).field(*i)))
                    .collect();
                self.new_object(&ty, ops, e.span)
            }
            ExprKind::Object { fields, .. } if self.cx.types.map_literals.contains_key(&e.id) => {
                self.map_literal(fields, ty, e.span)
            }
            ExprKind::Object { fields, .. }
                if self.cx.types.object_variants.contains_key(&e.id) =>
            {
                let (eid, vi, order) = self.cx.types.object_variants[&e.id].clone();
                let n = self.cx.program.enum_def(eid).variants[vi as usize]
                    .fields
                    .len();
                let mut ops: Vec<Option<Operand>> = vec![None; n];
                for (f, slot) in fields.iter().zip(&order) {
                    let v = self.expr(&f.value);
                    ops[*slot as usize] = Some(v);
                }
                // Optional fields left out are null.
                let tys: Vec<Ty> = self.cx.program.enum_def(eid).variants[vi as usize]
                    .fields
                    .iter()
                    .map(|f| f.ty.clone())
                    .collect();
                let ops = ops
                    .into_iter()
                    .zip(tys)
                    .map(|(o, t)| o.unwrap_or(Operand::Const(Const::Null(t))))
                    .collect();
                self.rvalue_to_temp(Rvalue::Variant(eid, vi, ops), ty, e.span)
            }
            ExprKind::Object { fields, .. } => {
                let (sid, order) = self.cx.types.objects[&e.id].clone();
                let nfields = self.cx.program.struct_def(sid).fields.len();
                let mut ops: Vec<Option<Operand>> = vec![None; nfields];
                // Evaluate in source order, store in declaration order; a spread sets every
                // field, and later entries win.
                for (f, slot) in fields.iter().zip(&order) {
                    let v = self.expr(&f.value);
                    if *slot == pikoc_sema::typeck::SPREAD_SLOT {
                        let src = self.temp(ty.clone());
                        self.assign(Place::local(src), Rvalue::Use(v), f.value.span);
                        for (j, op) in ops.iter_mut().enumerate().take(nfields) {
                            *op = Some(Operand::Copy(Place::local(src).field(j as u32)));
                        }
                        continue;
                    }
                    ops[*slot as usize] = Some(v);
                }
                // Optional fields left out are `null`.
                let owner = Ty::type_owner(sid);
                let targs = ty.type_args().to_vec();
                let ops = ops
                    .into_iter()
                    .enumerate()
                    .map(|(i, o)| {
                        o.unwrap_or_else(|| {
                            let ft = &self.cx.program.struct_def(sid).fields[i].ty;
                            Operand::Const(Const::Null(ft.subst(owner, &targs)))
                        })
                    })
                    .collect();
                if matches!(ty, Ty::Class(..)) {
                    // An anonymous object (#53): a class, so a new shared object.
                    return self.new_object(&ty, ops, e.span);
                }
                self.rvalue_to_temp(Rvalue::Aggregate(ty.clone(), ops), ty, e.span)
            }
            ExprKind::Index { object, index, .. } if self.ty_of(object) == Ty::Str => {
                let s = self.expr(object);
                let i = self.expr(index);
                self.rvalue_to_temp(Rvalue::StrCharAt(s, i), ty, e.span)
            }
            ExprKind::Index { object, index, .. } if self.cx.types.op_calls.contains_key(&e.id) => {
                let m = self.cx.types.op_calls[&e.id];
                self.user_call(e, m, object, &[index], ty)
            }
            ExprKind::Index { .. } => {
                let place = self.place_of(e);
                let v = self.read_place(place.clone(), e.span);
                self.place_hook("__trackObject", &place, e.span);
                v
            }
            ExprKind::Array(elems) => {
                let ops: Vec<Operand> = elems.iter().map(|x| self.expr(x)).collect();
                match &ty {
                    Ty::Array(t) => {
                        let t = (**t).clone();
                        self.rvalue_to_temp(Rvalue::ArrayNew(t, ops), ty, e.span)
                    }
                    Ty::Tuple(_) | Ty::Fixed(..) => {
                        self.rvalue_to_temp(Rvalue::Tuple(ty.clone(), ops), ty, e.span)
                    }
                    _ => Operand::Const(Const::Void),
                }
            }
            ExprKind::Repeat { value, count } => {
                let v = self.expr(value);
                if !matches!(ty, Ty::Fixed(..)) {
                    return Operand::Const(Const::Void);
                }
                self.rvalue_to_temp(Rvalue::Repeat(v, *count), ty, e.span)
            }
            // `[v; N]` in an instance: its type has the length.
            ExprKind::RepeatN { value, .. } => {
                let v = self.expr(value);
                let Ty::Fixed(_, n) = ty else {
                    return Operand::Const(Const::Void);
                };
                self.rvalue_to_temp(Rvalue::Repeat(v, n), ty, e.span)
            }
            ExprKind::TypeInfo { ty, member, elem } => {
                let t = self.mono(ty);
                self.type_info(&t, *member, elem, e.span)
            }
            ExprKind::TypeValue(_) => Operand::Const(Const::Void),
            // A `comptime` parameter: this instance's constant.
            ExprKind::ConstParam(t) => match self.mono(t) {
                Ty::Lits(_, vs) => match vs.first() {
                    Some(LitVal::Int(v)) => int_const(*v, &ty.erase()),
                    Some(LitVal::Bool(b)) => Operand::Const(Const::Bool(*b)),
                    Some(LitVal::Str(s)) => Operand::Const(Const::Str(s.to_string())),
                    None => Operand::Const(Const::Void),
                },
                _ => Operand::Const(Const::Void),
            },
            ExprKind::Range { start, end } => {
                let a = self.expr(start);
                let b = self.expr(end);
                let Ty::Range(it) = ty else {
                    return Operand::Const(Const::Void);
                };
                let one = Operand::Const(Const::Int(1, it));
                self.rvalue_to_temp(Rvalue::Tuple(ty.clone(), vec![a, b, one]), ty, e.span)
            }
            ExprKind::ForOf { var, iter, body } => {
                self.for_of(*var, iter, body, e.span);
                Operand::Const(Const::Void)
            }
            ExprKind::Template { quasis, parts } => self.template(quasis, parts, e.span),
            ExprKind::If { cond, then, else_ } => {
                self.if_expr(cond, then, else_.as_deref(), ty, e.span)
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Loop(b) => {
                let body = self.new_block();
                let exit = self.new_block();
                let result = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                self.terminate(Terminator::Goto(body));
                self.switch_to(body);
                self.loops.push(LoopTarget {
                    brk: exit,
                    cont: body,
                    result: result.clone(),
                });
                self.block(b);
                self.loops.pop();
                self.terminate(Terminator::Goto(body));
                self.switch_to(exit);
                match result {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::While {
                cond,
                body,
                update,
                test_first,
                rebox,
            } => {
                let cond_bb = self.new_block();
                let body_bb = self.new_block();
                let update_bb = update.as_ref().map(|_| self.new_block());
                let exit = self.new_block();
                self.terminate(Terminator::Goto(if *test_first {
                    cond_bb
                } else {
                    body_bb
                }));
                self.switch_to(cond_bb);
                let c = self.expr(cond);
                self.terminate(Terminator::Branch {
                    cond: c,
                    then: body_bb,
                    else_: exit,
                });
                self.switch_to(body_bb);
                let cont = update_bb.unwrap_or(cond_bb);
                self.loops.push(LoopTarget {
                    brk: exit,
                    cont,
                    result: None,
                });
                self.expr(body);
                self.loops.pop();
                self.terminate(Terminator::Goto(cont));
                if let (Some(u), Some(ubb)) = (update, update_bb) {
                    self.switch_to(ubb);
                    // Closures of this iteration keep its cell; the next one gets a copy.
                    for l in rebox {
                        let t = self.var_ty(Var::Local(*l));
                        self.assign(
                            Place::local(Local(l.0)),
                            Rvalue::BoxNew(t, Operand::Copy(Place::deref(Local(l.0)))),
                            e.span,
                        );
                    }
                    self.expr(u);
                    self.terminate(Terminator::Goto(cond_bb));
                }
                self.switch_to(exit);
                Operand::Const(Const::Void)
            }
            ExprKind::TryOpt(inner) | ExprKind::TryBang(inner) => {
                let bang = matches!(e.kind, ExprKind::TryBang(_));
                let result = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let dispatch = self.new_block();
                let done = self.new_block();
                self.handlers.push(dispatch);
                let v = self.expr(inner);
                let it = self.ty(inner);
                self.handlers.pop();
                if let Some(r) = &result
                    && it != Ty::Never
                {
                    let v = self.convert(v, &it, &ty, e.span);
                    self.assign(r.clone(), Rvalue::Use(v), e.span);
                }
                self.terminate(Terminator::Goto(done));
                self.switch_to(dispatch);
                let (exc, tag) = self.take_exception(e.span);
                if bang {
                    // `try!`: the error becomes a panic with its message.
                    let (_, msg) = self.exception_text(&exc, &tag, e.span, false);
                    let loc = self.loc(e.span);
                    self.terminate(Terminator::Panic { msg, loc });
                } else {
                    if let Some(r) = &result {
                        self.assign(
                            r.clone(),
                            Rvalue::Use(Operand::Const(Const::Null(ty.clone()))),
                            e.span,
                        );
                    }
                    self.terminate(Terminator::Goto(done));
                }
                self.switch_to(done);
                match result {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Yield(inner) => {
                let v = self.expr(inner);
                let it = self.ty(inner);
                let value = self.temp(it);
                self.assign(Place::local(value), Rvalue::Use(v), e.span);
                // Leaving the step: out of the panic guards around it.
                for _ in 0..self.guards.len() {
                    self.unguard();
                }
                let save = self.new_block();
                let resume = self.new_block();
                self.terminate(Terminator::Goto(save));
                self.generator
                    .as_mut()
                    .expect("resolver allows `yield` only in generators")
                    .yields
                    .push((save, value, resume));
                self.switch_to(resume);
                // Back inside them, in this call's frame.
                for handler in self.guards.clone() {
                    let body = self.new_block();
                    self.terminate(Terminator::Guard { body, handler });
                    self.switch_to(body);
                }
                Operand::Const(Const::Void)
            }
            ExprKind::WorkerTake { ty: t, handle } => {
                let h = self.expr(handle);
                let t = self.mono(t);
                self.rvalue_to_temp(Rvalue::WorkerTake(t, h), ty, e.span)
            }
            ExprKind::ExitUncaught(inner) => {
                let v = self.expr(inner);
                let tag = Operand::Const(Const::Int(0, IntTy::U32));
                self.set_exception(v, tag, e.span);
                let (raw, tag) = self.take_exception(e.span);
                let (class, msg) = self.exception_text(&raw, &tag, e.span, true);
                self.diverge(Terminator::Uncaught { class, msg });
                Operand::Const(Const::Void)
            }
            ExprKind::ThrowUnchecked(inner) => {
                let v = self.expr(inner);
                let tag = Operand::Const(Const::Int(0, IntTy::U32));
                self.set_exception(v, tag, e.span);
                let target = self.raise_target();
                self.diverge(Terminator::Goto(target));
                Operand::Const(Const::Void)
            }
            ExprKind::Throw(inner) if matches!(self.ty(inner), Ty::Never) => {
                // (`throw` of a `never` value, an `E = never` instance's: it doesn't run.)
                self.expr(inner);
                self.diverge(Terminator::Unreachable);
                Operand::Const(Const::Void)
            }
            ExprKind::Throw(inner) => {
                let v = self.expr(inner);
                let it = self.ty(inner);
                match self.cx.program.throw_tag(&it) {
                    // A lightweight throwable travels boxed, with its type's tag.
                    Some(k) => {
                        let boxed = self.rvalue_to_temp(
                            Rvalue::BoxNew(it.clone(), v),
                            Ty::Ref(Box::new(it)),
                            e.span,
                        );
                        let tag = Operand::Const(Const::Int(k as i128, IntTy::U32));
                        self.set_exception(boxed, tag, e.span);
                    }
                    None => {
                        let tag = Operand::Const(Const::Int(0, IntTy::U32));
                        self.set_exception(v, tag, e.span);
                    }
                }
                let target = self.raise_target();
                self.diverge(Terminator::Goto(target));
                Operand::Const(Const::Void)
            }
            ExprKind::Try {
                body,
                catches,
                finally,
                disposing,
            } => self.try_expr(body, catches, finally.as_deref(), *disposing, ty, e.span),
            ExprKind::Break(value) => {
                let v = value.as_ref().map(|v| (self.expr(v), self.ty(v)));
                let v = match v {
                    Some((v, vt)) if !self.finallies.is_empty() && has_value(&vt) => {
                        let t = self.rvalue_to_temp(Rvalue::Use(v), vt.clone(), e.span);
                        Some((t, vt))
                    }
                    v => v,
                };
                self.run_finallies(self.loops.len());
                if self.resume_panic() {
                    return Operand::Const(Const::Void);
                }
                let target = self.loops.last().expect("resolver checked break placement");
                let (brk, result) = (target.brk, target.result.clone());
                if let (Some((v, vt)), Some(r)) = (v, result)
                    && vt != Ty::Never
                {
                    self.assign(r, Rvalue::Use(v), e.span);
                }
                self.diverge(Terminator::Goto(brk));
                Operand::Const(Const::Void)
            }
            ExprKind::Continue => {
                self.run_finallies(self.loops.len());
                if self.resume_panic() {
                    return Operand::Const(Const::Void);
                }
                let cont = self
                    .loops
                    .last()
                    .expect("resolver checked continue placement")
                    .cont;
                self.diverge(Terminator::Goto(cont));
                Operand::Const(Const::Void)
            }
            ExprKind::Return(value) => {
                let v = value.as_ref().map(|v| (self.expr(v), self.ty(v)));
                let v = match v {
                    Some((v, vt)) if !self.finallies.is_empty() && has_value(&vt) => {
                        let t = self.rvalue_to_temp(Rvalue::Use(v), vt.clone(), e.span);
                        Some((t, vt))
                    }
                    v => v,
                };
                self.run_finallies(0);
                if let Some(resume) = self.panicking {
                    self.diverge(Terminator::Goto(resume));
                    return Operand::Const(Const::Void);
                }
                if self.generator.is_some() {
                    self.generator_done(e.span);
                    let dead = self.new_block();
                    self.switch_to(dead);
                    return Operand::Const(Const::Void);
                }
                if self.hir_fn.is_entry {
                    self.exit_hooks(e.span);
                }
                let ret_has_value =
                    !self.hir_fn.is_entry && has_value(&self.cx.sig(self.fn_id).ret);
                let term = match v {
                    // After a diverging value (`tailcall`, `panic`), the return is dead.
                    Some((Operand::Const(Const::Void), _)) if ret_has_value => {
                        Terminator::Unreachable
                    }
                    Some((v, _)) if ret_has_value => Terminator::Return(Some(v)),
                    _ => Terminator::Return(None),
                };
                let loc = self.loc(e.span);
                self.term_locs.insert(self.cur.0, loc);
                self.diverge(term);
                Operand::Const(Const::Void)
            }
            ExprKind::As(inner, to) => {
                let from = self.ty(inner);
                let v = self.expr(inner);
                if from == *to {
                    return v;
                }
                if *to == Ty::Unknown {
                    return self.box_unknown(v, &from, e.span);
                }
                if from == Ty::Unknown {
                    // A checked conversion (#53): the value, or a panic.
                    let (ok, p) = self.unknown_narrow(v, to, e.span);
                    let (fine, bad) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: ok,
                        then: fine,
                        else_: bad,
                    });
                    self.switch_to(bad);
                    self.panic_with(
                        format!("`unknown` value of another type than `{to}`"),
                        e.span,
                    );
                    self.terminate(Terminator::Unreachable);
                    self.switch_to(fine);
                    if *to == Ty::Null {
                        return Operand::Const(Const::Null(to.clone()));
                    }
                    return self.rvalue_to_temp(Rvalue::Use(Operand::Copy(p)), to.clone(), e.span);
                }
                if let (Operand::Const(Const::Int(n, _)), Ty::Int(it)) = (&v, to)
                    && it.contains(*n)
                {
                    return Operand::Const(Const::Int(*n, *it));
                }
                if from.erase() == to.erase() && lits_in(to) {
                    return self.check_literal(v, &from, to, e.span);
                }
                let raw = |t: &Ty| match t {
                    Ty::Ref(_) => true,
                    Ty::Nullable(t) => matches!(**t, Ty::Ref(_)),
                    _ => false,
                };
                if raw(&from) && raw(to) {
                    // A pointer to another pointee: the same address (`ptr<T>?` is a pointer
                    // that may be 0, so null stays null).
                    return self.rvalue_to_temp(Rvalue::Use(v), to.clone(), e.span);
                }
                let v = self.rvalue_to_temp(Rvalue::Cast(v, to.clone()), to.clone(), e.span);
                self.check_literal(v, &from, to, e.span)
            }
        }
    }

    /// `for (var of iter) body` over a range, an array, a fixed array or a string.
    /// `for (x of it)` over an `Iterator<T>` (or a value's `iterator()`): call `next()` until
    /// it gives `null`.
    fn for_of_iterator(
        &mut self,
        var: hir::LocalId,
        iter: &Expr,
        body: &Expr,
        it_ty: Ty,
        span: Span,
    ) {
        let v = self.expr(iter);
        let (it, it_ty) = match self.cx.types.iterables.get(&iter.id).copied() {
            // An interface value (`Iterable<T>`): its `iterator()` through the itable.
            Some(m) if matches!(it_ty, Ty::Iface(..)) => {
                let Ty::Iface(sid, _, _) = &it_ty else {
                    unreachable!("an interface")
                };
                let slot = self
                    .cx
                    .program
                    .struct_def(*sid)
                    .methods
                    .iter()
                    .position(|(n, _)| n == "iterator")
                    .unwrap_or(0) as u32;
                let iter_ty = self.iterator_ty_of(&it_ty);
                let dest = Place::local(self.temp(iter_ty.clone()));
                let next = self.new_block();
                let loc = self.loc(span);
                self.terminate(Terminator::Call {
                    callee: Callee::Iface { slot, decl: m },
                    args: vec![v],
                    dest: Some(dest.clone()),
                    next,
                    loc,
                });
                self.switch_to(next);
                (Operand::Copy(dest), iter_ty)
            }
            Some(m) => {
                let m = self.method_of(m, &it_ty);
                let iter_ty = self.iterator_ty_of(&it_ty);
                let recv = match &it_ty {
                    Ty::Class(..) => v,
                    _ => {
                        let tmp = Place::local(self.temp(it_ty.clone()));
                        self.assign(tmp.clone(), Rvalue::Use(v), span);
                        self.rvalue_to_temp(
                            Rvalue::Ref(tmp),
                            Ty::Ref(Box::new(it_ty.clone())),
                            span,
                        )
                    }
                };
                (
                    self.call_fn_value(m, vec![recv], iter_ty.clone(), span),
                    iter_ty,
                )
            }
            None => (v, it_ty),
        };
        let it_local = self.temp(it_ty.clone());
        let it_place = Place::local(it_local);
        self.assign(it_place.clone(), Rvalue::Use(it), span);
        let sid = self.cx.program.iterator_class.expect("prelude");
        let next = self
            .cx
            .program
            .struct_def(sid)
            .method("next")
            .expect("Iterator.next");
        let next = self.method_of(next, &it_ty);
        let elem = it_ty.type_args().first().cloned().unwrap_or(Ty::Void);
        let opt = elem.clone().nullable();
        let ret = self
            .cx
            .program
            .struct_def(sid)
            .method("return")
            .expect("Iterator.return");
        let ret = self.method_of(ret, &it_ty);
        let cond_bb = self.new_block();
        let body_bb = self.new_block();
        let exit = self.new_block();
        // Leaving early (`break`, `return`, an exception) calls `it.return()` (#424).
        let early = self.new_block();
        let thrown = self.new_block();
        self.terminate(Terminator::Goto(cond_bb));
        self.switch_to(cond_bb);
        let item = self.call_fn_value(next, vec![Operand::Copy(it_place)], opt.clone(), span);
        let item_place = Place::local(self.temp(opt));
        self.assign(item_place.clone(), Rvalue::Use(item), span);
        let done = self.rvalue_to_temp(
            Rvalue::IsNull(Operand::Copy(item_place.clone())),
            Ty::Bool,
            span,
        );
        self.terminate(Terminator::Branch {
            cond: done,
            then: exit,
            else_: body_bb,
        });
        self.switch_to(body_bb);
        if has_value(&self.var_ty(hir::Var::Local(var))) {
            let var_place = self.place(hir::Var::Local(var));
            self.assign(var_place, Rvalue::Unwrap(Operand::Copy(item_place)), span);
        }
        self.finallies.push((
            Fin::IterReturn(it_local, ret, span),
            self.loops.len(),
            self.handlers.len(),
        ));
        self.handlers.push(thrown);
        self.loops.push(LoopTarget {
            brk: early,
            cont: cond_bb,
            result: None,
        });
        self.expr(body);
        self.loops.pop();
        self.handlers.pop();
        self.finallies.pop();
        self.terminate(Terminator::Goto(cond_bb));
        self.switch_to(early);
        self.iter_return(it_local, ret, span);
        self.terminate(Terminator::Goto(exit));
        self.switch_to(thrown);
        let (exc, tag) = self.take_exception(span);
        self.iter_return(it_local, ret, span);
        self.set_exception(Operand::Copy(exc), Operand::Copy(tag), span);
        let target = self.raise_target();
        self.terminate(Terminator::Goto(target));
        self.switch_to(exit);
    }

    /// The `Iterator<T>` type an iterable's `iterator()` returns.
    fn iterator_ty_of(&self, t: &Ty) -> Ty {
        let (sid, args) = match t {
            Ty::Class(s, _, a) | Ty::Struct(s, _, a) | Ty::Iface(s, _, a) => (*s, a.clone()),
            _ => return Ty::Error,
        };
        let m = self
            .cx
            .program
            .struct_def(sid)
            .method("iterator")
            .expect("checked");
        self.cx.sig(m).ret.subst(Ty::type_owner(sid), &args)
    }

    fn for_of(&mut self, var: hir::LocalId, iter: &Expr, body: &Expr, span: Span) {
        let it_ty = self.ty_of(iter);
        // `for (i of a..b)`: a plain counting loop (step 1 can't overflow past `b`).
        let literal = match (&iter.kind, &it_ty) {
            (ExprKind::Range { start, end }, Ty::Range(it)) => {
                let a = self.expr(start);
                let b = self.expr(end);
                let end = Place::local(self.temp(Ty::Int(*it)));
                self.assign(end.clone(), Rvalue::Use(b), iter.span);
                Some((a, end))
            }
            _ => None,
        };
        if !has_value(&it_ty) {
            self.expr(iter);
            return;
        }
        let iterator = self.cx.program.iterator_class;
        let is_iterator = matches!(&it_ty, Ty::Class(s, ..) if Some(*s) == iterator);
        if is_iterator || self.cx.types.iterables.contains_key(&iter.id) {
            self.for_of_iterator(var, iter, body, it_ty, span);
            return;
        }
        // The iterated value (unused for a literal range).
        let src = match literal {
            Some(_) => Place::local(Local(0)),
            None => Place::local(self.temp(it_ty.clone())),
        };
        let start = match &literal {
            Some((a, _)) => a.clone(),
            None => {
                let v = self.expr(iter);
                self.assign(src.clone(), Rvalue::Use(v), iter.span);
                self.object_hook(
                    "__trackObject",
                    Operand::Copy(src.clone()),
                    &it_ty,
                    iter.span,
                );
                match &it_ty {
                    Ty::Range(_) => Operand::Copy(src.field(0)),
                    _ => Operand::Const(Const::Int(0, IntTy::I64)),
                }
            }
        };
        let var_place = self.place(hir::Var::Local(var));
        let var_has_value = has_value(&self.var_ty(hir::Var::Local(var)));
        let counter_ty = match &it_ty {
            Ty::Range(it) => Ty::Int(*it),
            _ => Ty::INT,
        };
        let i = Place::local(self.temp(counter_ty.clone()));
        self.assign(i.clone(), Rvalue::Use(start), span);
        let cond_bb = self.new_block();
        let body_bb = self.new_block();
        let update_bb = self.new_block();
        let exit = self.new_block();
        self.terminate(Terminator::Goto(cond_bb));

        self.switch_to(cond_bb);
        let end = match &it_ty {
            Ty::Range(_) if literal.is_some() => Operand::Copy(literal.clone().unwrap().1),
            Ty::Range(_) => Operand::Copy(src.field(1)),
            Ty::Fixed(_, n) => Operand::Const(Const::Int(*n as i128, IntTy::I64)),
            Ty::Str => {
                self.rvalue_to_temp(Rvalue::StrLen(Operand::Copy(src.clone())), Ty::INT, span)
            }
            _ => self.rvalue_to_temp(Rvalue::ArrayLen(Operand::Copy(src.clone())), Ty::INT, span),
        };
        let c = self.rvalue_to_temp(
            Rvalue::Binary(mir::BinOp::Lt, Operand::Copy(i.clone()), end),
            Ty::Bool,
            span,
        );
        self.terminate(Terminator::Branch {
            cond: c,
            then: body_bb,
            else_: exit,
        });

        self.switch_to(body_bb);
        if var_has_value {
            let item = match &it_ty {
                Ty::Range(_) => Rvalue::Use(Operand::Copy(i.clone())),
                Ty::Str => Rvalue::StrCharAt(Operand::Copy(src.clone()), Operand::Copy(i.clone())),
                _ => {
                    let Place {
                        base: mir::Base::Local(il),
                        ..
                    } = i
                    else {
                        unreachable!()
                    };
                    Rvalue::Use(Operand::Copy(src.index(il)))
                }
            };
            self.assign(var_place, item, span);
        }
        self.loops.push(LoopTarget {
            brk: exit,
            cont: update_bb,
            result: None,
        });
        self.expr(body);
        self.loops.pop();
        self.terminate(Terminator::Goto(update_bb));

        self.switch_to(update_bb);
        let step = match &it_ty {
            Ty::Range(it) if literal.is_some() => Operand::Const(Const::Int(1, *it)),
            Ty::Range(_) => Operand::Copy(src.field(2)),
            _ => Operand::Const(Const::Int(1, IntTy::I64)),
        };
        if let (Ty::Range(_), None) = (&it_ty, &literal) {
            // Stop instead of overflowing past the type's maximum: `(0..255u8).step(10)`.
            let ov = self.rvalue_to_temp(
                Rvalue::Overflows(mir::BinOp::Add, Operand::Copy(i.clone()), step.clone()),
                Ty::Bool,
                span,
            );
            let next = self.new_block();
            self.terminate(Terminator::Branch {
                cond: ov,
                then: exit,
                else_: next,
            });
            self.switch_to(next);
        }
        self.assign(
            i.clone(),
            Rvalue::Binary(mir::BinOp::Add, Operand::Copy(i), step),
            span,
        );
        self.terminate(Terminator::Goto(cond_bb));
        self.switch_to(exit);
    }

    /// Methods of built-in types: `xs.push(v)`, `xs.pop()`, `r.step(n)`.
    fn builtin_method(
        &mut self,
        e: &Expr,
        object: &Expr,
        name: &str,
        args: &[Expr],
        ty: Ty,
    ) -> Operand {
        match name {
            "slice" => {
                let s = self.expr(object);
                let a = self.expr(&args[0]);
                let b = match args.get(1) {
                    Some(x) => self.expr(x),
                    None => Operand::Const(Const::Int(i64::MAX as i128, IntTy::I64)),
                };
                self.rvalue_to_temp(Rvalue::StrSlice(s, a, b), Ty::Str, e.span)
            }
            "push" => {
                let a = self.expr(object);
                for x in args {
                    let v = self.expr(x);
                    let t = self.temp(Ty::Void);
                    self.assign(Place::local(t), Rvalue::ArrayPush(a.clone(), v), e.span);
                }
                let at = self.ty_of(object);
                self.object_hook("__triggerObject", a, &at, e.span);
                Operand::Const(Const::Void)
            }
            "pop" => {
                let a = self.expr(object);
                let v = self.rvalue_to_temp(Rvalue::ArrayPop(a.clone()), ty, e.span);
                let at = self.ty_of(object);
                self.object_hook("__triggerObject", a, &at, e.span);
                v
            }
            "step" => {
                let r = self.place_of(object);
                let n = self.expr(&args[0]);
                let Ty::Range(it) = ty else {
                    return Operand::Const(Const::Void);
                };
                let ok = self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Gt, n.clone(), Operand::Const(Const::Int(0, it))),
                    Ty::Bool,
                    e.span,
                );
                self.panic_unless(ok, panics::RANGE_STEP, args[0].span);
                let parts = vec![Operand::Copy(r.field(0)), Operand::Copy(r.field(1)), n];
                self.rvalue_to_temp(Rvalue::Tuple(ty.clone(), parts), ty, e.span)
            }
            _ => unreachable!("type-checked builtin method {name}"),
        }
    }

    fn binary(&mut self, e: &Expr, op: ast::BinOp, l: &Expr, r: &Expr, ty: Ty) -> Operand {
        use ast::BinOp as B;
        if matches!(self.ty_of(l), Ty::Ref(_)) && matches!(op, B::Add | B::Sub) {
            let p = self.expr(l);
            let n = self.expr(r);
            return self.rvalue_to_temp(Rvalue::PtrOffset(p, n, op == B::Sub), ty, e.span);
        }
        // In generic code (`a == b` with `a: K`), an instance whose type is a class writing
        // `equals` / `compareTo` uses them, as the concrete code would.
        let generic_class_op = match (self.ty_of(l), op) {
            (Ty::Class(sid, _, args), B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge)
                if args.is_empty() && !self.cx.types.op_calls.contains_key(&e.id) =>
            {
                let name = if matches!(op, B::Eq | B::Ne) {
                    "equals"
                } else {
                    "compareTo"
                };
                self.cx.program.struct_def(sid).method(name)
            }
            _ => None,
        };
        if let Some(m) = self
            .cx
            .types
            .op_calls
            .get(&e.id)
            .copied()
            .or(generic_class_op)
        {
            // A user operator, or `equals` / `compareTo`.
            let rt = self.cx.sig(m).ret;
            // `compareTo` returns any integer type (`int` is `i64`): compare with its zero (#199).
            let zero_ty = match &rt {
                Ty::Int(it) => *it,
                _ => IntTy::I32,
            };
            let v = self.user_call(e, m, l, &[r], rt);
            return match op {
                B::Lt | B::Le | B::Gt | B::Ge => self.rvalue_to_temp(
                    Rvalue::Binary(bin_op(op), v, Operand::Const(Const::Int(0, zero_ty))),
                    Ty::Bool,
                    e.span,
                ),
                B::Ne => self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, v), Ty::Bool, e.span),
                _ => v,
            };
        }
        if self.cx.types.derived.get(&e.id) == Some(&pikoc_sema::typeck::Derived::Equals) {
            let t = self.ty_of(l);
            let a = self.expr(l);
            let b = self.expr(r);
            let eq = self.eq_values(a, b, &t, e.span);
            if op == B::Ne {
                return self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, eq), Ty::Bool, e.span);
            }
            return eq;
        }
        if self.cx.types.derived.get(&e.id) == Some(&pikoc_sema::typeck::Derived::Compare) {
            let t = self.ty_of(l);
            let a = self.expr(l);
            let b = self.expr(r);
            let c = self.compare_values(a, b, &t, e.span);
            return self.rvalue_to_temp(
                Rvalue::Binary(bin_op(op), c, Operand::Const(Const::Int(0, IntTy::I32))),
                Ty::Bool,
                e.span,
            );
        }
        // In generic code (`a < b` with `a: T extends Comparable<T>`) the type checker saw only
        // `T`, so it recorded neither a `compareTo` call nor a derived comparison: a struct,
        // enum, tuple, fixed array or range instance orders as its concrete code would (#421).
        if matches!(op, B::Lt | B::Le | B::Gt | B::Ge) && orders_by_value(&self.ty_of(l)) {
            let t = self.ty_of(l);
            let a = self.expr(l);
            let b = self.expr(r);
            let c = self.compare_values(a, b, &t, e.span);
            return self.rvalue_to_temp(
                Rvalue::Binary(bin_op(op), c, Operand::Const(Const::Int(0, IntTy::I32))),
                Ty::Bool,
                e.span,
            );
        }
        match op {
            ast::BinOp::And | ast::BinOp::Or => {
                let res = Place::local(self.temp(Ty::Bool));
                let lv = self.expr(l);
                let rhs_bb = self.new_block();
                let short_bb = self.new_block();
                let join = self.new_block();
                let is_and = op == ast::BinOp::And;
                let (t, f) = if is_and {
                    (rhs_bb, short_bb)
                } else {
                    (short_bb, rhs_bb)
                };
                self.terminate(Terminator::Branch {
                    cond: lv,
                    then: t,
                    else_: f,
                });
                self.switch_to(rhs_bb);
                let rv = self.expr(r);
                self.assign(res.clone(), Rvalue::Use(rv), e.span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(short_bb);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Bool(!is_and))),
                    e.span,
                );
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                Operand::Copy(res)
            }
            ast::BinOp::Nullish => self.nullish(l, r, ty, e.span),
            ast::BinOp::Eq | ast::BinOp::Ne
                if matches!(l.kind, ExprKind::Null) || matches!(r.kind, ExprKind::Null) =>
            {
                // `x == null` / `x != null`: a null check.
                let other = if matches!(l.kind, ExprKind::Null) {
                    r
                } else {
                    l
                };
                let v = self.expr(other);
                if !matches!(self.ty_of(other), Ty::Nullable(_)) {
                    // `null == null`
                    return Operand::Const(Const::Bool(op == ast::BinOp::Eq));
                }
                let n = self.rvalue_to_temp(Rvalue::IsNull(v), Ty::Bool, e.span);
                if op == ast::BinOp::Eq {
                    n
                } else {
                    self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, n), Ty::Bool, e.span)
                }
            }
            _ => {
                let mut lv = self.expr(l);
                let mut rv = self.expr(r);
                if op == ast::BinOp::Add && ty.erase() == Ty::Str {
                    // `"n = " + n`: the other side's string form.
                    let lt = self.cx.final_ty(l.id);
                    let rt = self.cx.final_ty(r.id);
                    lv = self.string_form(lv, &lt, l);
                    rv = self.string_form(rv, &rt, r);
                }
                self.rvalue_to_temp(Rvalue::Binary(bin_op(op), lv, rv), ty, e.span)
            }
        }
    }

    /// `match`: the arms are tried in order; each tests its pattern against the scrutinee,
    /// binds, checks its guard, and jumps to the next arm on failure.
    fn match_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[hir::Arm],
        switch: bool,
        ty: Ty,
        span: Span,
    ) -> Operand {
        let mut place = self.place_of(scrutinee);
        // (A guard may assign the variable: the arms after it still look at the same value.)
        let guards = arms.iter().any(|a| a.guard.is_some());
        let stable = match scrutinee.kind {
            ExprKind::Var(Var::Local(l)) => !guards || !self.hir_fn.local(l).mutable,
            ExprKind::Var(Var::Global(g)) => !guards || !self.cx.program.global(g).mutable,
            _ => false,
        };
        if place.has_index() || !stable {
            // A stable copy: arm bodies may change the array or variable it came from.
            let st = self.place_ty(&place);
            let t = Place::local(self.temp(st));
            self.assign(t.clone(), Rvalue::Use(Operand::Copy(place)), scrutinee.span);
            place = t;
        }
        let res = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let join = self.new_block();
        if self
            .match_switch(&place, arms, &res, join, switch, span)
            .is_some()
        {
            self.switch_to(join);
            return match res {
                Some(p) => Operand::Copy(p),
                None => Operand::Const(Const::Void),
            };
        }
        for arm in arms {
            let next = self.new_block();
            self.match_pattern(&arm.pat, &place, next);
            if let Some(g) = &arm.guard {
                let c = self.expr(g);
                let body = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: c,
                    then: body,
                    else_: next,
                });
                self.switch_to(body);
            }
            let v = self.expr(&arm.body);
            if let Some(r) = &res
                && self.ty(&arm.body) != Ty::Never
            {
                self.assign(r.clone(), Rvalue::Use(v), arm.body.span);
            }
            self.terminate(Terminator::Goto(join));
            self.switch_to(next);
        }
        // Exhaustiveness was checked: no value gets here (except past a switch statement).
        if switch {
            self.terminate(Terminator::Goto(join));
        } else if holds_lits(&self.ty(scrutinee)) {
            // (`xs as Dir[]` doesn't look at each element, and C may give any number.)
            self.panic_with("no arm of the `match` is for this value".to_string(), span);
            self.terminate(Terminator::Unreachable);
        } else {
            self.terminate(Terminator::Unreachable);
        }
        self.switch_to(join);
        match res {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// Branches to `fail` unless the value at `place` matches `p`; binds as it goes (a later
    /// failure leaves some bindings set, which is harmless: they're only read after a match).
    fn match_pattern(&mut self, p: &hir::Pattern, place: &Place, fail: BlockId) {
        if let Some(want) = self.cx.types.unknown_tests.get(&p.id).cloned()
            && self.place_ty(place) == Ty::Unknown
        {
            let (ok, inner) = self.unknown_narrow(Operand::Copy(place.clone()), &want, p.span);
            self.branch_unless(ok, fail);
            if want == Ty::Null {
                return;
            }
            return self.match_pattern_inner(p, &inner, fail);
        }
        if let Some(&i) = self.cx.types.union_tests.get(&p.id) {
            // On `(A | B)?`: not null, then the union inside (#2).
            if matches!(self.place_ty(place), Ty::Nullable(_)) {
                let n = self.rvalue_to_temp(
                    Rvalue::IsNull(Operand::Copy(place.clone())),
                    Ty::Bool,
                    p.span,
                );
                let some = self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, n), Ty::Bool, p.span);
                self.branch_unless(some, fail);
                return self.match_pattern(p, &place.payload(), fail);
            }
            // Which member the union holds, then the pattern on that member.
            let tag = self.rvalue_to_temp(
                Rvalue::Tag(Operand::Copy(place.clone())),
                Ty::Int(IntTy::U32),
                p.span,
            );
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    tag,
                    Operand::Const(Const::Int(i as i128, IntTy::U32)),
                ),
                Ty::Bool,
                p.span,
            );
            self.branch_unless(eq, fail);
            return self.match_pattern_inner(p, &place.variant_field(i, 0), fail);
        }
        self.match_pattern_inner(p, place, fail)
    }

    /// The fields of variant `vi` (whose tag is already known to match) against `args`.
    fn variant_fields_match(
        &mut self,
        p: &hir::Pattern,
        args: &hir::VariantPatArgs,
        place: &Place,
        vi: u32,
        fail: BlockId,
    ) {
        let subs: Vec<(&hir::Pattern, u32)> = match args {
            hir::VariantPatArgs::None => Vec::new(),
            hir::VariantPatArgs::Positional(ps) => {
                ps.iter().enumerate().map(|(i, s)| (s, i as u32)).collect()
            }
            hir::VariantPatArgs::Named(fps) => {
                let idx = &self.cx.types.pat_fields[&p.id];
                fps.iter().zip(idx).map(|(f, i)| (&f.pat, *i)).collect()
            }
        };
        for (sub, i) in subs {
            self.match_pattern(sub, &place.variant_field(vi, i), fail);
        }
    }

    /// How a `match` arm's pattern selects variants of the enum `place` holds, for
    /// [`Self::match_switch`]: `Some(None)` every variant (`_`, a binding), `Some(Some(vs))`
    /// those variants (a variant pattern, or an or-pattern of them), `None` anything else.
    fn arm_variants(&self, p: &hir::Pattern) -> Option<Option<Vec<u32>>> {
        use hir::PatKind;
        if self.cx.types.unknown_tests.contains_key(&p.id)
            || self.cx.types.union_tests.contains_key(&p.id)
        {
            return None;
        }
        match &p.kind {
            PatKind::Wild | PatKind::Bind(_) => Some(None),
            PatKind::As(_, sub) if matches!(sub.kind, PatKind::Wild) => Some(None),
            PatKind::Variant { .. } => {
                let (_, vi) = *self.cx.types.variants.get(&p.id)?;
                Some(Some(vec![vi]))
            }
            PatKind::Or(alts) => {
                let mut vs = Vec::new();
                for a in alts {
                    // (An alternative that matches everything: not a variant test.)
                    vs.append(&mut self.arm_variants(a)??);
                }
                Some(Some(vs))
            }
            _ => None,
        }
    }

    /// The part of `p` (an arm pattern [`Self::arm_variants`] accepted) for variant `vi`,
    /// matched knowing the tag is `vi`: binds, tests the variant's fields.
    fn arm_for_variant(&mut self, p: &hir::Pattern, place: &Place, vi: u32, fail: BlockId) {
        use hir::PatKind;
        match &p.kind {
            PatKind::Wild => {}
            PatKind::Bind(l) | PatKind::As(l, _) => self.bind(*l, place, p.span),
            PatKind::Variant { args, .. } => self.variant_fields_match(p, args, place, vi, fail),
            PatKind::Or(alts) => {
                // The alternatives for this variant, in order (the others can't match).
                let mine: Vec<&hir::Pattern> = alts
                    .iter()
                    .filter(|a| match self.arm_variants(a) {
                        Some(Some(vs)) => vs.contains(&vi),
                        _ => true,
                    })
                    .collect();
                let matched = self.new_block();
                for (k, alt) in mine.iter().enumerate() {
                    let next = if k + 1 == mine.len() {
                        fail
                    } else {
                        self.new_block()
                    };
                    self.arm_for_variant(alt, place, vi, next);
                    self.terminate(Terminator::Goto(matched));
                    self.switch_to(next);
                }
                self.switch_to(matched);
            }
            _ => unreachable!("arm_variants accepted it"),
        }
    }

    /// `match` on an enum as a decision tree (#53): its tag is read once and a `Switch` jumps
    /// to each variant's arms (only those that can match it, in order); each arm's body is
    /// lowered once. `None` (nothing lowered) when an arm's pattern isn't a variant, an
    /// or-pattern of variants, `_` or a binding, or a guard would be tested for several
    /// variants.
    fn match_switch(
        &mut self,
        place: &Place,
        arms: &[hir::Arm],
        res: &Option<Place>,
        join: BlockId,
        switch: bool,
        span: Span,
    ) -> Option<()> {
        let Ty::Enum(eid, _, _) = self.place_ty(place) else {
            return None;
        };
        let n = self.cx.program.enum_def(eid).variants.len() as u32;
        let sel: Vec<Option<Vec<u32>>> = arms
            .iter()
            .map(|a| self.arm_variants(&a.pat))
            .collect::<Option<_>>()?;
        // A guard is lowered once, so its arm must be for one variant.
        if arms
            .iter()
            .zip(&sel)
            .any(|(a, s)| a.guard.is_some() && !matches!(s, Some(vs) if vs.len() == 1))
        {
            return None;
        }
        // (Worth it only when it picks between variants.)
        if sel.iter().filter(|s| s.is_some()).count() < 2 {
            return None;
        }
        let tag = self.rvalue_to_temp(
            Rvalue::Tag(Operand::Copy(place.clone())),
            Ty::Int(IntTy::U32),
            span,
        );
        let bodies: Vec<BlockId> = arms.iter().map(|_| self.new_block()).collect();
        let entries: Vec<BlockId> = (0..n).map(|_| self.new_block()).collect();
        let none = self.new_block();
        self.terminate(Terminator::Switch {
            value: tag,
            cases: entries
                .iter()
                .enumerate()
                .map(|(v, b)| (v as u32, *b))
                .collect(),
            otherwise: none,
        });
        for (v, entry) in entries.iter().enumerate() {
            let v = v as u32;
            self.switch_to(*entry);
            for (i, arm) in arms.iter().enumerate() {
                if matches!(&sel[i], Some(vs) if !vs.contains(&v)) {
                    continue;
                }
                let next = self.new_block();
                self.arm_for_variant(&arm.pat, place, v, next);
                if let Some(g) = &arm.guard {
                    let c = self.expr(g);
                    self.terminate(Terminator::Branch {
                        cond: c,
                        then: bodies[i],
                        else_: next,
                    });
                } else {
                    self.terminate(Terminator::Goto(bodies[i]));
                }
                self.switch_to(next);
            }
            // Exhaustiveness was checked: no value gets here (except past a switch statement).
            self.terminate(if switch {
                Terminator::Goto(join)
            } else {
                Terminator::Unreachable
            });
        }
        self.switch_to(none);
        self.terminate(Terminator::Unreachable);
        for (arm, body) in arms.iter().zip(bodies) {
            self.switch_to(body);
            let v = self.expr(&arm.body);
            if let Some(r) = res
                && self.ty(&arm.body) != Ty::Never
            {
                self.assign(r.clone(), Rvalue::Use(v), arm.body.span);
            }
            self.terminate(Terminator::Goto(join));
        }
        Some(())
    }

    fn match_pattern_inner(&mut self, p: &hir::Pattern, place: &Place, fail: BlockId) {
        use hir::PatKind;
        let pty = self.place_ty(place);
        if p.looks_inside(&pty) {
            let n = self.rvalue_to_temp(
                Rvalue::IsNull(Operand::Copy(place.clone())),
                Ty::Bool,
                p.span,
            );
            let some = self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, n), Ty::Bool, p.span);
            self.branch_unless(some, fail);
            return self.match_pattern_inner(p, &place.payload(), fail);
        }
        match &p.kind {
            PatKind::Wild => {}
            PatKind::Bind(l) => self.bind(*l, place, p.span),
            PatKind::As(l, sub) => {
                self.bind(*l, place, p.span);
                self.match_pattern(sub, place, fail);
            }
            PatKind::Type { bind, fields, .. } => {
                let place = &self.downcast(p, place, fail);
                if let Some(l) = bind {
                    self.bind(*l, place, p.span);
                }
                if let Some(fps) = fields {
                    let idx = self.cx.types.pat_fields[&p.id].clone();
                    for (f, i) in fps.iter().zip(idx) {
                        self.match_pattern(&f.pat, &place.field(i), fail);
                    }
                }
            }
            PatKind::Or(alts) => {
                let matched = self.new_block();
                for (k, alt) in alts.iter().enumerate() {
                    let next = if k + 1 == alts.len() {
                        fail
                    } else {
                        self.new_block()
                    };
                    self.match_pattern(alt, place, next);
                    self.terminate(Terminator::Goto(matched));
                    self.switch_to(next);
                }
                self.switch_to(matched);
            }
            PatKind::Lit(hir::LitPat::Null) => {
                let n = self.rvalue_to_temp(
                    Rvalue::IsNull(Operand::Copy(place.clone())),
                    Ty::Bool,
                    p.span,
                );
                self.branch_unless(n, fail);
            }
            PatKind::Lit(l) => {
                let c = lit_const(l, &pty);
                self.compare_or_fail(mir::BinOp::Eq, place, c, fail, p.span);
            }
            PatKind::Range(lo, hi) => {
                let (lo, hi) = (lit_const(lo, &pty), lit_const(hi, &pty));
                self.compare_or_fail(mir::BinOp::Ge, place, lo, fail, p.span);
                // `0..256` on a `u8`: the end is past the type's range, so only `>=` matters.
                let past_max =
                    matches!((&hi, &pty), (Const::Int(v, _), Ty::Int(it)) if *v > it.max());
                if !past_max {
                    self.compare_or_fail(mir::BinOp::Lt, place, hi, fail, p.span);
                }
            }
            PatKind::Variant { args, .. } => {
                let (_, vi) = self.cx.types.variants[&p.id];
                let tag = self.rvalue_to_temp(
                    Rvalue::Tag(Operand::Copy(place.clone())),
                    Ty::Int(IntTy::U32),
                    p.span,
                );
                let eq = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        tag,
                        Operand::Const(Const::Int(vi as i128, IntTy::U32)),
                    ),
                    Ty::Bool,
                    p.span,
                );
                self.branch_unless(eq, fail);
                self.variant_fields_match(p, args, place, vi, fail);
            }
            PatKind::Struct { fields, .. } => {
                let place = &self.downcast(p, place, fail);
                let idx = self.cx.types.pat_fields[&p.id].clone();
                for (f, i) in fields.iter().zip(idx) {
                    self.match_pattern(&f.pat, &place.field(i), fail);
                }
            }
            PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => self.match_slice(place, &pty, prefix, *rest, suffix, fail, p.span),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_slice(
        &mut self,
        place: &Place,
        pty: &Ty,
        prefix: &[hir::Pattern],
        rest: Option<Option<hir::LocalId>>,
        suffix: &[hir::Pattern],
        fail: BlockId,
        span: Span,
    ) {
        let n = prefix.len() + suffix.len();
        match pty {
            Ty::Tuple(_) => {
                for (i, sub) in prefix.iter().chain(suffix).enumerate() {
                    self.match_pattern(sub, &place.field(i as u32), fail);
                }
            }
            Ty::Fixed(..) => {
                for (i, sub) in prefix.iter().chain(suffix).enumerate() {
                    let idx = self.const_index(i as i128, span);
                    self.match_pattern(sub, &place.index(idx), fail);
                }
            }
            _ => {
                // A growable array: check the length, then the elements.
                let len = self.rvalue_to_temp(
                    Rvalue::ArrayLen(Operand::Copy(place.clone())),
                    Ty::INT,
                    span,
                );
                let op = if rest.is_some() {
                    mir::BinOp::Ge
                } else {
                    mir::BinOp::Eq
                };
                let ok = self.rvalue_to_temp(
                    Rvalue::Binary(
                        op,
                        len.clone(),
                        Operand::Const(Const::Int(n as i128, IntTy::I64)),
                    ),
                    Ty::Bool,
                    span,
                );
                self.branch_unless(ok, fail);
                for (i, sub) in prefix.iter().enumerate() {
                    let idx = self.const_index(i as i128, span);
                    self.match_pattern(sub, &place.index(idx), fail);
                }
                // Suffix element j sits at `len - suffix.len() + j`.
                let base = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Sub,
                        len.clone(),
                        Operand::Const(Const::Int(suffix.len() as i128, IntTy::I64)),
                    ),
                    Ty::INT,
                    span,
                );
                for (j, sub) in suffix.iter().enumerate() {
                    let at = self.temp(Ty::INT);
                    self.assign(
                        Place::local(at),
                        Rvalue::Binary(
                            mir::BinOp::Add,
                            base.clone(),
                            Operand::Const(Const::Int(j as i128, IntTy::I64)),
                        ),
                        span,
                    );
                    self.match_pattern(sub, &place.index(at), fail);
                }
                if let Some(Some(l)) = rest {
                    let start = Operand::Const(Const::Int(prefix.len() as i128, IntTy::I64));
                    let dst = self.place(hir::Var::Local(l));
                    self.assign(
                        dst,
                        Rvalue::ArraySlice(Operand::Copy(place.clone()), start, base),
                        span,
                    );
                }
            }
        }
    }

    /// For a downcast pattern: checks the runtime class (failing otherwise) and returns the
    /// object in a temporary of the subclass type. Other patterns keep their place.
    fn downcast(&mut self, p: &hir::Pattern, place: &Place, fail: BlockId) -> Place {
        let Some(to) = self.cx.types.downcasts.get(&p.id) else {
            return place.clone();
        };
        let to = &self.mono(to);
        let Ty::Class(..) = to else {
            return place.clone();
        };
        let ok = self.rvalue_to_temp(
            Rvalue::InstanceOf(Operand::Copy(place.clone()), to.clone()),
            Ty::Bool,
            p.span,
        );
        self.branch_unless(ok, fail);
        let t = Place::local(self.temp(to.clone()));
        self.assign(t.clone(), Rvalue::Use(Operand::Copy(place.clone())), p.span);
        t
    }

    /// A local holding a constant index (for `Proj::Index`).
    fn const_index(&mut self, i: i128, span: Span) -> Local {
        let l = self.temp(Ty::INT);
        self.assign(
            Place::local(l),
            Rvalue::Use(Operand::Const(Const::Int(i, IntTy::I64))),
            span,
        );
        l
    }

    fn bind(&mut self, l: hir::LocalId, place: &Place, span: Span) {
        if has_value(&self.place_ty(place)) {
            let dst = self.place(hir::Var::Local(l));
            self.assign(dst, Rvalue::Use(Operand::Copy(place.clone())), span);
        }
    }

    /// Continues in a fresh block if `ok`, otherwise jumps to `fail`.
    fn branch_unless(&mut self, ok: Operand, fail: BlockId) {
        let pass = self.new_block();
        self.terminate(Terminator::Branch {
            cond: ok,
            then: pass,
            else_: fail,
        });
        self.switch_to(pass);
    }

    fn compare_or_fail(
        &mut self,
        op: mir::BinOp,
        place: &Place,
        c: Const,
        fail: BlockId,
        span: Span,
    ) {
        let ok = self.rvalue_to_temp(
            Rvalue::Binary(op, Operand::Copy(place.clone()), Operand::Const(c)),
            Ty::Bool,
            span,
        );
        self.branch_unless(ok, fail);
    }

    /// `l ?? r`: `r` only when `l` is null.
    fn nullish(&mut self, l: &Expr, r: &Expr, ty: Ty, span: Span) -> Operand {
        let lt = self.ty_of(l);
        let a = self.expr(l);
        if !matches!(lt, Ty::Nullable(_)) {
            if lt == Ty::Null {
                return self.expr(r);
            }
            return a;
        }
        let res = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let is_null = self.rvalue_to_temp(Rvalue::IsNull(a.clone()), Ty::Bool, span);
        let rhs_bb = self.new_block();
        let some_bb = self.new_block();
        let join = self.new_block();
        self.terminate(Terminator::Branch {
            cond: is_null,
            then: rhs_bb,
            else_: some_bb,
        });
        self.switch_to(some_bb);
        if let Some(res) = &res {
            let val = if matches!(ty, Ty::Nullable(_)) {
                Rvalue::Use(a)
            } else {
                Rvalue::Unwrap(a)
            };
            self.assign(res.clone(), val, span);
        }
        self.terminate(Terminator::Goto(join));
        self.switch_to(rhs_bb);
        let v = self.expr(r);
        if let Some(res) = &res
            && self.ty(r) != Ty::Never
        {
            self.assign(res.clone(), Rvalue::Use(v), span);
        }
        self.terminate(Terminator::Goto(join));
        self.switch_to(join);
        match res {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// `base?.rest`: null if `base` is, otherwise `rest` with `tmp` = the value.
    fn opt_chain(
        &mut self,
        tmp: hir::LocalId,
        base: &Expr,
        rest: &Expr,
        ty: Ty,
        span: Span,
    ) -> Operand {
        let bt = self.ty_of(base);
        let b = self.expr(base);
        let tmp_place = self.place(hir::Var::Local(tmp));
        if !matches!(bt, Ty::Nullable(_)) {
            if has_value(&bt) {
                self.assign(tmp_place, Rvalue::Use(b), span);
            }
            return self.expr(rest);
        }
        let res = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let is_null = self.rvalue_to_temp(Rvalue::IsNull(b.clone()), Ty::Bool, span);
        let null_bb = self.new_block();
        let some_bb = self.new_block();
        let join = self.new_block();
        self.terminate(Terminator::Branch {
            cond: is_null,
            then: null_bb,
            else_: some_bb,
        });
        self.switch_to(some_bb);
        self.assign(tmp_place, Rvalue::Unwrap(b), span);
        let r = self.expr(rest);
        let rt = self.ty_of(rest);
        if let Some(res) = &res
            && rt != Ty::Never
        {
            let val = if rt == ty {
                Rvalue::Use(r)
            } else {
                Rvalue::WrapSome(r, ty.clone())
            };
            self.assign(res.clone(), val, span);
        }
        self.terminate(Terminator::Goto(join));
        self.switch_to(null_bb);
        if let Some(res) = &res {
            self.assign(
                res.clone(),
                Rvalue::Use(Operand::Const(Const::Null(ty.clone()))),
                span,
            );
        }
        self.terminate(Terminator::Goto(join));
        self.switch_to(join);
        match res {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    fn if_expr(
        &mut self,
        cond: &Expr,
        then: &Expr,
        else_: Option<&Expr>,
        ty: Ty,
        span: Span,
    ) -> Operand {
        let c = self.expr(cond);
        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let join = self.new_block();
        let result = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        self.terminate(Terminator::Branch {
            cond: c,
            then: then_bb,
            else_: else_bb,
        });
        for (bb, branch) in [(then_bb, Some(then)), (else_bb, else_)] {
            self.switch_to(bb);
            match branch {
                Some(branch) => {
                    let v = self.expr(branch);
                    let bt = self.ty_of(branch);
                    if let Some(r) = result.clone()
                        && bt != Ty::Never
                    {
                        // Without `else`, the `then` value becomes `T?`.
                        let v = if else_.is_none() {
                            self.convert(v, &bt, &ty, branch.span)
                        } else {
                            v
                        };
                        self.assign(r, Rvalue::Use(v), branch.span);
                    }
                }
                None => {
                    if let Some(r) = result.clone() {
                        self.assign(
                            r,
                            Rvalue::Use(Operand::Const(Const::Null(ty.clone()))),
                            span,
                        );
                    }
                }
            }
            self.terminate(Terminator::Goto(join));
        }
        self.switch_to(join);
        match result {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// Converts a value to its string form (no-op for strings).
    fn stringify(&mut self, v: Operand, t: &Ty, span: Span) -> Operand {
        self.show_value(v, t, span, false)
    }

    /// The string form of a value; `quote`: strings and characters as literals (`"a"`, `'a'`)
    /// and compound values in the debug format, as fields in a class's default form show.
    fn show_value(&mut self, v: Operand, t: &Ty, span: Span, quote: bool) -> Operand {
        let debug = |b: &mut Self, v: Operand| {
            if !debuggable(b.cx.program, t, &mut Vec::new()) {
                return b.debug_text(v, t, span);
            }
            let spec = pikoc_sema::format::parse("?").expect("valid spec");
            b.rvalue_to_temp(Rvalue::Format(v, spec), Ty::Str, span)
        };
        if *t == Ty::Str {
            return if quote { debug(self, v) } else { v };
        }
        if let Ty::Class(..) = t {
            let f = self.cx.show_fn(t);
            let dest = Place::local(self.temp(Ty::Str));
            let next = self.new_block();
            let loc = self.loc(span);
            self.terminate(Terminator::Call {
                callee: Callee::Fn(f),
                args: vec![v],
                dest: Some(dest.clone()),
                next,
                loc,
            });
            self.switch_to(next);
            return Operand::Copy(dest);
        }
        if let Ty::Immutable(inner) | Ty::Distinct(_, _, inner) = t {
            return self.show_value(v, inner, span, quote);
        }
        // An array: its elements' string forms joined with commas, as JavaScript's `String(xs)`
        // (null ones as nothing; #379).
        // (At the top only: inside a debug or field display, `quote`, arrays keep `[1, 2]`.)
        if let Ty::Array(elem) = t
            && !quote
            && printable(elem)
        {
            let f = self.cx.core_fn("__showArray");
            let f = self.cx.instance(f, vec![(f.0, vec![(**elem).clone()])]);
            return self.call_fn_value(f, vec![v], Ty::Str, span);
        }
        // A tuple too (JavaScript's tuples are arrays).
        if let Ty::Tuple(ts) = t
            && !quote
            && ts.iter().all(printable)
        {
            let Operand::Copy(vp) = v else {
                return Operand::Const(Const::Str(String::new()));
            };
            let mut acc = Operand::Const(Const::Str(String::new()));
            for (i, m) in ts.iter().enumerate() {
                if i > 0 {
                    let comma = Operand::Const(Const::Str(",".into()));
                    acc = self.rvalue_to_temp(
                        Rvalue::Binary(mir::BinOp::Add, acc, comma),
                        Ty::Str,
                        span,
                    );
                }
                let part = Operand::Copy(vp.field(i as u32));
                let text = self.show_value(part, m, span, false);
                acc =
                    self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, text), Ty::Str, span);
            }
            return acc;
        }
        if let Ty::Union(_, ms) = t {
            // The string form of the member it holds.
            let res = Place::local(self.temp(Ty::Str));
            let tag = self.rvalue_to_temp(Rvalue::Tag(v.clone()), Ty::Int(IntTy::U32), span);
            let join = self.new_block();
            let Operand::Copy(vp) = v else {
                return Operand::Const(Const::Str(String::new()));
            };
            for (i, m) in ms.iter().enumerate() {
                let yes = self.new_block();
                let no = self.new_block();
                let eq = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        tag.clone(),
                        Operand::Const(Const::Int(i as i128, IntTy::U32)),
                    ),
                    Ty::Bool,
                    span,
                );
                self.terminate(Terminator::Branch {
                    cond: eq,
                    then: yes,
                    else_: no,
                });
                self.switch_to(yes);
                let part = Operand::Copy(vp.variant_field(i as u32, 0));
                let s = self.show_value(part, &m.erase(), span, quote);
                self.assign(res.clone(), Rvalue::Use(s), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(no);
            }
            self.terminate(Terminator::Goto(join));
            self.switch_to(join);
            return Operand::Copy(res);
        }
        if let Ty::Lits(b, _) = t {
            return self.show_value(v, b, span, quote);
        }
        if let Ty::Nullable(inner) = t {
            // "null", or the value's string form.
            let res = Place::local(self.temp(Ty::Str));
            let is_null = self.rvalue_to_temp(Rvalue::IsNull(v.clone()), Ty::Bool, span);
            let null_bb = self.new_block();
            let some_bb = self.new_block();
            let join = self.new_block();
            self.terminate(Terminator::Branch {
                cond: is_null,
                then: null_bb,
                else_: some_bb,
            });
            self.switch_to(null_bb);
            self.assign(
                res.clone(),
                Rvalue::Use(Operand::Const(Const::Str("null".into()))),
                span,
            );
            self.terminate(Terminator::Goto(join));
            self.switch_to(some_bb);
            let inner_v = self.rvalue_to_temp(Rvalue::Unwrap(v), (**inner).clone(), span);
            let s = self.show_value(inner_v, inner, span, quote);
            self.assign(res.clone(), Rvalue::Use(s), span);
            self.terminate(Terminator::Goto(join));
            self.switch_to(join);
            return Operand::Copy(res);
        }
        let plain = matches!(
            t.erase(),
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str
        );
        if quote && !debuggable(self.cx.program, t, &mut Vec::new()) {
            // No debug format (functions, interface values, pointers): just what it is.
            let text = match t.erase() {
                Ty::Fn(..) => "<function>".to_string(),
                other => format!("<{other}>"),
            };
            return Operand::Const(Const::Str(text));
        }
        if !plain || (quote && t.erase() == Ty::Char) {
            // A compound value (or a type parameter's instance without a string form): the
            // debug format.
            return debug(self, v);
        }
        self.rvalue_to_temp(Rvalue::ToStr(v), Ty::Str, span)
    }

    /// Ends the current block with a panic, continuing in a fresh (unreachable) block.
    fn panic_with(&mut self, msg: String, span: Span) {
        let loc = self.loc(span);
        self.terminate(Terminator::Panic {
            msg: Operand::Const(Const::Str(msg)),
            loc,
        });
        let next = self.new_block();
        self.switch_to(next);
    }

    /// A new object of class type `t` with its fields set to `ops`, in field order (an
    /// anonymous object, #53).
    fn new_object(&mut self, t: &Ty, ops: Vec<Operand>, span: Span) -> Operand {
        let obj = self.temp(t.clone());
        self.assign(Place::local(obj), Rvalue::New(t.clone()), span);
        for (i, v) in ops.into_iter().enumerate() {
            self.assign(Place::local(obj).field(i as u32), Rvalue::Use(v), span);
        }
        Operand::Copy(Place::local(obj))
    }

    /// A new object of core class type `t` with the given fields set (by name).
    fn core_object(&mut self, t: &Ty, fields: Vec<(&str, Operand)>, span: Span) -> Operand {
        let obj = self.temp(t.clone());
        self.assign(Place::local(obj), Rvalue::New(t.clone()), span);
        let Ty::Class(sid, _, _) = t else {
            unreachable!("core object of {t}")
        };
        for (name, v) in fields {
            let (i, _) = self
                .cx
                .program
                .struct_def(*sid)
                .field(name)
                .expect("core field");
            self.assign(Place::local(obj).field(i as u32), Rvalue::Use(v), span);
        }
        Operand::Copy(Place::local(obj))
    }

    /// An array of the operands.
    fn array_of(&mut self, elem: &Ty, items: Vec<Operand>, span: Span) -> Operand {
        self.rvalue_to_temp(
            Rvalue::ArrayNew(elem.clone(), items),
            Ty::Array(Box::new(elem.clone())),
            span,
        )
    }

    /// A `__Type` for `t`.
    fn reflected_type(&mut self, name: String, kind: &str, span: Span) -> Operand {
        let sid = self.cx.core_struct("__Type");
        let t = self.cx.program.struct_ty(sid);
        let s = |v: String| Operand::Const(Const::Str(v));
        self.core_object(&t, vec![("name", s(name)), ("kind", s(kind.into()))], span)
    }

    /// The body of a type-info function (`Synth::Info`): with the value `v` of a non-generic
    /// class type, first the subclasses' descriptions for their instances; then a new
    /// `__TypeInfo<seen>` describing `of`.
    fn info_body(
        &mut self,
        seen: &Ty,
        of: &Ty,
        file: pikoc_diag::FileId,
        v: Option<Local>,
        span: Span,
    ) -> Operand {
        let info_ty = self.cx.type_info_ty(seen);
        let res = Place::local(self.temp(info_ty.clone()));
        let done = self.new_block();
        if let Some(v) = v {
            // (Generic subclasses too, as instances: #56.)
            for sub in subclass_instances(self.cx.program, of) {
                let Ty::Class(..) = sub else { continue };
                let is = self.rvalue_to_temp(
                    Rvalue::InstanceOf(Operand::Copy(Place::local(v)), sub.clone()),
                    Ty::Bool,
                    span,
                );
                let (yes, no) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is,
                    then: yes,
                    else_: no,
                });
                self.switch_to(yes);
                let f = self.cx.synth(Synth::Info {
                    seen: seen.clone(),
                    of: sub,
                    file,
                    dynamic: true,
                });
                self.call_into(f, vec![Operand::Copy(Place::local(v))], res.clone(), span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(no);
            }
        }
        // One description per type, built when first asked for (#56; its fields are
        // readonly).
        let cache = Place {
            base: mir::Base::Global(self.cx.info_cache(seen, of, file)),
            proj: Vec::new(),
        };
        let cached =
            self.rvalue_to_temp(Rvalue::IsNull(Operand::Copy(cache.clone())), Ty::Bool, span);
        let (build, hit) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Branch {
            cond: cached,
            then: build,
            else_: hit,
        });
        self.switch_to(hit);
        self.assign(
            res.clone(),
            Rvalue::Unwrap(Operand::Copy(cache.clone())),
            span,
        );
        self.terminate(Terminator::Goto(done));
        self.switch_to(build);
        let info = self.describe(seen, of, file, span);
        self.assign(res.clone(), Rvalue::Use(info), span);
        let nullable = Ty::Nullable(Box::new(info_ty));
        self.assign(
            cache,
            Rvalue::WrapSome(Operand::Copy(res.clone()), nullable),
            span,
        );
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        Operand::Copy(res)
    }

    /// Calls `f` with `args`, storing the result in `dest`.
    fn call_into(&mut self, f: FnId, args: Vec<Operand>, dest: Place, span: Span) {
        let next = self.new_block();
        let loc = self.loc(span);
        self.terminate(Terminator::Call {
            callee: Callee::Fn(f),
            args,
            dest: Some(dest),
            next,
            loc,
        });
        self.switch_to(next);
    }

    /// The element type of `FieldInfo`'s / `MethodInfo`'s `decorators` (`__DecoratorInfo`).
    fn info_decorator_ty(&self, info: &str) -> Ty {
        match self.cx.core_field_ty(info, "decorators", &[]).1 {
            Ty::Array(e) => *e,
            other => unreachable!("an array, not {other}"),
        }
    }

    /// `__DecoratorInfo` objects for the decorators reflection keeps (an array of `dec_ty`).
    fn decorator_infos(
        &mut self,
        dec_ty: &Ty,
        decs: &[(String, Vec<String>)],
        span: Span,
    ) -> Operand {
        let s = |v: String| Operand::Const(Const::Str(v));
        let mut out = Vec::new();
        for (name, dargs) in decs.iter().cloned() {
            let items = dargs.into_iter().map(s).collect();
            let a = self.array_of(&Ty::Str, items, span);
            // (A struct: comptime `T.fields` can hold it.)
            out.push(self.rvalue_to_temp(
                Rvalue::Aggregate(dec_ty.clone(), vec![s(name), a]),
                dec_ty.clone(),
                span,
            ));
        }
        self.array_of(dec_ty, out, span)
    }

    /// A new `__TypeInfo<seen>` describing type `of` (its base class's description included).
    fn describe(&mut self, seen: &Ty, of: &Ty, file: pikoc_diag::FileId, span: Span) -> Operand {
        let s = |v: String| Operand::Const(Const::Str(v));
        let targs = std::slice::from_ref(seen);
        let (_, fields_ty) = self.cx.core_field_ty("__TypeInfo", "fields", targs);
        let (_, methods_ty) = self.cx.core_field_ty("__TypeInfo", "methods", targs);
        let (_, ifaces_ty) = self.cx.core_field_ty("__TypeInfo", "interfaces", targs);
        let (_, decs_ty) = self.cx.core_field_ty("__TypeInfo", "decorators", targs);
        let elem = |t: &Ty| match t {
            Ty::Array(e) => (**e).clone(),
            other => unreachable!("array field of {other}"),
        };
        let (field_ty, method_ty, dec_ty) = (elem(&fields_ty), elem(&methods_ty), elem(&decs_ty));
        let def = match of {
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) | Ty::Iface(sid, _, args) => {
                Some((*sid, args.clone()))
            }
            _ => None,
        };
        // Private members only in the declaring module (spec §11.3).
        let visible = |n: &str, d: &hir::StructDef| {
            !n.starts_with("__") && (!d.private.contains(n) || d.name_span.file == file)
        };
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut ifaces = Vec::new();
        let mut type_decs: Vec<(String, Vec<String>)> = Vec::new();
        let mut base = Operand::Const(Const::Null(Ty::Nullable(Box::new(
            self.cx.type_info_ty(seen),
        ))));
        if let Some((sid, args)) = def {
            let program = self.cx.program;
            let d = program.struct_def(sid);
            let owner = Ty::type_owner(sid);
            for (i, f) in d.fields.iter().enumerate() {
                if !visible(&f.name, d) {
                    continue;
                }
                let fty = f.ty.subst(owner, &args);
                let ty = self.reflected_type(fty.to_string(), kind_name(&fty), span);
                let fdecs = d
                    .member_decorators
                    .get(&f.name)
                    .cloned()
                    .unwrap_or_default();
                let decs = self.decorator_infos(&dec_ty, &fdecs, span);
                let id = Operand::Const(Const::Int(field_id(program, sid, i) as i128, IntTy::I64));
                let fo = self.core_object(
                    &field_ty,
                    vec![
                        ("name", s(f.name.clone())),
                        ("type", ty),
                        ("decorators", decs),
                        ("isReadonly", Operand::Const(Const::Bool(f.readonly))),
                        ("id", id),
                    ],
                    span,
                );
                fields.push(fo);
            }
            for (n, f) in &d.methods {
                if visible(n, d) {
                    let sig = method_signature(program, self.cx.types, *f, owner, &args);
                    let mdecs = d.member_decorators.get(n).cloned().unwrap_or_default();
                    let decs = self.decorator_infos(&dec_ty, &mdecs, span);
                    let m = self.rvalue_to_temp(
                        Rvalue::Aggregate(method_ty.clone(), vec![s(n.clone()), s(sig), decs]),
                        method_ty.clone(),
                        span,
                    );
                    methods.push(m);
                }
            }
            for i in d.implements.clone() {
                let name = program.struct_def(i).name.clone();
                ifaces.push(self.reflected_type(name, "interface", span));
            }
            type_decs = d.decorators.clone();
            if let Some(b) = d.base {
                let bt = program.struct_ty(b);
                if program.struct_def(b).generics.is_empty() {
                    let f = self.cx.synth(Synth::Info {
                        seen: seen.clone(),
                        of: bt,
                        file,
                        dynamic: false,
                    });
                    let info_ty = self.cx.type_info_ty(seen);
                    let r = Place::local(self.temp(info_ty.clone()));
                    self.call_into(f, Vec::new(), r.clone(), span);
                    base = self.rvalue_to_temp(
                        Rvalue::WrapSome(Operand::Copy(r), Ty::Nullable(Box::new(info_ty.clone()))),
                        Ty::Nullable(Box::new(info_ty)),
                        span,
                    );
                }
            }
        }
        let fields = self.array_of(&field_ty, fields, span);
        let methods = self.array_of(&method_ty, methods, span);
        let ifaces = self.array_of(&elem(&ifaces_ty), ifaces, span);
        let decorators = self.decorator_infos(&dec_ty, &type_decs, span);
        let info_ty = self.cx.type_info_ty(seen);
        self.core_object(
            &info_ty,
            vec![
                ("name", s(of.to_string())),
                ("kind", s(kind_name(of).into())),
                ("fields", fields),
                ("methods", methods),
                ("interfaces", ifaces),
                ("base", base),
                ("decorators", decorators),
            ],
            span,
        )
    }

    /// The body of a field accessor (`Synth::Get`/`Set`/`FieldShow`) for objects of type `t`:
    /// finds field `fid` among `t`'s fields and those of its subclasses (checking the runtime
    /// class for a subclass's field), checks its type and reads, writes or shows it.
    fn access_body(
        &mut self,
        t: &Ty,
        access: Access,
        obj: Local,
        fid: Local,
        value: Option<Local>,
        span: Span,
    ) {
        let program = self.cx.program;
        // (the class or struct the field is in, its index, its type, its id, a downcast)
        // (Declaring class, index, type, id, and the subclass instance to downcast to.)
        let mut cands: Vec<(StructId, usize, Ty, i64, Option<Ty>)> = Vec::new();
        let (sid, args) = match t {
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => (*sid, args.clone()),
            _ => {
                self.panic_with(format!("`{t}` has no fields"), span);
                self.terminate(Terminator::Unreachable);
                return;
            }
        };
        let owner = Ty::type_owner(sid);
        for (i, f) in program.struct_def(sid).fields.iter().enumerate() {
            cands.push((
                sid,
                i,
                f.ty.subst(owner, &args),
                field_id(program, sid, i),
                None,
            ));
        }
        if matches!(t, Ty::Class(..)) {
            // The subclasses' own fields, generic subclasses as instances (#56).
            let own = program.struct_def(sid).fields.len();
            let mut queue = subclass_instances(program, t);
            while let Some(st) = queue.pop() {
                let Ty::Class(s, _, sargs) = &st else {
                    continue;
                };
                let so = Ty::type_owner(*s);
                for (i, f) in program.struct_def(*s).fields.iter().enumerate().skip(own) {
                    let id = field_id(program, *s, i);
                    if cands.iter().all(|c| c.3 != id) {
                        let fty = f.ty.subst(so, sargs);
                        cands.push((StructId((id >> 20) as u32), i, fty, id, Some(st.clone())));
                    }
                }
                queue.extend(subclass_instances(program, &st));
            }
        }
        let is_struct = matches!(t, Ty::Struct(..));
        for (k, i, fty, id, downcast) in cands {
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    Operand::Copy(Place::local(fid)),
                    Operand::Const(Const::Int(id as i128, IntTy::I64)),
                ),
                Ty::Bool,
                span,
            );
            let (yes, no) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: eq,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            let kd = program.struct_def(k);
            let fname = kd.fields[i].name.clone();
            let place = if let Some(st) = downcast {
                let ok = self.rvalue_to_temp(
                    Rvalue::InstanceOf(Operand::Copy(Place::local(obj)), st.clone()),
                    Ty::Bool,
                    span,
                );
                let (fine, bad) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: ok,
                    then: fine,
                    else_: bad,
                });
                self.switch_to(bad);
                self.panic_with(
                    format!(
                        "reflection: the object isn't a `{}` (field `{fname}`)",
                        kd.name
                    ),
                    span,
                );
                self.terminate(Terminator::Unreachable);
                self.switch_to(fine);
                let o =
                    self.rvalue_to_temp(Rvalue::Use(Operand::Copy(Place::local(obj))), st, span);
                let Operand::Copy(p) = o else { unreachable!() };
                p
            } else {
                Place::local(obj)
            };
            let fplace = place.field(i as u32);
            match &access {
                Access::Show => {
                    let v =
                        self.rvalue_to_temp(Rvalue::Use(Operand::Copy(fplace)), fty.clone(), span);
                    let text = self.show_value(v, &fty, span, true);
                    self.terminate(Terminator::Return(Some(text)));
                }
                // Untyped (#56): the value as an `unknown`, whatever the field's type.
                Access::Get(v) if *v == Ty::Unknown => {
                    let x =
                        self.rvalue_to_temp(Rvalue::Use(Operand::Copy(fplace)), fty.clone(), span);
                    let u = self.box_unknown(x, &fty, span);
                    self.terminate(Terminator::Return(Some(u)));
                }
                Access::Get(v) | Access::Set(v)
                    if fty.erase() != v.erase()
                        && !(matches!(access, Access::Set(_)) && *v == Ty::Unknown) =>
                {
                    self.panic_with(
                        format!("reflection: field `{fname}` is `{fty}`, not `{v}`"),
                        span,
                    );
                    self.terminate(Terminator::Unreachable);
                }
                Access::Get(_) => {
                    self.terminate(Terminator::Return(Some(Operand::Copy(fplace))));
                }
                Access::Set(_) if is_struct => {
                    self.panic_with(
                        format!("reflection: `set` needs a class instance (`{t}` is a struct)"),
                        span,
                    );
                    self.terminate(Terminator::Unreachable);
                }
                Access::Set(_) if kd.fields[i].readonly => {
                    self.panic_with(format!("reflection: field `{fname}` is readonly"), span);
                    self.terminate(Terminator::Unreachable);
                }
                // Untyped (`Object.assign`, #378): what the `unknown` holds, if it's a `fty`.
                Access::Set(v) if *v == Ty::Unknown && fty.erase() != Ty::Unknown => {
                    let u = Operand::Copy(Place::local(value.expect("a value")));
                    let (ok, held) = self.unknown_narrow(u, &fty, span);
                    let (fine, bad) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: ok,
                        then: fine,
                        else_: bad,
                    });
                    self.switch_to(bad);
                    self.panic_with(
                        format!("reflection: field `{fname}` is `{fty}`; the value isn't one"),
                        span,
                    );
                    self.terminate(Terminator::Unreachable);
                    self.switch_to(fine);
                    self.assign(fplace, Rvalue::Use(Operand::Copy(held)), span);
                    self.terminate(Terminator::Return(None));
                }
                Access::Set(_) => {
                    let v = Operand::Copy(Place::local(value.expect("a value")));
                    self.assign(fplace, Rvalue::Use(v), span);
                    self.terminate(Terminator::Return(None));
                }
            }
            self.switch_to(no);
        }
        self.panic_with(format!("reflection: not a field of `{t}`"), span);
        self.terminate(Terminator::Unreachable);
    }

    /// Calls method `name` of core class `class` (not virtual, doesn't throw).
    fn core_call(
        &mut self,
        class: &str,
        name: &str,
        args: Vec<Operand>,
        ret: Ty,
        span: Span,
    ) -> Operand {
        let sid = self.cx.core_struct(class);
        let m = self
            .cx
            .program
            .struct_def(sid)
            .method(name)
            .unwrap_or_else(|| panic!("core method `{class}.{name}`"));
        let dest = has_value(&ret).then(|| Place::local(self.temp(ret.clone())));
        let next = self.new_block();
        let loc = self.loc(span);
        self.terminate(Terminator::Call {
            callee: Callee::Fn(m),
            args,
            dest: dest.clone(),
            next,
            loc,
        });
        self.switch_to(next);
        match dest {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// The body of `Synth::JsonRead(t)`: reads a `t` with reader `r` (see `__JsonReader`;
    /// nested values are read by their own functions).
    fn json_read(&mut self, r: Local, t: &Ty, span: Span) -> Operand {
        let rd = || Operand::Copy(Place::local(r));
        let s = |v: String| Operand::Const(Const::Str(v));
        let tn = s(t.to_string());
        const R: &str = "__JsonReader";
        match t {
            // Any JSON value as a tree of `unknown`s (#382).
            Ty::Unknown => {
                let f = self.cx.core_fn("__jsonReadAny");
                self.call_fn_value(f, vec![rd()], Ty::Unknown, span)
            }
            Ty::Int(it @ (IntTy::U64 | IntTy::Usize)) => {
                let v = self.core_call(R, "readU64", vec![rd(), tn], Ty::Int(IntTy::U64), span);
                if *it == IntTy::U64 {
                    v
                } else {
                    self.rvalue_to_temp(Rvalue::Cast(v, t.clone()), t.clone(), span)
                }
            }
            Ty::Int(it) => {
                let neg = s(it.min().unsigned_abs().to_string());
                let pos = s(it.max().to_string());
                let v = self.core_call(R, "readInt", vec![rd(), tn, neg, pos], Ty::INT, span);
                if *it == IntTy::I64 {
                    v
                } else {
                    self.rvalue_to_temp(Rvalue::Cast(v, t.clone()), t.clone(), span)
                }
            }
            Ty::Float(ft) => {
                let f64t = Ty::Float(pikoc_sema::ty::FloatTy::F64);
                let v = self.core_call(R, "readF64", vec![rd(), tn], f64t.clone(), span);
                if *t == f64t {
                    v
                } else {
                    let _ = ft;
                    self.rvalue_to_temp(Rvalue::Cast(v, t.clone()), t.clone(), span)
                }
            }
            Ty::Bool => self.core_call(R, "readBool", vec![rd(), tn], Ty::Bool, span),
            Ty::Str => self.core_call(R, "readString", vec![rd(), tn], Ty::Str, span),
            Ty::Char => self.core_call(R, "readChar", vec![rd(), tn], Ty::Char, span),
            Ty::Nullable(inner) => {
                let res = Place::local(self.temp(t.clone()));
                let is_null = self.core_call(R, "isNull", vec![rd()], Ty::Bool, span);
                let (null_bb, some_bb, done) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: null_bb,
                    else_: some_bb,
                });
                self.switch_to(null_bb);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Null(t.clone()))),
                    span,
                );
                self.terminate(Terminator::Goto(done));
                self.switch_to(some_bb);
                let f = self.cx.synth(Synth::JsonRead((**inner).clone()));
                let v = Place::local(self.temp((**inner).clone()));
                self.call_into(f, vec![rd()], v.clone(), span);
                self.assign(
                    res.clone(),
                    Rvalue::WrapSome(Operand::Copy(v), t.clone()),
                    span,
                );
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(res)
            }
            Ty::Array(e) => {
                let arr = self.rvalue_to_temp(
                    Rvalue::ArrayNew((**e).clone(), Vec::new()),
                    t.clone(),
                    span,
                );
                self.core_call(R, "beginArray", vec![rd(), tn], Ty::Bool, span);
                let i = self.temp(Ty::INT);
                self.assign(
                    Place::local(i),
                    Rvalue::Use(Operand::Const(Const::Int(0, IntTy::I64))),
                    span,
                );
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let more = self.core_call(R, "more", vec![rd()], Ty::Bool, span);
                self.terminate(Terminator::Branch {
                    cond: more,
                    then: body,
                    else_: done,
                });
                self.switch_to(body);
                self.core_call(
                    R,
                    "pushIndex",
                    vec![rd(), Operand::Copy(Place::local(i))],
                    Ty::Void,
                    span,
                );
                let f = self.cx.synth(Synth::JsonRead((**e).clone()));
                let v = Place::local(self.temp((**e).clone()));
                self.call_into(f, vec![rd()], v.clone(), span);
                self.core_call(R, "pop", vec![rd()], Ty::Void, span);
                let unit = self.temp(Ty::Void);
                self.assign(
                    Place::local(unit),
                    Rvalue::ArrayPush(arr.clone(), Operand::Copy(v)),
                    span,
                );
                self.assign(
                    Place::local(i),
                    Rvalue::Binary(
                        mir::BinOp::Add,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(1, IntTy::I64)),
                    ),
                    span,
                );
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                arr
            }
            // `Map<string, V>`: an object with any keys, in order.
            t if let Some((_, vt)) = self.cx.program.map_args(t) => {
                let vt = vt.clone();
                let map = self.new_map(t, span);
                let set = self.map_method(t, "set");
                self.core_call(R, "beginObject", vec![rd(), tn], Ty::Bool, span);
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let key = self.core_call(R, "nextKey", vec![rd()], Ty::Str.nullable(), span);
                let end = self.rvalue_to_temp(Rvalue::IsNull(key.clone()), Ty::Bool, span);
                self.terminate(Terminator::Branch {
                    cond: end,
                    then: done,
                    else_: body,
                });
                self.switch_to(body);
                let k = self.rvalue_to_temp(Rvalue::Unwrap(key), Ty::Str, span);
                self.core_call(R, "pushField", vec![rd(), k.clone()], Ty::Void, span);
                let f = self.cx.synth(Synth::JsonRead(vt.clone()));
                let v = Place::local(self.temp(vt));
                self.call_into(f, vec![rd()], v.clone(), span);
                self.core_call(R, "pop", vec![rd()], Ty::Void, span);
                self.call_fn_value(set, vec![map.clone(), k, Operand::Copy(v)], t.clone(), span);
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                map
            }
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                let program = self.cx.program;
                let def = program.struct_def(*sid);
                let owner = Ty::type_owner(*sid);
                let fields: Vec<(String, String, Ty)> = def
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), json_key(f), f.ty.subst(owner, args)))
                    .collect();
                // A class's fields with initializers take them when missing (#58).
                let inits = program
                    .field_initializers
                    .get(sid)
                    .filter(|_| def.is_class)
                    .cloned();
                let has_init = |i: usize| {
                    inits
                        .as_ref()
                        .is_some_and(|(_, idx)| idx.contains(&(i as u32)))
                };
                let keyed: Vec<(String, Ty)> = fields
                    .iter()
                    .map(|(_, k, t)| (k.clone(), t.clone()))
                    .collect();
                let slots = self.json_read_fields(r, tn, &keyed, &has_init, span);
                let vals: Vec<Operand> = slots
                    .iter()
                    .map(|(v, _)| Operand::Copy(Place::local(*v)))
                    .collect();
                if def.is_class {
                    let obj = self.temp(t.clone());
                    self.assign(Place::local(obj), Rvalue::New(t.clone()), span);
                    // The initializers first; then the fields the JSON has replace theirs.
                    if let Some((init, _)) = &inits {
                        let f = if args.is_empty() {
                            *init
                        } else {
                            self.cx.instance(*init, vec![(owner, args.to_vec())])
                        };
                        let unit = Place::local(self.temp(Ty::Void));
                        self.call_into(f, vec![Operand::Copy(Place::local(obj))], unit, span);
                    }
                    for (i, v) in vals.into_iter().enumerate() {
                        if has_init(i) {
                            let (set, skip) = (self.new_block(), self.new_block());
                            self.terminate(Terminator::Branch {
                                cond: Operand::Copy(Place::local(slots[i].1)),
                                then: set,
                                else_: skip,
                            });
                            self.switch_to(set);
                            self.assign(Place::local(obj).field(i as u32), Rvalue::Use(v), span);
                            self.terminate(Terminator::Goto(skip));
                            self.switch_to(skip);
                        } else {
                            self.assign(Place::local(obj).field(i as u32), Rvalue::Use(v), span);
                        }
                    }
                    Operand::Copy(Place::local(obj))
                } else {
                    self.rvalue_to_temp(Rvalue::Aggregate(t.clone(), vals), t.clone(), span)
                }
            }
            // An enum, externally tagged (#58): `"Name"` for a unit variant, `{"Name": {fields}}`
            // for one with a payload.
            Ty::Enum(eid, _, eargs) => {
                let def = self.cx.program.enum_def(*eid);
                let owner = Ty::enum_owner(*eid);
                let variants: Vec<JsonVariant> = def
                    .variants
                    .iter()
                    .map(|v| {
                        let fields = v
                            .fields
                            .iter()
                            .map(|f| (json_key(f), f.ty.subst(owner, eargs)))
                            .collect();
                        (v.name.clone(), v.fields.is_empty() && !v.has_parens, fields)
                    })
                    .collect();
                let res = Place::local(self.temp(t.clone()));
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Undef(t.clone()))),
                    span,
                );
                let done = self.new_block();
                let is_str = self.core_call(R, "peekString", vec![rd()], Ty::Bool, span);
                let (str_bb, obj_bb) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is_str,
                    then: str_bb,
                    else_: obj_bb,
                });
                // A unit variant's name.
                self.switch_to(str_bb);
                let name = self.core_call(R, "readString", vec![rd(), tn.clone()], Ty::Str, span);
                for (vi, (vname, unit, _)) in variants.iter().enumerate() {
                    if !unit {
                        continue;
                    }
                    let eq = self.rvalue_to_temp(
                        Rvalue::Binary(mir::BinOp::Eq, name.clone(), s(vname.clone())),
                        Ty::Bool,
                        span,
                    );
                    let (yes, no) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: eq,
                        then: yes,
                        else_: no,
                    });
                    self.switch_to(yes);
                    self.assign(
                        res.clone(),
                        Rvalue::Variant(*eid, vi as u32, Vec::new()),
                        span,
                    );
                    self.terminate(Terminator::Goto(done));
                    self.switch_to(no);
                }
                self.core_call(
                    R,
                    "unknownVariant",
                    vec![rd(), name, tn.clone()],
                    Ty::Void,
                    span,
                );
                self.terminate(Terminator::Goto(done));
                // `{"Name": {fields}}`.
                self.switch_to(obj_bb);
                self.core_call(R, "beginObject", vec![rd(), tn.clone()], Ty::Bool, span);
                let key = self.core_call(R, "nextKey", vec![rd()], Ty::Str.nullable(), span);
                let empty = self.rvalue_to_temp(Rvalue::IsNull(key.clone()), Ty::Bool, span);
                let (none_bb, key_bb) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: empty,
                    then: none_bb,
                    else_: key_bb,
                });
                self.switch_to(none_bb);
                self.core_call(R, "noVariant", vec![rd(), tn.clone()], Ty::Void, span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(key_bb);
                let k = self.rvalue_to_temp(Rvalue::Unwrap(key), Ty::Str, span);
                for (vi, (vname, unit, fields)) in variants.iter().enumerate() {
                    if *unit {
                        continue;
                    }
                    let eq = self.rvalue_to_temp(
                        Rvalue::Binary(mir::BinOp::Eq, k.clone(), s(vname.clone())),
                        Ty::Bool,
                        span,
                    );
                    let (yes, no) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: eq,
                        then: yes,
                        else_: no,
                    });
                    self.switch_to(yes);
                    self.core_call(R, "pushField", vec![rd(), s(vname.clone())], Ty::Void, span);
                    let vt = s(format!("{t}.{vname}"));
                    let slots = self.json_read_fields(r, vt, fields, &|_| false, span);
                    self.core_call(R, "pop", vec![rd()], Ty::Void, span);
                    let vals = slots
                        .iter()
                        .map(|(v, _)| Operand::Copy(Place::local(*v)))
                        .collect();
                    self.assign(res.clone(), Rvalue::Variant(*eid, vi as u32, vals), span);
                    // The variant is the object's only key.
                    let more = self.core_call(R, "nextKey", vec![rd()], Ty::Str.nullable(), span);
                    let end = self.rvalue_to_temp(Rvalue::IsNull(more), Ty::Bool, span);
                    let (extra, ok) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: end,
                        then: ok,
                        else_: extra,
                    });
                    self.switch_to(extra);
                    self.core_call(R, "oneKey", vec![rd(), tn.clone()], Ty::Void, span);
                    self.terminate(Terminator::Goto(done));
                    self.switch_to(ok);
                    self.terminate(Terminator::Goto(done));
                    self.switch_to(no);
                }
                self.core_call(R, "unknownVariant", vec![rd(), k, tn], Ty::Void, span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(res)
            }
            _ => {
                self.terminate(Terminator::Unreachable);
                let next = self.new_block();
                self.switch_to(next);
                Operand::Const(Const::Undef(t.clone()))
            }
        }
    }

    /// Reads a JSON object's fields into a value and a "seen" flag each (`fields`: JSON key and
    /// type), skipping unknown keys; a missing field is an error unless it's nullable (then
    /// `null`) or `optional(i)` says it has a default.
    fn json_read_fields(
        &mut self,
        r: Local,
        tn: Operand,
        fields: &[(String, Ty)],
        optional: &dyn Fn(usize) -> bool,
        span: Span,
    ) -> Vec<(Local, Local)> {
        let rd = || Operand::Copy(Place::local(r));
        let s = |v: String| Operand::Const(Const::Str(v));
        const R: &str = "__JsonReader";
        let mut slots = Vec::new();
        for (_, fty) in fields {
            let v = self.temp(fty.clone());
            let init = match fty {
                Ty::Nullable(_) => Const::Null(fty.clone()),
                _ => Const::Undef(fty.clone()),
            };
            self.assign(Place::local(v), Rvalue::Use(Operand::Const(init)), span);
            let seen = self.temp(Ty::Bool);
            self.assign(
                Place::local(seen),
                Rvalue::Use(Operand::Const(Const::Bool(false))),
                span,
            );
            slots.push((v, seen));
        }
        self.core_call(R, "beginObject", vec![rd(), tn], Ty::Bool, span);
        let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
        self.terminate(Terminator::Goto(head));
        self.switch_to(head);
        let key_ty = Ty::Str.nullable();
        let key = self.core_call(R, "nextKey", vec![rd()], key_ty, span);
        let end = self.rvalue_to_temp(Rvalue::IsNull(key.clone()), Ty::Bool, span);
        self.terminate(Terminator::Branch {
            cond: end,
            then: done,
            else_: body,
        });
        self.switch_to(body);
        let k = self.rvalue_to_temp(Rvalue::Unwrap(key), Ty::Str, span);
        for ((jkey, fty), (v, seen)) in fields.iter().zip(&slots) {
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(mir::BinOp::Eq, k.clone(), s(jkey.clone())),
                Ty::Bool,
                span,
            );
            let (yes, no) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: eq,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            self.core_call(R, "pushField", vec![rd(), s(jkey.clone())], Ty::Void, span);
            let f = self.cx.synth(Synth::JsonRead(fty.clone()));
            self.call_into(f, vec![rd()], Place::local(*v), span);
            self.core_call(R, "pop", vec![rd()], Ty::Void, span);
            self.assign(
                Place::local(*seen),
                Rvalue::Use(Operand::Const(Const::Bool(true))),
                span,
            );
            self.terminate(Terminator::Goto(head));
            self.switch_to(no);
        }
        // An unknown key.
        self.core_call(R, "skipValue", vec![rd()], Ty::Void, span);
        self.terminate(Terminator::Goto(head));
        self.switch_to(done);
        // Missing fields (a nullable one is `null`).
        for (i, ((jkey, fty), (_, seen))) in fields.iter().zip(&slots).enumerate() {
            if matches!(fty, Ty::Nullable(_)) || optional(i) {
                continue;
            }
            let (miss, fine) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch {
                cond: Operand::Copy(Place::local(*seen)),
                then: fine,
                else_: miss,
            });
            self.switch_to(miss);
            self.core_call(R, "missing", vec![rd(), s(jkey.clone())], Ty::Void, span);
            self.terminate(Terminator::Goto(fine));
            self.switch_to(fine);
        }
        slots
    }

    /// The body of `Synth::JsonWrite(t)`: writes value `v` with writer `w`.
    fn json_write(&mut self, w: Local, v: Local, t: &Ty, span: Span) {
        let wr = || Operand::Copy(Place::local(w));
        let val = || Operand::Copy(Place::local(v));
        let raw = |b: &mut Self, text: Operand| {
            b.core_call("__JsonWriter", "raw", vec![wr(), text], Ty::Void, span);
        };
        let lit = |text: &str| Operand::Const(Const::Str(text.to_string()));
        match t {
            // A tree of `unknown`s (#382).
            Ty::Unknown => {
                let f = self.cx.core_fn("__jsonWriteAny");
                self.call_fn_value(f, vec![wr(), val()], Ty::Void, span);
            }
            Ty::Int(_) | Ty::Bool => {
                let text = self.rvalue_to_temp(Rvalue::ToStr(val()), Ty::Str, span);
                raw(self, text);
            }
            Ty::Float(_) => {
                let f64t = Ty::Float(pikoc_sema::ty::FloatTy::F64);
                let x = if *t == f64t {
                    val()
                } else {
                    self.rvalue_to_temp(Rvalue::Cast(val(), f64t.clone()), f64t, span)
                };
                self.core_call("__JsonWriter", "num", vec![wr(), x], Ty::Void, span);
            }
            Ty::Str | Ty::Char => {
                let text = self.stringify(val(), t, span);
                self.core_call("__JsonWriter", "str", vec![wr(), text], Ty::Void, span);
            }
            Ty::Nullable(inner) => {
                let is_null = self.rvalue_to_temp(Rvalue::IsNull(val()), Ty::Bool, span);
                let (null_bb, some_bb, done) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: null_bb,
                    else_: some_bb,
                });
                self.switch_to(null_bb);
                raw(self, lit("null"));
                self.terminate(Terminator::Goto(done));
                self.switch_to(some_bb);
                let x = self.rvalue_to_temp(Rvalue::Unwrap(val()), (**inner).clone(), span);
                let f = self.cx.synth(Synth::JsonWrite((**inner).clone()));
                self.json_call(f, wr(), x, span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
            }
            Ty::Array(e) => {
                raw(self, lit("["));
                let n = self.rvalue_to_temp(Rvalue::ArrayLen(val()), Ty::INT, span);
                let i = self.temp(Ty::INT);
                self.assign(
                    Place::local(i),
                    Rvalue::Use(Operand::Const(Const::Int(0, IntTy::I64))),
                    span,
                );
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let more = self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Lt, Operand::Copy(Place::local(i)), n),
                    Ty::Bool,
                    span,
                );
                self.terminate(Terminator::Branch {
                    cond: more,
                    then: body,
                    else_: done,
                });
                self.switch_to(body);
                let first = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(0, IntTy::I64)),
                    ),
                    Ty::Bool,
                    span,
                );
                let (comma, go) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: first,
                    then: go,
                    else_: comma,
                });
                self.switch_to(comma);
                raw(self, lit(","));
                self.terminate(Terminator::Goto(go));
                self.switch_to(go);
                let x = self.rvalue_to_temp(
                    Rvalue::Use(Operand::Copy(Place::local(v).index(i))),
                    (**e).clone(),
                    span,
                );
                let f = self.cx.synth(Synth::JsonWrite((**e).clone()));
                self.json_call(f, wr(), x, span);
                self.assign(
                    Place::local(i),
                    Rvalue::Binary(
                        mir::BinOp::Add,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(1, IntTy::I64)),
                    ),
                    span,
                );
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                raw(self, lit("]"));
            }
            // `Map<string, V>`: an object in insertion order.
            t if let Some((kt, vt)) = self.cx.program.map_args(t) => {
                let (kt, vt) = (kt.clone(), vt.clone());
                // (Arrays: `keys()`/`values()` are iterators, #362.)
                let keys_f = self.map_method(t, "__keysArray");
                let values_f = self.map_method(t, "__valuesArray");
                let (ka, va) = (
                    Ty::Array(Box::new(kt.clone())),
                    Ty::Array(Box::new(vt.clone())),
                );
                let keys = self.temp(ka.clone());
                let values = self.temp(va.clone());
                let r = self.call_fn_value(keys_f, vec![val()], ka, span);
                self.assign(Place::local(keys), Rvalue::Use(r), span);
                let r = self.call_fn_value(values_f, vec![val()], va, span);
                self.assign(Place::local(values), Rvalue::Use(r), span);
                raw(self, lit("{"));
                let n = self.rvalue_to_temp(
                    Rvalue::ArrayLen(Operand::Copy(Place::local(keys))),
                    Ty::INT,
                    span,
                );
                let i = self.temp(Ty::INT);
                self.assign(
                    Place::local(i),
                    Rvalue::Use(Operand::Const(Const::Int(0, IntTy::I64))),
                    span,
                );
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let more = self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Lt, Operand::Copy(Place::local(i)), n),
                    Ty::Bool,
                    span,
                );
                self.terminate(Terminator::Branch {
                    cond: more,
                    then: body,
                    else_: done,
                });
                self.switch_to(body);
                let first = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(0, IntTy::I64)),
                    ),
                    Ty::Bool,
                    span,
                );
                let (comma, go) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: first,
                    then: go,
                    else_: comma,
                });
                self.switch_to(comma);
                raw(self, lit(","));
                self.terminate(Terminator::Goto(go));
                self.switch_to(go);
                let k = self.rvalue_to_temp(
                    Rvalue::Use(Operand::Copy(Place::local(keys).index(i))),
                    kt,
                    span,
                );
                self.core_call("__JsonWriter", "str", vec![wr(), k], Ty::Void, span);
                raw(self, lit(":"));
                let x = self.rvalue_to_temp(
                    Rvalue::Use(Operand::Copy(Place::local(values).index(i))),
                    vt.clone(),
                    span,
                );
                let f = self.cx.synth(Synth::JsonWrite(vt));
                self.json_call(f, wr(), x, span);
                self.assign(
                    Place::local(i),
                    Rvalue::Binary(
                        mir::BinOp::Add,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(1, IntTy::I64)),
                    ),
                    span,
                );
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                raw(self, lit("}"));
            }
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                let def = self.cx.program.struct_def(*sid);
                let owner = Ty::type_owner(*sid);
                let fields: Vec<(String, Ty)> = def
                    .fields
                    .iter()
                    .map(|f| (json_key(f), f.ty.subst(owner, args)))
                    .collect();
                // (Objects of classes can form cycles: the writer counts how deep they nest.)
                let class = matches!(t, Ty::Class(..));
                if class {
                    self.core_call("__JsonWriter", "__enter", vec![wr()], Ty::Void, span);
                }
                for (i, (key, fty)) in fields.iter().enumerate() {
                    let sep = if i == 0 { "{" } else { "," };
                    raw(self, lit(&format!("{sep}{}:", json_quote(key))));
                    let x = self.rvalue_to_temp(
                        Rvalue::Use(Operand::Copy(Place::local(v).field(i as u32))),
                        fty.clone(),
                        span,
                    );
                    let f = self.cx.synth(Synth::JsonWrite(fty.clone()));
                    self.json_call(f, wr(), x, span);
                }
                raw(self, lit(if fields.is_empty() { "{}" } else { "}" }));
                if class {
                    self.core_call("__JsonWriter", "__leave", vec![wr()], Ty::Void, span);
                }
            }
            // An enum, externally tagged (#58).
            Ty::Enum(eid, _, eargs) => {
                let def = self.cx.program.enum_def(*eid);
                let owner = Ty::enum_owner(*eid);
                let variants: Vec<JsonVariant> = def
                    .variants
                    .iter()
                    .map(|v| {
                        let fields = v
                            .fields
                            .iter()
                            .map(|f| (json_key(f), f.ty.subst(owner, eargs)))
                            .collect();
                        (v.name.clone(), v.fields.is_empty() && !v.has_parens, fields)
                    })
                    .collect();
                let tag = self.rvalue_to_temp(Rvalue::Tag(val()), Ty::Int(IntTy::U32), span);
                let done = self.new_block();
                for (vi, (vname, unit, fields)) in variants.iter().enumerate() {
                    let eq = self.rvalue_to_temp(
                        Rvalue::Binary(
                            mir::BinOp::Eq,
                            tag.clone(),
                            Operand::Const(Const::Int(vi as i128, IntTy::U32)),
                        ),
                        Ty::Bool,
                        span,
                    );
                    let (yes, no) = (self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: eq,
                        then: yes,
                        else_: no,
                    });
                    self.switch_to(yes);
                    if *unit {
                        raw(self, lit(&json_quote(vname)));
                    } else {
                        raw(self, lit(&format!("{{{}:", json_quote(vname))));
                        for (i, (key, fty)) in fields.iter().enumerate() {
                            let sep = if i == 0 { "{" } else { "," };
                            raw(self, lit(&format!("{sep}{}:", json_quote(key))));
                            let place = Place::local(v).variant_field(vi as u32, i as u32);
                            let x = self.rvalue_to_temp(
                                Rvalue::Use(Operand::Copy(place)),
                                fty.clone(),
                                span,
                            );
                            let f = self.cx.synth(Synth::JsonWrite(fty.clone()));
                            self.json_call(f, wr(), x, span);
                        }
                        raw(self, lit(if fields.is_empty() { "{}}" } else { "}}" }));
                    }
                    self.terminate(Terminator::Goto(done));
                    self.switch_to(no);
                }
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
            }
            _ => {}
        }
    }

    /// Calls JSON writer function `f` for value `x`.
    fn json_call(&mut self, f: FnId, w: Operand, x: Operand, span: Span) {
        let next = self.new_block();
        let loc = self.loc(span);
        self.terminate(Terminator::Call {
            callee: Callee::Fn(f),
            args: vec![w, x],
            dest: None,
            next,
            loc,
        });
        self.switch_to(next);
    }

    /// The body of class type `t`'s show function, `this` its parameter. A class without
    /// `toString` first passes an instance of a (non-generic) subclass on to the subclass's
    /// show function; then it's `Name (field = value, …)`, or `Name (…)` for an object that's
    /// already being shown further up (a cycle).
    fn show_body(&mut self, this: Local, t: &Ty, span: Span) -> Operand {
        let Ty::Class(sid, name, args) = t else {
            unreachable!("show body of {t}")
        };
        let obj = || Operand::Copy(Place::local(this));
        if let Some(m) = self.cx.to_string_method(*sid) {
            let def = self.cx.program.struct_def(*sid);
            let callee = match def.virtual_slot("toString") {
                Some(slot) => Callee::Virtual { slot, decl: m },
                None => Callee::Fn(self.method_of(m, t)),
            };
            // Defaulted parameters: not given (the callee computes them).
            let params = self.cx.sig(m).params;
            let mut call_args = vec![obj()];
            for p in &params {
                let pt = self.mono(&p.subst(Ty::type_owner(*sid), args));
                call_args.push(Operand::Const(Const::Undef(pt)));
            }
            call_args.extend(params.iter().map(|_| Operand::Const(Const::Bool(false))));
            let dest = Place::local(self.temp(Ty::Str));
            let next = self.new_block();
            let loc = self.loc(span);
            self.terminate(Terminator::Call {
                callee,
                args: call_args,
                dest: Some(dest.clone()),
                next,
                loc,
            });
            self.switch_to(next);
            return Operand::Copy(dest);
        }
        let res = Place::local(self.temp(Ty::Str));
        let done = self.new_block();
        {
            // (Generic subclasses too, as instances: #56.)
            let subs = subclass_instances(self.cx.program, t);
            for st in subs {
                let Ty::Class(..) = st else { continue };
                let is = self.rvalue_to_temp(Rvalue::InstanceOf(obj(), st.clone()), Ty::Bool, span);
                let (yes, no) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is,
                    then: yes,
                    else_: no,
                });
                self.switch_to(yes);
                let sub = self.rvalue_to_temp(Rvalue::Use(obj()), st.clone(), span);
                let text = self.show_value(sub, &st, span, false);
                self.assign(res.clone(), Rvalue::Use(text), span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(no);
            }
        }
        let entered = self.rvalue_to_temp(Rvalue::ShowEnter(obj()), Ty::Bool, span);
        let (fresh, cycle) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Branch {
            cond: entered,
            then: fresh,
            else_: cycle,
        });
        self.switch_to(cycle);
        self.assign(
            res.clone(),
            Rvalue::Use(Operand::Const(Const::Str(format!("{name} (…)")))),
            span,
        );
        self.terminate(Terminator::Goto(done));
        self.switch_to(fresh);
        let owner = Ty::type_owner(*sid);
        let fields: Vec<(String, Ty)> = self
            .cx
            .program
            .struct_def(*sid)
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.subst(owner, args)))
            .collect();
        let mut acc = Operand::Const(Const::Str(format!("{name} (")));
        let mut first = true;
        for (i, (fname, fty)) in fields.iter().enumerate() {
            if !has_value(fty) {
                continue;
            }
            let sep = if first { "" } else { ", " };
            first = false;
            let label = Operand::Const(Const::Str(format!("{sep}{fname} = ")));
            acc = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, label), Ty::Str, span);
            let fv = self.rvalue_to_temp(
                Rvalue::Use(Operand::Copy(Place::local(this).field(i as u32))),
                fty.clone(),
                span,
            );
            let text = self.show_value(fv, fty, span, true);
            acc = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, text), Ty::Str, span);
        }
        let close = Operand::Const(Const::Str(")".into()));
        acc = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, close), Ty::Str, span);
        self.assign(res.clone(), Rvalue::Use(acc), span);
        self.rvalue_to_temp(Rvalue::ShowLeave(obj()), Ty::Void, span);
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        Operand::Copy(res)
    }

    /// The debug text of `v`: built in MIR when `t` has classes in it (`Synth::Debug`, #11),
    /// else the backends' `{:?}`.
    fn debug_text(&mut self, v: Operand, t: &Ty, span: Span) -> Operand {
        // No debug form of their own (a function, a reference, an interface value): what they are, as the plain string form
        // says it (#213: a class with a closure field panicked in the backend's `{:?}`, which has no case for them).
        match t.erase() {
            Ty::Fn(..) => return Operand::Const(Const::Str("<function>".to_string())),
            other @ (Ty::Ref(_) | Ty::Iface(..)) => {
                return Operand::Const(Const::Str(format!("<{other}>")));
            }
            _ => {}
        }
        if !self.cx.debug_in_mir(t) {
            let spec = pikoc_sema::format::parse("?").expect("valid spec");
            return self.rvalue_to_temp(Rvalue::Format(v, spec), Ty::Str, span);
        }
        let f = self.cx.synth(Synth::Debug(t.clone()));
        let dest = Place::local(self.temp(Ty::Str));
        let next = self.new_block();
        let loc = self.loc(span);
        self.terminate(Terminator::Call {
            callee: Callee::Fn(f),
            args: vec![v],
            dest: Some(dest.clone()),
            next,
            loc,
        });
        self.switch_to(next);
        Operand::Copy(dest)
    }

    /// `acc + piece`, as a new string temporary.
    fn concat_str(&mut self, acc: Operand, piece: Operand, span: Span) -> Operand {
        self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, piece), Ty::Str, span)
    }

    /// The body of `Synth::Debug(t)`, `this` its parameter.
    fn debug_body(&mut self, this: Local, t: &Ty, span: Span) -> Operand {
        let val = || Operand::Copy(Place::local(this));
        let lit = |s: &str| Operand::Const(Const::Str(s.to_string()));
        match t {
            Ty::Class(sid, name, args) => {
                // A library class whose string form leaves something out (`Date`: the
                // milliseconds) or that has none has its own debug form.
                if let Some(m) = self.cx.program.struct_def(*sid).method("__debug") {
                    let m = self.method_of(m, t);
                    return self.call_fn_value(m, vec![val()], Ty::Str, span);
                }
                // Its own string form, if it has one (`Map`, `Set`, user classes).
                if self.cx.to_string_method(*sid).is_some() {
                    return self.show_value(val(), t, span, false);
                }
                let res = Place::local(self.temp(Ty::Str));
                let done = self.new_block();
                let entered = self.rvalue_to_temp(Rvalue::ShowEnter(val()), Ty::Bool, span);
                let (fresh, cycle) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: entered,
                    then: fresh,
                    else_: cycle,
                });
                self.switch_to(cycle);
                self.assign(
                    res.clone(),
                    Rvalue::Use(lit(&format!("{name} {{ … }}"))),
                    span,
                );
                self.terminate(Terminator::Goto(done));
                self.switch_to(fresh);
                let owner = Ty::type_owner(*sid);
                let fields: Vec<(String, Ty)> = self
                    .cx
                    .program
                    .struct_def(*sid)
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.subst(owner, args)))
                    .collect();
                let text = self.fields_debug(name, Place::local(this), &fields, span);
                self.assign(res.clone(), Rvalue::Use(text), span);
                self.rvalue_to_temp(Rvalue::ShowLeave(val()), Ty::Void, span);
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(res)
            }
            Ty::Struct(sid, name, args) => {
                let owner = Ty::type_owner(*sid);
                let fields: Vec<(String, Ty)> = self
                    .cx
                    .program
                    .struct_def(*sid)
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.subst(owner, args)))
                    .collect();
                self.fields_debug(name, Place::local(this), &fields, span)
            }
            Ty::Nullable(inner) => {
                let res = Place::local(self.temp(Ty::Str));
                let is_null = self.rvalue_to_temp(Rvalue::IsNull(val()), Ty::Bool, span);
                let (null_bb, some_bb, join) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: null_bb,
                    else_: some_bb,
                });
                self.switch_to(null_bb);
                self.assign(res.clone(), Rvalue::Use(lit("null")), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(some_bb);
                let inner_v = self.rvalue_to_temp(Rvalue::Unwrap(val()), (**inner).clone(), span);
                let text = self.debug_text(inner_v, inner, span);
                self.assign(res.clone(), Rvalue::Use(text), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                Operand::Copy(res)
            }
            Ty::Tuple(ts) => {
                let mut acc = lit("[");
                for (k, et) in ts.iter().enumerate() {
                    if k > 0 {
                        acc = self.concat_str(acc, lit(", "), span);
                    }
                    let x = self.rvalue_to_temp(
                        Rvalue::Use(Operand::Copy(Place::local(this).field(k as u32))),
                        et.clone(),
                        span,
                    );
                    let text = self.debug_text(x, et, span);
                    acc = self.concat_str(acc, text, span);
                }
                self.concat_str(acc, lit("]"), span)
            }
            Ty::Array(e) | Ty::Fixed(e, _) => {
                let res = Place::local(self.temp(Ty::Str));
                self.assign(res.clone(), Rvalue::Use(lit("[")), span);
                let n = match t {
                    Ty::Fixed(_, n) => Operand::Const(Const::Int(*n as i128, IntTy::I64)),
                    _ => self.rvalue_to_temp(Rvalue::ArrayLen(val()), Ty::INT, span),
                };
                let i = self.temp(Ty::INT);
                self.assign(
                    Place::local(i),
                    Rvalue::Use(Operand::Const(Const::Int(0, IntTy::I64))),
                    span,
                );
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let more = self.rvalue_to_temp(
                    Rvalue::Binary(mir::BinOp::Lt, Operand::Copy(Place::local(i)), n),
                    Ty::Bool,
                    span,
                );
                self.terminate(Terminator::Branch {
                    cond: more,
                    then: body,
                    else_: done,
                });
                self.switch_to(body);
                let first = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Eq,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(0, IntTy::I64)),
                    ),
                    Ty::Bool,
                    span,
                );
                let (comma, go) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: first,
                    then: go,
                    else_: comma,
                });
                self.switch_to(comma);
                let with = self.concat_str(Operand::Copy(res.clone()), lit(", "), span);
                self.assign(res.clone(), Rvalue::Use(with), span);
                self.terminate(Terminator::Goto(go));
                self.switch_to(go);
                let x = self.rvalue_to_temp(
                    Rvalue::Use(Operand::Copy(Place::local(this).index(i))),
                    (**e).clone(),
                    span,
                );
                let text = self.debug_text(x, e, span);
                let with = self.concat_str(Operand::Copy(res.clone()), text, span);
                self.assign(res.clone(), Rvalue::Use(with), span);
                self.assign(
                    Place::local(i),
                    Rvalue::Binary(
                        mir::BinOp::Add,
                        Operand::Copy(Place::local(i)),
                        Operand::Const(Const::Int(1, IntTy::I64)),
                    ),
                    span,
                );
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
                self.concat_str(Operand::Copy(res), lit("]"), span)
            }
            Ty::Immutable(inner) | Ty::Distinct(_, _, inner) => {
                let inner = (**inner).clone();
                let x = self.rvalue_to_temp(Rvalue::Use(val()), inner.clone(), span);
                self.debug_text(x, &inner, span)
            }
            // (An enum or a union with such a part: what it is, as for that itself.)
            _ if !debuggable(self.cx.program, t, &mut Vec::new()) => lit(&format!("<{t}>")),
            _ => {
                let spec = pikoc_sema::format::parse("?").expect("valid spec");
                self.rvalue_to_temp(Rvalue::Format(val(), spec), Ty::Str, span)
            }
        }
    }

    /// Whether `a` and `b` are the same for a test (`Synth::Same`).
    fn same(&mut self, a: Operand, b: Operand, t: &Ty, span: Span) -> Operand {
        match t.erase() {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Str => {
                self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, span)
            }
            Ty::Fn(..) => self.identical_values(a, b, t, span),
            Ty::Iface(..) => {
                let a = self.box_unknown(a, t, span);
                let b = self.box_unknown(b, t, span);
                self.same(a, b, &Ty::Unknown, span)
            }
            t => {
                let f = self.cx.synth(Synth::Same(t));
                self.call_fn_value(f, vec![a, b], Ty::Bool, span)
            }
        }
    }

    /// Goes on if `ok`, else to `no`.
    fn go_on_if(&mut self, ok: Operand, no: BlockId) {
        let yes = self.new_block();
        self.terminate(Terminator::Branch {
            cond: ok,
            then: yes,
            else_: no,
        });
        self.switch_to(yes);
    }

    /// The body of `Synth::Same(t)` for its parameters `a` and `b`.
    fn same_body(&mut self, a: Local, b: Local, t: &Ty, span: Span) {
        let no = self.new_block();
        let ret = |v: bool| Terminator::Return(Some(Operand::Const(Const::Bool(v))));
        let (pa, pb) = (Place::local(a), Place::local(b));
        let read = |p: &Place| Operand::Copy(p.clone());
        let int = |n: i128| Operand::Const(Const::Int(n, IntTy::I64));
        match t {
            Ty::Float(_) => {
                let f64t = Ty::Float(pikoc_sema::FloatTy::F64);
                let x = self.convert(read(&pa), t, &f64t, span);
                let y = self.convert(read(&pb), t, &f64t, span);
                let f = self.cx.core_fn("__sameNumber");
                let ok = self.call_fn_value(f, vec![x, y], Ty::Bool, span);
                self.go_on_if(ok, no);
            }
            Ty::Class(sid, _, args) => self.same_objects(a, b, t, *sid, args, no, span),
            Ty::Struct(sid, _, args) => {
                let fields = self.same_fields(*sid, args, 0);
                self.fields_same(&pa, &pb, &fields, no, span);
            }
            Ty::Tuple(ts) => {
                let fields: Vec<(u32, Ty)> = (0..).zip(ts.iter().cloned()).collect();
                self.fields_same(&pa, &pb, &fields, no, span);
            }
            Ty::Nullable(inner) => {
                let na = self.rvalue_to_temp(Rvalue::IsNull(read(&pa)), Ty::Bool, span);
                let nb = self.rvalue_to_temp(Rvalue::IsNull(read(&pb)), Ty::Bool, span);
                let both = Rvalue::Binary(mir::BinOp::Eq, na.clone(), nb);
                let both = self.rvalue_to_temp(both, Ty::Bool, span);
                self.go_on_if(both, no);
                let null = self.new_block();
                let some = self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, na), Ty::Bool, span);
                self.go_on_if(some, null);
                let x = self.rvalue_to_temp(Rvalue::Unwrap(read(&pa)), (**inner).clone(), span);
                let y = self.rvalue_to_temp(Rvalue::Unwrap(read(&pb)), (**inner).clone(), span);
                let ok = self.same(x, y, inner, span);
                self.go_on_if(ok, no);
                self.terminate(Terminator::Goto(null));
                self.switch_to(null);
            }
            Ty::Array(e) | Ty::Fixed(e, _) => {
                let n = match t {
                    Ty::Fixed(_, n) => int(*n as i128),
                    _ => {
                        let n = self.rvalue_to_temp(Rvalue::ArrayLen(read(&pa)), Ty::INT, span);
                        let m = self.rvalue_to_temp(Rvalue::ArrayLen(read(&pb)), Ty::INT, span);
                        let eq = Rvalue::Binary(mir::BinOp::Eq, n.clone(), m);
                        let eq = self.rvalue_to_temp(eq, Ty::Bool, span);
                        self.go_on_if(eq, no);
                        n
                    }
                };
                let i = self.temp(Ty::INT);
                self.assign(Place::local(i), Rvalue::Use(int(0)), span);
                let (head, done) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(head));
                self.switch_to(head);
                let more = Rvalue::Binary(mir::BinOp::Lt, Operand::Copy(Place::local(i)), n);
                let more = self.rvalue_to_temp(more, Ty::Bool, span);
                self.go_on_if(more, done);
                let x = Rvalue::Use(Operand::Copy(pa.index(i)));
                let x = self.rvalue_to_temp(x, (**e).clone(), span);
                let y = Rvalue::Use(Operand::Copy(pb.index(i)));
                let y = self.rvalue_to_temp(y, (**e).clone(), span);
                let ok = self.same(x, y, e, span);
                self.go_on_if(ok, no);
                let next = Rvalue::Binary(mir::BinOp::Add, Operand::Copy(Place::local(i)), int(1));
                self.assign(Place::local(i), next, span);
                self.terminate(Terminator::Goto(head));
                self.switch_to(done);
            }
            Ty::Enum(eid, _, args) => {
                let u32t = Ty::Int(IntTy::U32);
                let ta = self.rvalue_to_temp(Rvalue::Tag(read(&pa)), u32t.clone(), span);
                let tb = self.rvalue_to_temp(Rvalue::Tag(read(&pb)), u32t, span);
                let eq = Rvalue::Binary(mir::BinOp::Eq, ta.clone(), tb);
                let eq = self.rvalue_to_temp(eq, Ty::Bool, span);
                self.go_on_if(eq, no);
                let owner = Ty::enum_owner(*eid);
                let variants: Vec<Vec<Ty>> = (self.cx.program.enum_def(*eid).variants.iter())
                    .map(|v| v.fields.iter().map(|f| f.ty.subst(owner, args)).collect())
                    .collect();
                for (vi, fields) in variants.iter().enumerate() {
                    if fields.is_empty() {
                        continue;
                    }
                    let k = Operand::Const(Const::Int(vi as i128, IntTy::U32));
                    let is = Rvalue::Binary(mir::BinOp::Eq, ta.clone(), k);
                    let is = self.rvalue_to_temp(is, Ty::Bool, span);
                    let other = self.new_block();
                    self.go_on_if(is, other);
                    for (i, ft) in fields.iter().enumerate() {
                        let x = read(&pa.variant_field(vi as u32, i as u32));
                        let y = read(&pb.variant_field(vi as u32, i as u32));
                        let ok = self.same(x, y, ft, span);
                        self.go_on_if(ok, no);
                    }
                    self.terminate(ret(true));
                    self.switch_to(other);
                }
            }
            Ty::Unknown => self.same_unknown(a, b, no, span),
            Ty::Iface(..) | Ty::Fn(..) => {
                let ok = self.same(read(&pa), read(&pb), t, span);
                self.go_on_if(ok, no);
            }
            t if !has_value(t) => {}
            // (A range, a reference: as their text says.)
            t => {
                let x = self.debug_text(read(&pa), t, span);
                let y = self.debug_text(read(&pb), t, span);
                let ok = self.same(x, y, &Ty::Str, span);
                self.go_on_if(ok, no);
            }
        }
        self.terminate(ret(true));
        self.switch_to(no);
        self.terminate(ret(false));
    }

    /// The fields of `sid<args>` from index `from` that `__same` looks at (`__` names are the
    /// library's internals: an error's captured addresses, say).
    fn same_fields(&self, sid: StructId, args: &[Ty], from: usize) -> Vec<(u32, Ty)> {
        let owner = Ty::type_owner(sid);
        (self.cx.program.struct_def(sid).fields.iter().enumerate())
            .skip(from)
            .map(|(i, f)| (i as u32, f.name.as_str(), f.ty.subst(owner, args)))
            .filter(|(_, n, t)| has_value(t) && !n.starts_with("__"))
            .map(|(i, _, t)| (i, t))
            .collect()
    }

    fn fields_same(&mut self, a: &Place, b: &Place, fields: &[(u32, Ty)], no: BlockId, span: Span) {
        for (i, t) in fields {
            let x = self.rvalue_to_temp(Rvalue::Use(Operand::Copy(a.field(*i))), t.clone(), span);
            let y = self.rvalue_to_temp(Rvalue::Use(Operand::Copy(b.field(*i))), t.clone(), span);
            let ok = self.same(x, y, t, span);
            self.go_on_if(ok, no);
        }
    }

    /// `same_body` for objects: the same one, or two of the same class with the same fields. A
    /// library class has a say: its `__sameAs`, else its text. (Its subclasses' own fields count.)
    #[allow(clippy::too_many_arguments)]
    fn same_objects(
        &mut self,
        a: Local,
        b: Local,
        t: &Ty,
        sid: StructId,
        args: &[Ty],
        no: BlockId,
        span: Span,
    ) {
        let ret = |v: bool| Terminator::Return(Some(Operand::Const(Const::Bool(v))));
        let (oa, ob) = (
            || Operand::Copy(Place::local(a)),
            || Operand::Copy(Place::local(b)),
        );
        let same = self.identical_values(oa(), ob(), t, span);
        let differ = self.new_block();
        let one = self.new_block();
        self.terminate(Terminator::Branch {
            cond: same,
            then: one,
            else_: differ,
        });
        self.switch_to(one);
        self.terminate(ret(true));
        self.switch_to(differ);
        // Objects of a subclass: as that.
        for st in subclass_instances(self.cx.program, t) {
            let ia = self.rvalue_to_temp(Rvalue::InstanceOf(oa(), st.clone()), Ty::Bool, span);
            let ib = self.rvalue_to_temp(Rvalue::InstanceOf(ob(), st.clone()), Ty::Bool, span);
            let eq = Rvalue::Binary(mir::BinOp::Eq, ia.clone(), ib);
            let eq = self.rvalue_to_temp(eq, Ty::Bool, span);
            self.go_on_if(eq, no);
            let other = self.new_block();
            self.go_on_if(ia, other);
            let x = self.rvalue_to_temp(Rvalue::Use(oa()), st.clone(), span);
            let y = self.rvalue_to_temp(Rvalue::Use(ob()), st.clone(), span);
            let r = self.same(x, y, &st, span);
            self.terminate(Terminator::Return(Some(r)));
            self.switch_to(other);
        }
        // Being compared further up (a cycle): the same if it's with the same object.
        let (ia, ib) = (self.ref_id(oa(), span), self.ref_id(ob(), span));
        let enter = self.cx.core_fn("__sameEnter");
        let seen = self.call_fn_value(enter, vec![ia, ib], Ty::INT, span);
        let zero = Operand::Const(Const::Int(0, IntTy::I64));
        let fresh = Rvalue::Binary(mir::BinOp::Eq, seen.clone(), zero.clone());
        let fresh = self.rvalue_to_temp(fresh, Ty::Bool, span);
        let cycle = self.new_block();
        self.go_on_if(fresh, cycle);
        let go = self.cur;
        self.switch_to(cycle);
        let ok = Rvalue::Binary(mir::BinOp::Gt, seen, zero);
        let ok = self.rvalue_to_temp(ok, Ty::Bool, span);
        self.terminate(Terminator::Return(Some(ok)));
        self.switch_to(go);
        let leave = self.new_block();
        let p = self.cx.program;
        let library = |s: StructId| {
            let f = p.struct_def(s).name_span.file;
            p.prelude_files.contains(&f) || p.std_files.contains(&f)
        };
        let mut from = 0;
        let mut at = Some(sid);
        while let Some(s) = at {
            let def = p.struct_def(s);
            at = def.base;
            if !library(s) {
                continue;
            }
            let lt = Ty::Class(
                s,
                def.name.as_str().into(),
                self.cx.program.owner_args(t, s).into(),
            );
            let hook = def.method("__sameAs");
            if hook.is_none()
                && def.method("__debug").is_none()
                && self.cx.to_string_method(s).is_none()
            {
                break;
            }
            from = def.fields.len();
            let x = self.rvalue_to_temp(Rvalue::Use(oa()), lt.clone(), span);
            let y = self.rvalue_to_temp(Rvalue::Use(ob()), lt.clone(), span);
            let ok = match hook {
                Some(m) => {
                    let m = self.method_of(m, &lt);
                    self.call_fn_value(m, vec![x, y], Ty::Bool, span)
                }
                None => {
                    let x = self.debug_text(x, &lt, span);
                    let y = self.debug_text(y, &lt, span);
                    self.same(x, y, &Ty::Str, span)
                }
            };
            self.go_on_if(ok, leave);
            break;
        }
        let fields = self.same_fields(sid, args, from);
        self.fields_same(&Place::local(a), &Place::local(b), &fields, leave, span);
        let exit = self.cx.core_fn("__sameLeave");
        self.call_fn_value(exit, Vec::new(), Ty::Void, span);
        let yes = self.new_block();
        self.terminate(Terminator::Goto(yes));
        self.switch_to(leave);
        self.call_fn_value(exit, Vec::new(), Ty::Void, span);
        self.terminate(Terminator::Goto(no));
        self.switch_to(yes);
    }

    /// `same_body` for `unknown`s: of the same type (by their tags), with the same value.
    fn same_unknown(&mut self, a: Local, b: Local, no: BlockId, span: Span) {
        let p = self.cx.program;
        let u32t = Ty::Int(IntTy::U32);
        let (ua, ub) = (
            || Operand::Copy(Place::local(a)),
            || Operand::Copy(Place::local(b)),
        );
        let ta = self.rvalue_to_temp(Rvalue::UnknownTag(ua()), u32t.clone(), span);
        let tb = self.rvalue_to_temp(Rvalue::UnknownTag(ub()), u32t, span);
        let eq = Rvalue::Binary(mir::BinOp::Eq, ta.clone(), tb);
        let eq = self.rvalue_to_temp(eq, Ty::Bool, span);
        self.go_on_if(eq, no);
        // (Tag 1: an object of a class that isn't generic, looked at as its topmost one.)
        let mut cands: Vec<(u32, Ty)> = (0..p.structs.len())
            .map(|i| StructId(i as u32))
            .filter(|s| {
                let d = p.struct_def(*s);
                d.is_class && !d.is_interface && d.generics.is_empty() && d.base.is_none()
            })
            .map(|s| (1, p.struct_ty(s)))
            .collect();
        for x in self.cx.unknown_tags.clone() {
            let k = self.cx.unknown_tag(&x);
            cands.push((k, x));
        }
        for (k, held) in cands {
            let k = Operand::Const(Const::Int(k as i128, IntTy::U32));
            let is = Rvalue::Binary(mir::BinOp::Eq, ta.clone(), k.clone());
            let is = self.rvalue_to_temp(is, Ty::Bool, span);
            let other = self.new_block();
            self.go_on_if(is, other);
            let x = self.unknown_value(ua(), &held, span);
            let y = self.unknown_value(ub(), &held, span);
            if matches!(k, Operand::Const(Const::Int(1, _))) {
                for v in [&x, &y] {
                    let of = Rvalue::InstanceOf(Operand::Copy(v.clone()), held.clone());
                    let of = self.rvalue_to_temp(of, Ty::Bool, span);
                    self.go_on_if(of, other);
                }
            }
            let r = self.same(Operand::Copy(x), Operand::Copy(y), &held, span);
            self.terminate(Terminator::Return(Some(r)));
            self.switch_to(other);
        }
        // Null, or objects of unrelated classes.
        let zero = Operand::Const(Const::Int(0, IntTy::U32));
        let null = Rvalue::Binary(mir::BinOp::Eq, ta, zero);
        let null = self.rvalue_to_temp(null, Ty::Bool, span);
        self.terminate(Terminator::Return(Some(null)));
        let dead = self.new_block();
        self.switch_to(dead);
    }

    /// `Name { a: …, b: … }` (or `Name {}`) for the fields of the value at `place`.
    fn fields_debug(
        &mut self,
        name: &str,
        place: Place,
        fields: &[(String, Ty)],
        span: Span,
    ) -> Operand {
        let lit = |s: &str| Operand::Const(Const::Str(s.to_string()));
        let shown: Vec<(usize, &(String, Ty))> = fields
            .iter()
            .enumerate()
            // (`__` names are the library's internals: an error's captured addresses, say.)
            .filter(|(_, (n, t))| has_value(t) && !n.starts_with("__"))
            .collect();
        // (An anonymous object's name is its field names: it shows as `{ a: 1 }`, #53.)
        let head = if name.starts_with('{') {
            String::new()
        } else {
            format!("{name} ")
        };
        if shown.is_empty() {
            return lit(&format!("{head}{{}}"));
        }
        let mut acc = lit(&format!("{head}{{ "));
        for (n, (i, (fname, fty))) in shown.into_iter().enumerate() {
            let sep = if n == 0 { "" } else { ", " };
            acc = self.concat_str(acc, lit(&format!("{sep}{fname}: ")), span);
            let x = self.rvalue_to_temp(
                Rvalue::Use(Operand::Copy(place.clone().field(i as u32))),
                fty.clone(),
                span,
            );
            let text = self.debug_text(x, fty, span);
            acc = self.concat_str(acc, text, span);
        }
        self.concat_str(acc, lit(" }"), span)
    }

    /// `` `a${x}b` `` → `"a" + ToStr(x) + "b"`, skipping empty pieces.
    fn template(&mut self, quasis: &[String], parts: &[hir::TemplatePart], span: Span) -> Operand {
        let mut pieces: Vec<Operand> = Vec::new();
        for (i, q) in quasis.iter().enumerate() {
            if !q.is_empty() {
                pieces.push(Operand::Const(Const::Str(q.clone())));
            }
            if let Some(p) = parts.get(i) {
                let v = self.expr(&p.expr);
                let t = self.cx.final_ty(p.expr.id);
                // (In generic code the checker saw `T`: a struct instance's own `toString()`
                // is found here, as the checker finds it for a struct it sees, #57.)
                let plain = p.spec.as_deref().is_none_or(str::is_empty);
                let own = self
                    .cx
                    .types
                    .formattables
                    .get(&p.expr.id)
                    .copied()
                    .or_else(|| plain.then(|| self.cx.struct_to_string(&t)).flatten());
                if let Some(m) = own {
                    let s =
                        self.format_call(v, &t, m, p.spec.as_deref().unwrap_or(""), p.expr.span);
                    pieces.push(s);
                    continue;
                }
                match self.cx.types.formats.get(&p.expr.id).copied() {
                    Some(spec)
                        if spec.kind == pikoc_sema::format::Kind::Debug
                            && self.cx.debug_in_mir(&t) =>
                    {
                        // Classes inside: the debug text from MIR, then width and fill (#11).
                        let text = self.debug_text(v, &t, p.expr.span);
                        let outer = pikoc_sema::format::FormatSpec {
                            kind: pikoc_sema::format::Kind::Default,
                            ..spec
                        };
                        let s =
                            self.rvalue_to_temp(Rvalue::Format(text, outer), Ty::Str, p.expr.span);
                        pieces.push(s);
                    }
                    Some(spec) => {
                        let s = self.rvalue_to_temp(Rvalue::Format(v, spec), Ty::Str, p.expr.span);
                        pieces.push(s);
                    }
                    None => pieces.push(self.stringify(v, &t, p.expr.span)),
                }
            }
        }
        let mut it = pieces.into_iter();
        let Some(mut acc) = it.next() else {
            return Operand::Const(Const::Str(String::new()));
        };
        for p in it {
            acc = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Add, acc, p), Ty::Str, span);
        }
        acc
    }

    /// The string form of `e`'s value `v`: its `format("")` when it's `Formattable` (#57),
    /// else as `stringify` makes it.
    fn string_form(&mut self, v: Operand, t: &Ty, e: &Expr) -> Operand {
        match self.cx.types.formattables.get(&e.id).copied() {
            Some(m) => self.format_call(v, t, m, "", e.span),
            None => self.stringify(v, t, e.span),
        }
    }

    /// `v.format(spec)` for a `Formattable` value of type `t` (virtual for classes).
    fn format_call(&mut self, v: Operand, t: &Ty, m: FnId, spec: &str, span: Span) -> Operand {
        // A `T extends Formattable` value's `format` is its instance type's (#57).
        let m = match (self.cx.program.func(m).owner, t) {
            (Some(o), Ty::Struct(sid, _, _) | Ty::Class(sid, _, _))
                if self.cx.program.struct_def(o).is_interface =>
            {
                self.cx
                    .program
                    .struct_def(*sid)
                    .method("format")
                    .unwrap_or(m)
            }
            _ => m,
        };
        // (A struct's `toString()` takes no spec.)
        let takes_spec = !self.cx.types.sigs[m.0 as usize].params.is_empty();
        let spec = Operand::Const(Const::Str(spec.to_string()));
        if let Ty::Class(sid, _, _) = t {
            let def = self.cx.program.struct_def(*sid);
            let callee = match def.virtual_slot("format") {
                Some(slot) => Callee::Virtual { slot, decl: m },
                None => Callee::Fn(self.method_of(m, t)),
            };
            let dest = Place::local(self.temp(Ty::Str));
            let next = self.new_block();
            let loc = self.loc(span);
            self.terminate(Terminator::Call {
                callee,
                args: vec![v, spec],
                dest: Some(dest.clone()),
                next,
                loc,
            });
            self.switch_to(next);
            return Operand::Copy(dest);
        }
        let m = self.method_of(m, t);
        let tmp = Place::local(self.temp(t.clone()));
        self.assign(tmp.clone(), Rvalue::Use(v), span);
        let recv = self.rvalue_to_temp(Rvalue::Ref(tmp), Ty::Ref(Box::new(t.clone())), span);
        let args = if takes_spec {
            vec![recv, spec]
        } else {
            vec![recv]
        };
        self.call_fn_value(m, args, Ty::Str, span)
    }

    /// Where a narrowed variable's value is: inside the `T?`, inside the union member, or (an
    /// object narrowed to a subclass by `instanceof`) the same reference in a temporary of the
    /// subclass's type, so its fields are found in the subclass's layout (#102).
    fn narrowed_place(&mut self, v: Var, narrowed: &Ty, span: Span) -> Place {
        let mut p = self.var_place(v, span);
        let mut declared = self.var_ty(v);
        // An `unknown` narrowed by `is` holds a value of the type: unboxed (#53's `match` way).
        if declared == Ty::Unknown && *narrowed != Ty::Unknown {
            let u = Operand::Copy(p);
            if matches!(narrowed.erase(), Ty::Class(..) | Ty::Iface(..)) {
                let r = self.unknown_test(u, narrowed, span);
                let o = self.rvalue_to_temp(Rvalue::Unwrap(r), narrowed.clone(), span);
                let Operand::Copy(place) = o else {
                    unreachable!("rvalue_to_temp gives a place")
                };
                return place;
            }
            return self.unknown_value(u, narrowed, span);
        }
        if let Ty::Nullable(inner) = declared {
            p = p.payload();
            declared = *inner;
        }
        if let Ty::Union(_, ms) = &declared
            && let Some(i) = ms.iter().position(|m| m == narrowed)
        {
            p = p.variant_field(i as u32, 0);
        }
        if let (Ty::Class(from, ..), Ty::Class(to, ..)) = (&declared, narrowed)
            && from != to
        {
            let o = self.rvalue_to_temp(Rvalue::Use(Operand::Copy(p)), narrowed.clone(), span);
            let Operand::Copy(cast) = o else {
                unreachable!("rvalue_to_temp gives a place")
            };
            return cast;
        }
        p
    }

    /// `typeof v`: the type's name; for a union, the name of the member it holds; for an
    /// `unknown`, the name of the type of what it holds (#367).
    fn type_name(&mut self, v: Operand, t: &Ty, span: Span) -> Operand {
        if *t == Ty::Unknown {
            let f = self.cx.synth(Synth::UnknownName);
            let r = Place::local(self.temp(Ty::Str));
            self.call_into(f, vec![v], r.clone(), span);
            return Operand::Copy(r);
        }
        let Ty::Union(_, ms) = t else {
            let name = match t {
                Ty::Nullable(_) => {
                    // "null", or the inner type's name.
                    let res = Place::local(self.temp(Ty::Str));
                    let is_null = self.rvalue_to_temp(Rvalue::IsNull(v), Ty::Bool, span);
                    let (a, b, join) = (self.new_block(), self.new_block(), self.new_block());
                    self.terminate(Terminator::Branch {
                        cond: is_null,
                        then: a,
                        else_: b,
                    });
                    let inner = match t {
                        Ty::Nullable(i) => i.erase().to_string(),
                        _ => unreachable!(),
                    };
                    for (bb, s) in [(a, "null".to_string()), (b, inner)] {
                        self.switch_to(bb);
                        self.assign(
                            res.clone(),
                            Rvalue::Use(Operand::Const(Const::Str(s))),
                            span,
                        );
                        self.terminate(Terminator::Goto(join));
                    }
                    self.switch_to(join);
                    return Operand::Copy(res);
                }
                t => t.erase().to_string(),
            };
            return Operand::Const(Const::Str(name));
        };
        let names: Vec<String> = ms.iter().map(|m| m.erase().to_string()).collect();
        self.by_tag(v, &names, span)
    }

    /// One string per union member, picked by the value's tag.
    fn by_tag(&mut self, v: Operand, texts: &[String], span: Span) -> Operand {
        let res = Place::local(self.temp(Ty::Str));
        let tag = self.rvalue_to_temp(Rvalue::Tag(v), Ty::Int(IntTy::U32), span);
        let join = self.new_block();
        for (i, text) in texts.iter().enumerate() {
            let yes = self.new_block();
            let no = self.new_block();
            let eq = self.rvalue_to_temp(
                Rvalue::Binary(
                    mir::BinOp::Eq,
                    tag.clone(),
                    Operand::Const(Const::Int(i as i128, IntTy::U32)),
                ),
                Ty::Bool,
                span,
            );
            self.terminate(Terminator::Branch {
                cond: eq,
                then: yes,
                else_: no,
            });
            self.switch_to(yes);
            self.assign(
                res.clone(),
                Rvalue::Use(Operand::Const(Const::Str(text.clone()))),
                span,
            );
            self.terminate(Terminator::Goto(join));
            self.switch_to(no);
        }
        self.terminate(Terminator::Goto(join));
        self.switch_to(join);
        Operand::Copy(res)
    }

    /// A call's argument operands for HIR function `f` (in parameter order, then a flag per
    /// defaulted parameter saying whether it was given).
    fn call_operands(&mut self, e: &Expr, f: FnId, args: &[Expr]) -> Vec<Operand> {
        fn value(a: &Expr) -> &Expr {
            match &a.kind {
                ExprKind::NamedArg { value, .. } | ExprKind::Spread(value) => value,
                _ => a,
            }
        }
        let Some(slots) = self.cx.types.arg_slots.get(&e.id).cloned() else {
            return args.iter().map(|a| self.expr(value(a))).collect();
        };
        let sig = self.cx.sig(f);
        let hf = self.cx.program.func(f);
        let mut tuples: HashMap<usize, Place> = HashMap::new();
        let mut ops = Vec::new();
        let mut flags = Vec::new();
        for (k, slot) in slots.iter().enumerate() {
            let pt = sig.params[k].clone();
            let op = match slot {
                pikoc_sema::typeck::Slot::Arg(i) => self.expr(value(&args[*i])),
                pikoc_sema::typeck::Slot::Default => Operand::Const(Const::Undef(pt.clone())),
                pikoc_sema::typeck::Slot::Rest(is) => {
                    // A generic function's `T[]`: this call's element type.
                    let pt = match self.cx.instance_args(e.id).as_ref() {
                        Some(targs) => self.mono(&pt.subst(f.0, targs)),
                        None => pt.clone(),
                    };
                    let elem = match &pt {
                        Ty::Array(t) => (**t).clone(),
                        _ => Ty::Error,
                    };
                    let vals: Vec<Operand> = is.iter().map(|i| self.expr(&args[*i])).collect();
                    self.rvalue_to_temp(Rvalue::ArrayNew(elem, vals), pt.clone(), e.span)
                }
                pikoc_sema::typeck::Slot::RestSpread(i) => self.expr(value(&args[*i])),
                pikoc_sema::typeck::Slot::TupleElem(i, j) => {
                    let place = match tuples.get(i) {
                        Some(p) => p.clone(),
                        None => {
                            let p = self.place_of(value(&args[*i]));
                            tuples.insert(*i, p.clone());
                            p
                        }
                    };
                    let v = Operand::Copy(place.field(*j));
                    let et = self.place_ty(&place.field(*j));
                    self.convert(v, &et, &pt, e.span)
                }
            };
            ops.push(op);
            if hf.defaults.get(k).is_some_and(Option::is_some) {
                let given = !matches!(slot, pikoc_sema::typeck::Slot::Default);
                flags.push(Operand::Const(Const::Bool(given)));
            }
        }
        ops.extend(flags);
        ops
    }

    /// The function a method or constructor call runs: an instance when the type (or the
    /// method) is generic.
    /// Method `m` of a value of type `recv` (an instance for a generic type).
    fn method_of(&mut self, m: FnId, recv: &Ty) -> FnId {
        let Some(owner) = self.cx.program.func(m).owner else {
            return m;
        };
        let args = self.cx.program.owner_args(recv, owner);
        if args.is_empty() {
            return m;
        }
        self.cx.instance(m, vec![(Ty::type_owner(owner), args)])
    }

    /// `{ a: 1, [k]: v, ...m }` building a `Map<K, V>` (`ty`): `new Map`, then a `set` per entry
    /// (`__setAll` per spread) in source order.
    fn map_literal(&mut self, fields: &[hir::FieldInit], ty: Ty, span: Span) -> Operand {
        let Ty::Class(sid, _, args) = &ty else {
            unreachable!("a map type: {ty}")
        };
        let _ = (sid, args);
        let set = self.map_method(&ty, "set");
        let set_all = self.map_method(&ty, "__setAll");
        let map = self.new_map(&ty, span);
        for f in fields {
            match &f.key {
                hir::InitKey::Name | hir::InitKey::Str => {
                    let v = self.expr(&f.value);
                    let k = Operand::Const(Const::Str(f.name.clone()));
                    self.call_fn_value(set, vec![map.clone(), k, v], ty.clone(), f.value.span);
                }
                hir::InitKey::Computed(key) => {
                    let k = self.expr(key);
                    let v = self.expr(&f.value);
                    self.call_fn_value(set, vec![map.clone(), k, v], ty.clone(), f.value.span);
                }
                hir::InitKey::Spread => {
                    let other = self.expr(&f.value);
                    self.call_fn_value(set_all, vec![map.clone(), other], Ty::Void, f.value.span);
                }
            }
        }
        map
    }

    /// Method `name` of core map type `ty` (`Map<K, V>`), instantiated.
    fn map_method(&mut self, ty: &Ty, name: &str) -> FnId {
        let Ty::Class(sid, _, args) = ty else {
            unreachable!("a map type: {ty}")
        };
        let m = self
            .cx
            .program
            .struct_def(*sid)
            .method(name)
            .unwrap_or_else(|| panic!("Map.{name}"));
        self.cx
            .instance(m, vec![(Ty::type_owner(*sid), args.to_vec())])
    }

    /// A new empty map of core map type `ty`.
    fn new_map(&mut self, ty: &Ty, span: Span) -> Operand {
        let Ty::Class(sid, _, args) = ty else {
            unreachable!("a map type: {ty}")
        };
        let ctor = self
            .cx
            .program
            .struct_def(*sid)
            .ctors
            .iter()
            .find(|(_, ps)| ps.is_empty())
            .map(|(f, _)| *f)
            .expect("Map's constructor");
        let ctor = self
            .cx
            .instance(ctor, vec![(Ty::type_owner(*sid), args.to_vec())]);
        let map = self.rvalue_to_temp(Rvalue::New(ty.clone()), ty.clone(), span);
        self.call_fn_value(ctor, vec![map.clone()], Ty::Void, span);
        map
    }

    fn method_target(&mut self, e: &Expr, m: FnId) -> FnId {
        let mut subst = Subst::new();
        if let Some(args) = self.cx.recv_args_of(e.id)
            && let Some(sid) = self.cx.program.func(m).owner
            && !args.is_empty()
        {
            subst.push((Ty::type_owner(sid), args));
        }
        if let Some(args) = self.cx.instance_args(e.id)
            && !args.is_empty()
        {
            subst.push((m.0, args));
        }
        if subst.is_empty() {
            m
        } else {
            self.cx.instance(m, subst)
        }
    }

    /// The class an expression's (class-typed) value belongs to.
    fn class_of(&self, e: &Expr) -> pikoc_sema::ty::StructId {
        match self.ty_of(e) {
            Ty::Class(sid, _, _) | Ty::Struct(sid, _, _) => sid,
            t => unreachable!("not a class: {t}"),
        }
    }

    /// A method call on a type parameter's value, now that the instance's type is known:
    /// `compareTo`/`equals` on primitives become comparisons; otherwise the concrete type's
    /// method (through its vtable or itable when needed).
    fn param_call(
        &mut self,
        e: &Expr,
        object: &Expr,
        name: &str,
        args: &[Expr],
        ty: Ty,
    ) -> Operand {
        let t = self.ty_of(object);
        let primitive = matches!(
            t.erase(),
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str | Ty::Bool
        );
        if primitive && name == "hashCode" {
            let a = self.expr(object);
            return self.rvalue_to_temp(Rvalue::Hash(a), Ty::Int(IntTy::U64), e.span);
        }
        // An enum's own method (one implementing an interface the bound names, #51).
        if let Ty::Enum(eid, _, _) = &t
            && let Some(m) = self
                .cx
                .program
                .enum_def(*eid)
                .methods
                .iter()
                .find(|(n, f)| n == name && self.cx.program.func(*f).params.len() == args.len() + 1)
                .map(|(_, f)| *f)
        {
            let mut ops = vec![self.expr(object)];
            ops.extend(args.iter().map(|a| self.expr(a)));
            let m = self.cx.enum_method_instance(m, t.type_args());
            return self.call_fn_value(m, ops, ty, e.span);
        }
        // An array or a string where a bound names an interface (`I extends Iterable<T>`): its
        // method written in pikoc (`__Array_iterator`, `__String_iterator`).
        if let Ty::Array(_) | Ty::Str = &t {
            let recv = if matches!(t, Ty::Str) {
                "String"
            } else {
                "Array"
            };
            let ext = self
                .cx
                .program
                .extensions
                .get(&(recv.to_string(), name.to_string()))
                .and_then(|fs| {
                    fs.iter().copied().find(|f| {
                        let fd = self.cx.program.func(*f);
                        fd.params.len() == args.len() + 1
                            && fd.generics.len() == usize::from(matches!(t, Ty::Array(_)))
                    })
                });
            if let Some(f) = ext {
                let mut ops = vec![self.expr(object)];
                ops.extend(args.iter().map(|a| self.expr(a)));
                let f = match &t {
                    Ty::Array(elem) => self.cx.instance(f, vec![(f.0, vec![(**elem).clone()])]),
                    _ => f,
                };
                return self.call_fn_value(f, ops, ty, e.span);
            }
        }
        if !primitive && !matches!(t, Ty::Struct(..) | Ty::Class(..) | Ty::Iface(..)) {
            // Enums, tuples, fixed arrays: the derived protocol.
            let d = match name {
                "compareTo" => pikoc_sema::typeck::Derived::Compare,
                "hashCode" => pikoc_sema::typeck::Derived::Hash,
                _ => pikoc_sema::typeck::Derived::Equals,
            };
            return self.derived_call(d, object, args.first(), &t, e.span);
        }
        if primitive && (name == "compareTo" || name == "equals") {
            let a = self.expr(object);
            let b = self.expr(&args[0]);
            if name == "equals" {
                return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, e.span);
            }
            // -1, 0 or 1.
            let res = Place::local(self.temp(Ty::Int(IntTy::I32)));
            let lt = self.rvalue_to_temp(
                Rvalue::Binary(mir::BinOp::Lt, a.clone(), b.clone()),
                Ty::Bool,
                e.span,
            );
            let gt = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Gt, a, b), Ty::Bool, e.span);
            let (neg, not_neg, pos, zero, join) = (
                self.new_block(),
                self.new_block(),
                self.new_block(),
                self.new_block(),
                self.new_block(),
            );
            self.terminate(Terminator::Branch {
                cond: lt,
                then: neg,
                else_: not_neg,
            });
            self.switch_to(not_neg);
            self.terminate(Terminator::Branch {
                cond: gt,
                then: pos,
                else_: zero,
            });
            for (bb, v) in [(neg, -1), (pos, 1), (zero, 0)] {
                self.switch_to(bb);
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Int(v, IntTy::I32))),
                    e.span,
                );
                self.terminate(Terminator::Goto(join));
            }
            self.switch_to(join);
            return Operand::Copy(res);
        }
        let sid = match &t {
            Ty::Struct(s, _, _) | Ty::Class(s, _, _) | Ty::Iface(s, _, _) => *s,
            other => unreachable!("method `{name}` on {other}"),
        };
        let def = self.cx.program.struct_def(sid);
        // The method the type checker chose (an overload, spec §5.4), else the one of the name.
        let chosen = self.cx.types.methods.get(&e.id).copied();
        let Some(m) = chosen.or_else(|| def.method(name)) else {
            // A derived protocol on the concrete type.
            let d = match name {
                "compareTo" => pikoc_sema::typeck::Derived::Compare,
                "hashCode" => pikoc_sema::typeck::Derived::Hash,
                _ => pikoc_sema::typeck::Derived::Equals,
            };
            return self.derived_call(d, object, args.first(), &t, e.span);
        };
        let loc = self.loc(e.span);
        let (callee, recv) = match &t {
            Ty::Iface(..) => {
                let slot = match self.cx.types.iface_calls.get(&e.id) {
                    Some(s) => *s,
                    None => def.methods.iter().position(|(n, _)| n == name).unwrap_or(0) as u32,
                };
                (Callee::Iface { slot, decl: m }, self.expr(object))
            }
            Ty::Class(..) => {
                let callee = match def.slot_of(m) {
                    Some(slot) => Callee::Virtual { slot, decl: m },
                    None => Callee::Fn(m),
                };
                (callee, self.expr(object))
            }
            _ => {
                let place = self.place_of(object);
                let r =
                    self.rvalue_to_temp(Rvalue::Ref(place), Ty::Ref(Box::new(t.clone())), e.span);
                (Callee::Fn(m), r)
            }
        };
        let mut ops = vec![recv];
        ops.extend(args.iter().map(|a| self.expr(a)));
        let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let next = self.new_block();
        self.terminate(Terminator::Call {
            callee,
            args: ops,
            dest: dest.clone(),
            next,
            loc,
        });
        self.switch_to(next);
        match dest {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    /// A reference to a struct receiver at `place`. An element of a growable array is copied
    /// first (the method may grow the array and move its storage, #5); the copy and the place
    /// come back for `write_back` after the call.
    fn struct_receiver(
        &mut self,
        place: Place,
        t: &Ty,
        span: Span,
    ) -> (Operand, Option<(Place, Local)>) {
        let rt = Ty::Ref(Box::new(t.clone()));
        let in_array = (0..place.proj.len()).any(|k| {
            matches!(place.proj[k], mir::Proj::Index(_))
                && matches!(
                    self.place_ty(&Place {
                        base: place.base,
                        proj: place.proj[..k].to_vec(),
                    }),
                    Ty::Array(_)
                )
        });
        if !in_array {
            return (self.rvalue_to_temp(Rvalue::Ref(place), rt, span), None);
        }
        let tmp = self.temp(t.clone());
        self.assign(
            Place::local(tmp),
            Rvalue::Use(Operand::Copy(place.clone())),
            span,
        );
        let r = self.rvalue_to_temp(Rvalue::Ref(Place::local(tmp)), rt, span);
        (r, Some((place, tmp)))
    }

    /// After a call through `struct_receiver`'s copy: the copy goes back to its element (the
    /// indices checked again: the call may have shrunk the array).
    fn write_back(&mut self, back: Option<(Place, Local)>, span: Span) {
        let Some((place, tmp)) = back else {
            return;
        };
        let checks = self.index_checks(&place, span);
        self.emit_checks(&checks);
        self.assign(place, Rvalue::Use(Operand::Copy(Place::local(tmp))), span);
    }

    /// The bounds checks of every index in `place`.
    fn index_checks(&self, place: &Place, span: Span) -> Vec<Check> {
        place
            .proj
            .iter()
            .enumerate()
            .filter_map(|(k, p)| match p {
                mir::Proj::Index(idx) => Some(Check {
                    idx: *idx,
                    base: Place {
                        base: place.base,
                        proj: place.proj[..k].to_vec(),
                    },
                    span,
                }),
                _ => None,
            })
            .collect()
    }

    /// The receiver argument for a method of the type of `place`'s value: a reference for a
    /// struct, the object for a class.
    fn receiver(&mut self, place: &Place, t: &Ty, span: Span) -> Operand {
        match t {
            Ty::Class(..) => Operand::Copy(place.clone()),
            _ => self.rvalue_to_temp(
                Rvalue::Ref(place.clone()),
                Ty::Ref(Box::new(t.clone())),
                span,
            ),
        }
    }

    /// Calls user method `m` on `object` with these arguments.
    fn user_call(&mut self, e: &Expr, m: FnId, object: &Expr, args: &[&Expr], ty: Ty) -> Operand {
        let t = self.ty_of(object);
        let place = self.place_of(object);
        // (`vs[0] + grow()`: an array's element is copied, as for a method.)
        let (recv, back) = match t {
            Ty::Class(..) => (Operand::Copy(place), None),
            _ => self.struct_receiver(place, &t, e.span),
        };
        let mut ops = vec![recv];
        for a in args {
            let v = self.expr(a);
            ops.push(v);
        }
        let m = self.method_target(e, m);
        let v = self.call_fn_value(m, ops, ty, e.span);
        // An operand to its right may have changed the element: its value stays, then.
        if !self.read_early.contains(&object.id) || matches!(e.kind, ExprKind::Assign { .. }) {
            self.write_back(back, e.span);
        }
        v
    }

    /// `a.equals(b)`, `a.compareTo(b)`, `a.hashCode()` derived field by field.
    fn derived_call(
        &mut self,
        d: pikoc_sema::typeck::Derived,
        object: &Expr,
        arg: Option<&Expr>,
        t: &Ty,
        span: Span,
    ) -> Operand {
        use pikoc_sema::typeck::Derived;
        let a = self.expr(object);
        match d {
            Derived::Hash => self.hash_value(a, t, span),
            Derived::Equals => {
                let b = self.expr(arg.expect("an argument"));
                self.eq_values(a, b, t, span)
            }
            Derived::Compare => {
                let b = self.expr(arg.expect("an argument"));
                self.compare_values(a, b, t, span)
            }
        }
    }

    /// `equals` derived field by field: `==` (class-typed parts compare their fields).
    fn eq_values(&mut self, a: Operand, b: Operand, t: &Ty, span: Span) -> Operand {
        let Ty::Class(sid, _, args) = t else {
            return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, span);
        };
        let def = self.cx.program.struct_def(*sid);
        let owner = Ty::type_owner(*sid);
        let fields: Vec<Ty> = def.fields.iter().map(|f| f.ty.subst(owner, args)).collect();
        let pa = self.in_place(a, t, span);
        let pb = self.in_place(b, t, span);
        let mut acc = Operand::Const(Const::Bool(true));
        for (i, ft) in fields.iter().enumerate() {
            let x = Operand::Copy(pa.field(i as u32));
            let y = Operand::Copy(pb.field(i as u32));
            let eq = self.eq_values(x, y, ft, span);
            acc = self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::BitAnd, acc, eq), Ty::Bool, span);
        }
        acc
    }

    /// `__identical(a, b)` (spec §16.2): structs field by field, anything else with the raw
    /// comparison (`equals` is dispatched before lowering, so classes compare by reference).
    fn identical_values(&mut self, a: Operand, b: Operand, t: &Ty, span: Span) -> Operand {
        if matches!(t, Ty::Fn(..)) {
            // The same function value: the same closure (#67: `removeEventListener`).
            return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, span);
        }
        if matches!(t, Ty::Array(_)) {
            // (Growable arrays have no `==`: their addresses.)
            let ia = self.ref_id(a, span);
            let ib = self.ref_id(b, span);
            return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, ia, ib), Ty::Bool, span);
        }
        let Ty::Class(sid, _, args) = t else {
            return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, span);
        };
        let def = self.cx.program.struct_def(*sid);
        if def.is_class || def.is_interface {
            return self.rvalue_to_temp(Rvalue::Binary(mir::BinOp::Eq, a, b), Ty::Bool, span);
        }
        let owner = Ty::type_owner(*sid);
        let fields: Vec<Ty> = def.fields.iter().map(|f| f.ty.subst(owner, args)).collect();
        let pa = self.in_place(a, t, span);
        let pb = self.in_place(b, t, span);
        let mut acc = Operand::Const(Const::Bool(true));
        for (i, ft) in fields.iter().enumerate() {
            let x = Operand::Copy(pa.field(i as u32));
            let y = Operand::Copy(pb.field(i as u32));
            let same = self.identical_values(x, y, ft, span);
            acc = self.rvalue_to_temp(
                Rvalue::Binary(mir::BinOp::BitAnd, acc, same),
                Ty::Bool,
                span,
            );
        }
        acc
    }

    /// The store of an assignment (after the target's place is known).
    fn assign_to(
        &mut self,
        e: &Expr,
        op: &Option<ast::BinOp>,
        value: &Expr,
        place: Place,
        checks: Vec<Check>,
    ) -> Operand {
        match op {
            None => {
                let v = self.expr(value);
                self.emit_checks(&checks);
                self.assign(place, Rvalue::Use(v), e.span);
            }
            Some(ast::BinOp::Nullish) => {
                // `x ??= v`: assign only if `x` is null.
                self.emit_checks(&checks);
                let assign_bb = self.new_block();
                let join = self.new_block();
                let is_null = self.rvalue_to_temp(
                    Rvalue::IsNull(Operand::Copy(place.clone())),
                    Ty::Bool,
                    e.span,
                );
                self.terminate(Terminator::Branch {
                    cond: is_null,
                    then: assign_bb,
                    else_: join,
                });
                self.switch_to(assign_bb);
                let v = self.expr(value);
                self.emit_checks(&checks);
                self.assign(place.clone(), Rvalue::Use(v), e.span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
            }
            Some(op @ (ast::BinOp::And | ast::BinOp::Or)) => {
                // `x &&= v`: assign only if `x` is true (`||=`: if false).
                self.emit_checks(&checks);
                let assign_bb = self.new_block();
                let join = self.new_block();
                let cur = Operand::Copy(place.clone());
                let (t, f) = if *op == ast::BinOp::And {
                    (assign_bb, join)
                } else {
                    (join, assign_bb)
                };
                self.terminate(Terminator::Branch {
                    cond: cur,
                    then: t,
                    else_: f,
                });
                self.switch_to(assign_bb);
                let v = self.expr(value);
                self.emit_checks(&checks);
                self.assign(place.clone(), Rvalue::Use(v), e.span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
            }
            Some(op) => {
                // (`total += bump()`: the `total` before `bump` changes it.)
                let mut old = Operand::Copy(place.clone());
                if let ExprKind::Assign { target, .. } = &e.kind
                    && self.order().changes_target(target, value)
                {
                    self.emit_checks(&checks);
                    let t = self.place_ty(&place);
                    old = self.rvalue_to_temp(Rvalue::Use(old), t, e.span);
                }
                let mut v = self.expr(value);
                if *op == ast::BinOp::Add && self.place_ty(&place).erase() == Ty::Str {
                    let vt = self.cx.final_ty(value.id);
                    v = self.stringify(v, &vt, value.span);
                }
                self.emit_checks(&checks);
                self.assign(place.clone(), Rvalue::Binary(bin_op(*op), old, v), e.span);
            }
        }
        Operand::Const(Const::Void)
    }

    /// `T` for a `Reactive<T>` (spec §16).
    fn reactive_arg(&self, t: &Ty) -> Option<Ty> {
        match t {
            Ty::Class(sid, _, args) if Some(*sid) == self.cx.program.reactive_class => {
                args.first().cloned()
            }
            _ => None,
        }
    }

    /// Calls the cell's `__get` or `__set` method.
    fn cell_call(
        &mut self,
        name: &str,
        args: Vec<Operand>,
        cell: &Ty,
        ret: Ty,
        span: Span,
    ) -> Operand {
        let sid = self
            .cx
            .program
            .reactive_class
            .expect("the prelude's Reactive");
        let m = self
            .cx
            .program
            .struct_def(sid)
            .method(name)
            .expect("Reactive's methods");
        let m = self.method_of(m, cell);
        self.call_fn_value(m, args, ret, span)
    }

    /// Deep reactivity (spec §16.6): hooks only in programs whose own code uses reactive
    /// state, and not in the core library (whose collections call them themselves).
    fn hooks_on(&self) -> bool {
        self.cx.types.uses_reactivity
            && !self
                .cx
                .program
                .prelude_files
                .contains(&self.hir_fn.span.file)
    }

    /// Objects deep reactivity follows: class instances (not cells) and arrays.
    fn deep_object(&self, t: &Ty) -> bool {
        match t {
            Ty::Array(_) => true,
            Ty::Class(sid, _, _) => {
                Some(*sid) != self.cx.program.reactive_class
                    && self.cx.program.struct_def(*sid).is_class
            }
            _ => false,
        }
    }

    /// `__trackObject(o)` (a read) or `__triggerObject(o)` (a mutation) of an object, behind
    /// their fast-path test inlined here (`__tracking`, `__reactiveObjects > 0`): code that
    /// runs outside effects, on objects nothing depends on, only loads a flag.
    fn object_hook(&mut self, name: &str, o: Operand, t: &Ty, span: Span) {
        if !self.hooks_on() || !self.deep_object(t) {
            return;
        }
        let (flag, slow) = if name == "__trackObject" {
            ("__tracking", "__trackObjectSlow")
        } else {
            ("__reactiveObjects", "__triggerObjectSlow")
        };
        let g = self.cx.core_global(flag);
        let v = Operand::Copy(Place {
            base: mir::Base::Global(g),
            proj: Vec::new(),
        });
        let cond = if flag == "__tracking" {
            v
        } else {
            self.rvalue_to_temp(
                Rvalue::Binary(mir::BinOp::Gt, v, Operand::Const(Const::Int(0, IntTy::I64))),
                Ty::Bool,
                span,
            )
        };
        let call_bb = self.new_block();
        let join = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then: call_bb,
            else_: join,
        });
        self.switch_to(call_bb);
        let f = self.cx.core_fn(slow);
        let f = self.cx.instance(f, vec![(f.0, vec![t.clone()])]);
        self.call_fn_value(f, vec![o], Ty::Void, span);
        self.terminate(Terminator::Goto(join));
        self.switch_to(join);
    }

    /// The hook for the object a field or element place belongs to.
    fn place_hook(&mut self, name: &str, place: &Place, span: Span) {
        if !self.hooks_on() {
            return;
        }
        let mut parent = place.clone();
        if !matches!(
            parent.proj.pop(),
            Some(mir::Proj::Field(_) | mir::Proj::Index(_))
        ) {
            return;
        }
        let t = self.place_ty(&parent);
        self.object_hook(name, Operand::Copy(parent), &t, span);
    }

    /// `object` read through struct fields from a struct held in a reactive cell (`s`, or
    /// `s.pos` in `s.pos.x = v`): that read of the cell, and the field indices from it down to
    /// `object` (#71).
    fn struct_in_cell<'e>(&self, object: &'e Expr) -> Option<(&'e Expr, Vec<u32>)> {
        let mut path = Vec::new();
        let mut cur = object;
        loop {
            if !matches!(self.ty_of(cur), Ty::Struct(..)) {
                return None;
            }
            if self.cx.cell_read(cur.id).is_some() {
                path.reverse();
                return Some((cur, path));
            }
            match &cur.kind {
                ExprKind::Member { object: inner, .. } => {
                    path.push(*self.cx.types.fields.get(&cur.id)?);
                    cur = inner;
                }
                _ => return None,
            }
        }
    }

    /// A tracked read of a reactive cell.
    fn cell_get(&mut self, cell: Operand, cell_ty: &Ty, span: Span) -> Operand {
        let t = self.reactive_arg(cell_ty).expect("a cell");
        self.cell_call("__get", vec![cell], cell_ty, t, span)
    }

    /// A write of a reactive cell (it triggers what depends on it).
    fn cell_set(&mut self, cell: Operand, cell_ty: &Ty, v: Operand, span: Span) {
        self.cell_call("__set", vec![cell, v], cell_ty, Ty::Void, span);
    }

    /// Whether assigning `target` calls code instead of writing a place (see [`Through`]).
    fn is_through(&self, target: &hir::Target) -> bool {
        let (id, object) = match target {
            hir::Target::Field { id, object, .. } => (id, object),
            hir::Target::Index { index, .. } => {
                return self.cx.types.element_ops.contains_key(&index.id);
            }
            hir::Target::Var(_) => return false,
        };
        self.cx.types.records.contains(id)
            || self.cx.types.setters.contains_key(id)
            || self.struct_in_cell(object).is_some()
    }

    /// `target` (an [`Self::is_through`] one), its object evaluated.
    fn through(&mut self, target: &hir::Target, span: Span) -> Through {
        if let hir::Target::Index { object, index } = target {
            let (get, set) = self.cx.types.element_ops[&index.id];
            let object_ty = self.ty_of(object);
            let mut place = self.place_of(object);
            if matches!(object_ty, Ty::Class(..)) {
                // (Kept: evaluating the index or the value may change the variable.)
                let o = Rvalue::Use(Operand::Copy(place));
                place = Place::local(self.temp(object_ty.clone()));
                self.assign(place.clone(), o, span);
            }
            let i = self.expr(index);
            let it = self.ty_of(index);
            let index = Place::local(self.temp(it));
            self.assign(index.clone(), Rvalue::Use(i), span);
            let ty = self.cx.sig(set).params[1].clone();
            let ty = match self.cx.program.func(set).owner {
                Some(o) => {
                    let args = self.cx.program.owner_args(&object_ty, o);
                    self.mono(&ty.subst(Ty::type_owner(o), &args))
                }
                None => ty,
            };
            return Through::Element {
                object: place,
                index: Operand::Copy(index),
                get: get.map(|g| self.method_of(g, &object_ty)),
                set: self.method_of(set, &object_ty),
                object_ty,
                ty,
            };
        }
        let hir::Target::Field {
            id, object, name, ..
        } = target
        else {
            unreachable!("a field")
        };
        let rt = self.ty_of(object);
        if self.cx.types.records.contains(id) {
            let sid = self.cx.core_struct("Map");
            let def = self.cx.program.struct_def(sid);
            let (get, set) = (
                def.method("get").expect("Map.get"),
                def.method("set").expect("Map.set"),
            );
            let (get, set) = (self.method_of(get, &rt), self.method_of(set, &rt));
            return Through::Record {
                recv: self.expr(object),
                key: Operand::Const(Const::Str(name.clone())),
                get,
                set,
                ty: rt.type_args()[1].clone(),
                map: rt,
            };
        }
        if let Some(setter) = self.cx.types.setters.get(id).copied() {
            let sid = self.class_of(object);
            let getter = self.cx.program.struct_def(sid).getter(name);
            let owner = self.cx.program.func(setter).owner;
            let ty = self.cx.sig(setter).params[0].clone();
            let ty = match owner {
                Some(o) => {
                    let args = self.cx.program.owner_args(&rt, o);
                    self.mono(&ty.subst(Ty::type_owner(o), &args))
                }
                None => ty,
            };
            return Through::Accessor {
                getter: getter.map(|g| self.method_of(g, &rt)),
                setter: self.method_of(setter, &rt),
                recv: self.expr(object),
                ty,
            };
        }
        // `point.x = v` with `point` reactive: the struct is a value, so the whole value is
        // written back (spec §16.6); also through nested struct fields (`state.pos.x = v`, #71).
        let (base, mut path) = self.struct_in_cell(object).expect("checked");
        path.push(self.cx.types.fields[id]);
        let cell_ty = self.cx.cell_read(base.id).expect("a cell read");
        let whole = self.ty_of(base);
        let cell = self.expr_inner(base);
        let cell = self.rvalue_to_temp(Rvalue::Use(cell), cell_ty.clone(), span);
        Through::CellField {
            cell,
            cell_ty,
            whole,
            path,
        }
    }

    /// The value of a reactive cell holding a struct, as a copy, and the field at `path` in it.
    fn cell_field(
        &mut self,
        cell: &Operand,
        cell_ty: &Ty,
        whole: &Ty,
        path: &[u32],
        span: Span,
    ) -> (Place, Place) {
        let cur = self.cell_get(cell.clone(), cell_ty, span);
        let copy = Place::local(self.temp(whole.clone()));
        self.assign(copy.clone(), Rvalue::Use(cur), span);
        let field = path.iter().fold(copy.clone(), |p, i| p.field(*i));
        (copy, field)
    }

    /// Calls `operator []` or `operator []=` for [`Through::Element`].
    fn element_call(
        &mut self,
        m: FnId,
        object: &Place,
        object_ty: &Ty,
        args: Vec<Operand>,
        ty: Ty,
        span: Span,
    ) -> Operand {
        let (recv, back) = match object_ty {
            Ty::Class(..) => (Operand::Copy(object.clone()), None),
            _ => {
                // (The value may have shrunk the array the struct is in.)
                let checks = self.index_checks(object, span);
                self.emit_checks(&checks);
                self.struct_receiver(object.clone(), object_ty, span)
            }
        };
        let mut ops = vec![recv];
        ops.extend(args);
        let v = self.call_fn_value(m, ops, ty, span);
        self.write_back(back, span);
        v
    }

    /// The current value of `t`, in a temporary, and its type.
    fn read_through(&mut self, t: &Through, span: Span) -> (Operand, Ty) {
        match t {
            Through::Record {
                recv, key, get, ty, ..
            } => {
                let cur = self.call_fn_value(
                    *get,
                    vec![recv.clone(), key.clone()],
                    ty.clone().nullable(),
                    span,
                );
                (cur, ty.clone().nullable())
            }
            Through::Accessor {
                recv, getter, ty, ..
            } => {
                let getter = getter.expect("type-checked: read and written");
                let cur = self.call_fn_value(getter, vec![recv.clone()], ty.clone(), span);
                (cur, ty.clone())
            }
            Through::Element {
                object,
                object_ty,
                index,
                get,
                ty,
                ..
            } => {
                let get = get.expect("type-checked: read and written");
                let args = vec![index.clone()];
                let cur = self.element_call(get, object, object_ty, args, ty.clone(), span);
                (cur, ty.clone())
            }
            Through::CellField {
                cell,
                cell_ty,
                whole,
                path,
            } => {
                let (_, field) = self.cell_field(cell, cell_ty, whole, path, span);
                let ty = self.place_ty(&field);
                let cur = self.rvalue_to_temp(Rvalue::Use(Operand::Copy(field)), ty.clone(), span);
                (cur, ty)
            }
        }
    }

    fn set_through(&mut self, t: &Through, v: Operand, span: Span) {
        match t {
            Through::Record {
                recv,
                key,
                set,
                map,
                ..
            } => {
                let args = vec![recv.clone(), key.clone(), v];
                self.call_fn_value(*set, args, map.clone(), span);
            }
            Through::Accessor { recv, setter, .. } => {
                self.call_fn_value(*setter, vec![recv.clone(), v], Ty::Void, span);
            }
            Through::Element {
                object,
                object_ty,
                index,
                set,
                ..
            } => {
                let args = vec![index.clone(), v];
                self.element_call(*set, object, object_ty, args, Ty::Void, span);
            }
            Through::CellField {
                cell,
                cell_ty,
                whole,
                path,
            } => {
                let (copy, field) = self.cell_field(cell, cell_ty, whole, path, span);
                self.assign(field, Rvalue::Use(v), span);
                self.cell_set(cell.clone(), cell_ty, Operand::Copy(copy), span);
            }
        }
    }

    /// `x = v`, `x op= v` and `x++` where assigning `x` calls code (see [`Through`]).
    fn write_through(&mut self, e: &Expr) -> Operand {
        let void = Operand::Const(Const::Void);
        let (target, op, value) = match &e.kind {
            ExprKind::Assign { op, target, value } => (target, *op, Some(&**value)),
            ExprKind::IncDec { target, .. } => (target, None, None),
            _ => unreachable!("a write"),
        };
        let t = self.through(target, e.span);
        let (Some(op), Some(value)) = (op, value) else {
            if let Some(value) = value {
                let v = self.expr(value);
                self.set_through(&t, v, e.span);
                return void;
            }
            let ExprKind::IncDec { inc, prefix, .. } = e.kind else {
                unreachable!("an assignment has a value")
            };
            let (old, vt) = self.read_present(&t, e.span);
            let Ty::Int(it) = vt else {
                return void;
            };
            let op = if inc {
                mir::BinOp::Add
            } else {
                mir::BinOp::Sub
            };
            let one = Operand::Const(Const::Int(1, it));
            let new = self.rvalue_to_temp(Rvalue::Binary(op, old.clone(), one), vt, e.span);
            self.set_through(&t, new.clone(), e.span);
            return if prefix { new } else { old };
        };
        // `&&=`, `||=`, `??=`: the value is evaluated and assigned only when the current one
        // calls for it.
        if matches!(op, ast::BinOp::And | ast::BinOp::Or | ast::BinOp::Nullish) {
            let cond = if op == ast::BinOp::Nullish {
                let (cur, _) = self.read_through(&t, e.span);
                self.rvalue_to_temp(Rvalue::IsNull(cur), Ty::Bool, e.span)
            } else {
                let (cur, _) = self.read_present(&t, e.span);
                if op == ast::BinOp::And {
                    cur
                } else {
                    self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, cur), Ty::Bool, e.span)
                }
            };
            let write = self.new_block();
            let join = self.new_block();
            self.terminate(Terminator::Branch {
                cond,
                then: write,
                else_: join,
            });
            self.switch_to(write);
            let v = self.expr(value);
            self.set_through(&t, v, e.span);
            self.terminate(Terminator::Goto(join));
            self.switch_to(join);
            return void;
        }
        let (cur, vt) = self.read_present(&t, e.span);
        let v = if let Some(m) = self.cx.types.op_calls.get(&e.id).copied() {
            // `x += w` with `operator +`.
            let cur = self.in_place(cur, &vt, e.span);
            let mut ops = vec![self.receiver(&cur, &vt, e.span)];
            ops.extend(self.call_operands(e, m, std::slice::from_ref(value)));
            self.call_fn_value(m, ops, vt, e.span)
        } else {
            let mut rhs = self.expr(value);
            if op == ast::BinOp::Add && vt.erase() == Ty::Str {
                let from = self.cx.final_ty(value.id);
                rhs = self.stringify(rhs, &from, value.span);
            }
            self.rvalue_to_temp(Rvalue::Binary(bin_op(op), cur, rhs), vt, e.span)
        };
        self.set_through(&t, v, e.span);
        void
    }

    /// [`Self::read_through`] for an operator, which needs a value: a record without the key
    /// panics.
    fn read_present(&mut self, t: &Through, span: Span) -> (Operand, Ty) {
        let (cur, ty) = self.read_through(t, span);
        let (Through::Record { .. }, Ty::Nullable(inner)) = (t, &ty) else {
            return (cur, ty);
        };
        let null = self.rvalue_to_temp(Rvalue::IsNull(cur.clone()), Ty::Bool, span);
        let ok = self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, null), Ty::Bool, span);
        self.panic_unless(ok, panics::NULL_UNWRAP, span);
        let v = self.rvalue_to_temp(Rvalue::Unwrap(cur), (**inner).clone(), span);
        (v, (**inner).clone())
    }

    /// `x = v`, `x op= v` and `x++` where `x` holds a reactive cell (spec §16.2).
    fn cell_write(&mut self, e: &Expr) -> Operand {
        let (target, op, value, incdec) = match &e.kind {
            ExprKind::Assign { op, target, value } => (target, *op, Some(&**value), None),
            ExprKind::IncDec {
                target,
                inc,
                prefix,
            } => (target, None, None, Some((*inc, *prefix))),
            _ => unreachable!("a write"),
        };
        let mut checks = Vec::new();
        let place = self.target_place(target, &mut checks, e.span);
        self.emit_checks(&checks);
        let cell_ty = self.place_ty(&place);
        let t = self.reactive_arg(&cell_ty).expect("a cell");
        let cell = Place::local(self.temp(cell_ty.clone()));
        self.assign(cell.clone(), Rvalue::Use(Operand::Copy(place)), e.span);
        let cell = Operand::Copy(cell);
        if let Some((inc, prefix)) = incdec {
            let Ty::Int(it) = t else {
                return Operand::Const(Const::Void);
            };
            let old = self.cell_get(cell.clone(), &cell_ty, e.span);
            let old = self.rvalue_to_temp(Rvalue::Use(old), t.clone(), e.span);
            let op = if inc {
                mir::BinOp::Add
            } else {
                mir::BinOp::Sub
            };
            let new = self.rvalue_to_temp(
                Rvalue::Binary(op, old.clone(), Operand::Const(Const::Int(1, it))),
                t,
                e.span,
            );
            self.cell_set(cell, &cell_ty, new.clone(), e.span);
            return if prefix { new } else { old };
        }
        let value = value.expect("an assignment");
        // `&&=`, `||=`, `??=` (#71): the value is evaluated, and the cell written (which
        // notifies its watchers), only when the current value calls for it.
        if let Some(op @ (ast::BinOp::And | ast::BinOp::Or | ast::BinOp::Nullish)) = op {
            let cur = self.cell_get(cell.clone(), &cell_ty, e.span);
            let cond = match op {
                ast::BinOp::And => cur,
                ast::BinOp::Or => {
                    self.rvalue_to_temp(Rvalue::Unary(mir::UnOp::Not, cur), Ty::Bool, e.span)
                }
                _ => self.rvalue_to_temp(Rvalue::IsNull(cur), Ty::Bool, e.span),
            };
            let write = self.new_block();
            let join = self.new_block();
            self.terminate(Terminator::Branch {
                cond,
                then: write,
                else_: join,
            });
            self.switch_to(write);
            let v = self.expr(value);
            self.cell_set(cell, &cell_ty, v, e.span);
            self.terminate(Terminator::Goto(join));
            self.switch_to(join);
            return Operand::Const(Const::Void);
        }
        let v = match op {
            None => self.expr(value),
            Some(op) if self.cx.types.op_calls.contains_key(&e.id) => {
                // `x += w` with `operator +`.
                let _ = op;
                let m = self.cx.types.op_calls[&e.id];
                let cur = self.cell_get(cell.clone(), &cell_ty, e.span);
                let mut ops = vec![cur];
                ops.extend(self.call_operands(e, m, std::slice::from_ref(value)));
                self.call_fn_value(m, ops, t.clone(), e.span)
            }
            Some(op) => {
                let cur = self.cell_get(cell.clone(), &cell_ty, e.span);
                let mut rhs = self.expr(value);
                if op == ast::BinOp::Add && t.erase() == Ty::Str {
                    let vt = self.cx.final_ty(value.id);
                    rhs = self.stringify(rhs, &vt, value.span);
                }
                self.rvalue_to_temp(Rvalue::Binary(bin_op(op), cur, rhs), t.clone(), e.span)
            }
        };
        self.cell_set(cell, &cell_ty, v, e.span);
        Operand::Const(Const::Void)
    }

    /// `__ref_id(x)`: an object's or array's identity.
    fn ref_id(&mut self, x: Operand, span: Span) -> Operand {
        let dest = Place::local(self.temp(Ty::INT));
        let next = self.new_block();
        let loc = self.loc(span);
        self.terminate(Terminator::Call {
            callee: Callee::Builtin(Builtin::RefId),
            args: vec![x],
            dest: Some(dest.clone()),
            next,
            loc,
        });
        self.switch_to(next);
        Operand::Copy(dest)
    }

    /// Stores an operand in a fresh place (so its parts can be projected).
    fn in_place(&mut self, v: Operand, t: &Ty, span: Span) -> Place {
        if let Operand::Copy(p) = &v {
            return p.clone();
        }
        let p = Place::local(self.temp(t.clone()));
        self.assign(p.clone(), Rvalue::Use(v), span);
        p
    }

    /// `compareTo` derived field by field: -1, 0 or 1 (`i32`).
    fn compare_values(&mut self, a: Operand, b: Operand, t: &Ty, span: Span) -> Operand {
        let res = Place::local(self.temp(Ty::Int(IntTy::I32)));
        self.assign(
            res.clone(),
            Rvalue::Use(Operand::Const(Const::Int(0, IntTy::I32))),
            span,
        );
        let done = self.new_block();
        let pa = self.in_place(a, t, span);
        let pb = self.in_place(b, t, span);
        self.cmp_into(&res, &pa, &pb, t, done, span);
        self.terminate(Terminator::Goto(done));
        self.switch_to(done);
        Operand::Copy(res)
    }

    /// Sets `res` and jumps to `done` if `a` and `b` differ in order; falls through if equal.
    fn cmp_into(&mut self, res: &Place, a: &Place, b: &Place, t: &Ty, done: BlockId, span: Span) {
        let set = |c: &mut Self, v: i128| {
            c.assign(
                res.clone(),
                Rvalue::Use(Operand::Const(Const::Int(v, IntTy::I32))),
                span,
            );
            c.terminate(Terminator::Goto(done));
        };
        let branch = |c: &mut Self, cond: Operand| -> BlockId {
            let yes = c.new_block();
            let no = c.new_block();
            c.terminate(Terminator::Branch {
                cond,
                then: yes,
                else_: no,
            });
            c.switch_to(yes);
            no
        };
        let te = t.erase();
        match &te {
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str => {
                let lt = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Lt,
                        Operand::Copy(a.clone()),
                        Operand::Copy(b.clone()),
                    ),
                    Ty::Bool,
                    span,
                );
                let no = branch(self, lt);
                set(self, -1);
                self.switch_to(no);
                let gt = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Gt,
                        Operand::Copy(a.clone()),
                        Operand::Copy(b.clone()),
                    ),
                    Ty::Bool,
                    span,
                );
                let no = branch(self, gt);
                set(self, 1);
                self.switch_to(no);
            }
            Ty::Bool => {
                // false < true
                let ne = self.rvalue_to_temp(
                    Rvalue::Binary(
                        mir::BinOp::Ne,
                        Operand::Copy(a.clone()),
                        Operand::Copy(b.clone()),
                    ),
                    Ty::Bool,
                    span,
                );
                let same = branch(self, ne);
                let a_false = branch(self, Operand::Copy(a.clone()));
                set(self, 1);
                self.switch_to(a_false);
                set(self, -1);
                self.switch_to(same);
            }
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                let def = self.cx.program.struct_def(*sid);
                if let Some(m) = def.method("compareTo") {
                    let recv = self.receiver(a, &te, span);
                    let c = self.call_fn_value(
                        m,
                        vec![recv, Operand::Copy(b.clone())],
                        Ty::Int(IntTy::I32),
                        span,
                    );
                    let ne = self.rvalue_to_temp(
                        Rvalue::Binary(
                            mir::BinOp::Ne,
                            c.clone(),
                            Operand::Const(Const::Int(0, IntTy::I32)),
                        ),
                        Ty::Bool,
                        span,
                    );
                    let no = branch(self, ne);
                    self.assign(res.clone(), Rvalue::Use(c), span);
                    self.terminate(Terminator::Goto(done));
                    self.switch_to(no);
                    return;
                }
                let owner = Ty::type_owner(*sid);
                let fields: Vec<Ty> = def.fields.iter().map(|f| f.ty.subst(owner, args)).collect();
                for (i, ft) in fields.iter().enumerate() {
                    self.cmp_into(res, &a.field(i as u32), &b.field(i as u32), ft, done, span);
                }
            }
            Ty::Tuple(ts) => {
                for (i, ft) in ts.iter().enumerate() {
                    self.cmp_into(res, &a.field(i as u32), &b.field(i as u32), ft, done, span);
                }
            }
            Ty::Range(it) => {
                for i in 0..3 {
                    self.cmp_into(res, &a.field(i), &b.field(i), &Ty::Int(*it), done, span);
                }
            }
            Ty::Fixed(et, n) => {
                for i in 0..*n {
                    let k = self.const_index(i as i128, span);
                    self.cmp_into(res, &a.index(k), &b.index(k), et, done, span);
                }
            }
            Ty::Enum(eid, _, eargs) => {
                let u32t = Ty::Int(IntTy::U32);
                let ta = Place::local(self.temp(u32t.clone()));
                let tb = Place::local(self.temp(u32t.clone()));
                self.assign(ta.clone(), Rvalue::Tag(Operand::Copy(a.clone())), span);
                self.assign(tb.clone(), Rvalue::Tag(Operand::Copy(b.clone())), span);
                self.cmp_into(res, &ta, &tb, &u32t, done, span);
                let variants: Vec<Vec<Ty>> = self
                    .cx
                    .program
                    .enum_def(*eid)
                    .variants
                    .iter()
                    .map(|v| {
                        v.fields
                            .iter()
                            .map(|f| f.ty.subst(Ty::enum_owner(*eid), eargs))
                            .collect()
                    })
                    .collect();
                let after = self.new_block();
                for (vi, fields) in variants.iter().enumerate() {
                    if fields.is_empty() {
                        continue;
                    }
                    let is_v = self.rvalue_to_temp(
                        Rvalue::Binary(
                            mir::BinOp::Eq,
                            Operand::Copy(ta.clone()),
                            Operand::Const(Const::Int(vi as i128, IntTy::U32)),
                        ),
                        Ty::Bool,
                        span,
                    );
                    let no = branch(self, is_v);
                    for (i, ft) in fields.iter().enumerate() {
                        let (fa, fb) = (
                            a.variant_field(vi as u32, i as u32),
                            b.variant_field(vi as u32, i as u32),
                        );
                        self.cmp_into(res, &fa, &fb, ft, done, span);
                    }
                    self.terminate(Terminator::Goto(after));
                    self.switch_to(no);
                }
                self.terminate(Terminator::Goto(after));
                self.switch_to(after);
            }
            Ty::Nullable(inner) => {
                // null sorts first.
                let na =
                    self.rvalue_to_temp(Rvalue::IsNull(Operand::Copy(a.clone())), Ty::Bool, span);
                let nb =
                    self.rvalue_to_temp(Rvalue::IsNull(Operand::Copy(b.clone())), Ty::Bool, span);
                let a_some = branch(self, na);
                let both_null_no = branch(self, nb.clone());
                // a null, b null: equal
                self.terminate(Terminator::Goto(done));
                self.switch_to(both_null_no);
                set(self, -1);
                self.switch_to(a_some);
                let both_some = branch(self, nb);
                set(self, 1);
                self.switch_to(both_some);
                self.cmp_into(res, &a.payload(), &b.payload(), inner, done, span);
            }
            _ => {}
        }
    }

    /// `hashCode` derived field by field.
    fn hash_value(&mut self, v: Operand, t: &Ty, span: Span) -> Operand {
        let u64t = Ty::Int(IntTy::U64);
        let te = t.erase();
        match &te {
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Str | Ty::Bool => {
                self.rvalue_to_temp(Rvalue::Hash(v), u64t, span)
            }
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                let def = self.cx.program.struct_def(*sid);
                if let Some(m) = def.method("hashCode") {
                    let p = self.in_place(v, &te, span);
                    let recv = self.receiver(&p, &te, span);
                    return self.call_fn_value(m, vec![recv], u64t, span);
                }
                let owner = Ty::type_owner(*sid);
                let fields: Vec<Ty> = def.fields.iter().map(|f| f.ty.subst(owner, args)).collect();
                let p = self.in_place(v, &te, span);
                let parts: Vec<(Place, Ty)> = fields
                    .into_iter()
                    .enumerate()
                    .map(|(i, ft)| (p.field(i as u32), ft))
                    .collect();
                self.hash_parts(parts, span)
            }
            Ty::Tuple(ts) => {
                let p = self.in_place(v, &te, span);
                let parts = ts
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (p.field(i as u32), t.clone()))
                    .collect();
                self.hash_parts(parts, span)
            }
            Ty::Fixed(et, n) => {
                let p = self.in_place(v, &te, span);
                let parts = (0..*n)
                    .map(|i| {
                        let k = self.const_index(i as i128, span);
                        (p.index(k), (**et).clone())
                    })
                    .collect();
                self.hash_parts(parts, span)
            }
            Ty::Enum(eid, _, eargs) => {
                let p = self.in_place(v, &te, span);
                let res = Place::local(self.temp(u64t.clone()));
                let tag = self.rvalue_to_temp(
                    Rvalue::Tag(Operand::Copy(p.clone())),
                    Ty::Int(IntTy::U32),
                    span,
                );
                let h = self.rvalue_to_temp(Rvalue::Hash(tag.clone()), u64t.clone(), span);
                self.assign(res.clone(), Rvalue::Use(h), span);
                let variants: Vec<Vec<Ty>> = self
                    .cx
                    .program
                    .enum_def(*eid)
                    .variants
                    .iter()
                    .map(|v| {
                        v.fields
                            .iter()
                            .map(|f| f.ty.subst(Ty::enum_owner(*eid), eargs))
                            .collect()
                    })
                    .collect();
                let after = self.new_block();
                for (vi, fields) in variants.iter().enumerate() {
                    if fields.is_empty() {
                        continue;
                    }
                    let yes = self.new_block();
                    let no = self.new_block();
                    let is_v = self.rvalue_to_temp(
                        Rvalue::Binary(
                            mir::BinOp::Eq,
                            tag.clone(),
                            Operand::Const(Const::Int(vi as i128, IntTy::U32)),
                        ),
                        Ty::Bool,
                        span,
                    );
                    self.terminate(Terminator::Branch {
                        cond: is_v,
                        then: yes,
                        else_: no,
                    });
                    self.switch_to(yes);
                    for (i, ft) in fields.iter().enumerate() {
                        let fh = self.hash_value(
                            Operand::Copy(p.variant_field(vi as u32, i as u32)),
                            ft,
                            span,
                        );
                        self.assign(
                            res.clone(),
                            Rvalue::HashCombine(Operand::Copy(res.clone()), fh),
                            span,
                        );
                    }
                    self.terminate(Terminator::Goto(after));
                    self.switch_to(no);
                }
                self.terminate(Terminator::Goto(after));
                self.switch_to(after);
                Operand::Copy(res)
            }
            Ty::Nullable(inner) => {
                let p = self.in_place(v, &te, span);
                let res = Place::local(self.temp(u64t.clone()));
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Int(0, IntTy::U64))),
                    span,
                );
                let n =
                    self.rvalue_to_temp(Rvalue::IsNull(Operand::Copy(p.clone())), Ty::Bool, span);
                let (some, join) = (self.new_block(), self.new_block());
                self.terminate(Terminator::Branch {
                    cond: n,
                    then: join,
                    else_: some,
                });
                self.switch_to(some);
                let h = self.hash_value(Operand::Copy(p.payload()), inner, span);
                self.assign(res.clone(), Rvalue::Use(h), span);
                self.terminate(Terminator::Goto(join));
                self.switch_to(join);
                Operand::Copy(res)
            }
            _ => Operand::Const(Const::Int(0, IntTy::U64)),
        }
    }

    fn hash_parts(&mut self, parts: Vec<(Place, Ty)>, span: Span) -> Operand {
        let u64t = Ty::Int(IntTy::U64);
        let acc = Place::local(self.temp(u64t.clone()));
        self.assign(
            acc.clone(),
            Rvalue::Use(Operand::Const(Const::Int(
                0xcbf2_9ce4_8422_2325,
                IntTy::U64,
            ))),
            span,
        );
        for (p, t) in parts {
            let h = self.hash_value(Operand::Copy(p), &t, span);
            self.assign(
                acc.clone(),
                Rvalue::HashCombine(Operand::Copy(acc.clone()), h),
                span,
            );
        }
        Operand::Copy(acc)
    }

    /// Calls function `id` with already-evaluated arguments.
    /// The end of the entry module's code: the core library's `__runEventLoop` (timers,
    /// microtasks and promises, then the due finalization callbacks; spec §10.1, §9.3).
    fn exit_hooks(&mut self, span: Span) {
        if self.cx.inline_entry
            && let Some(i) = self
                .cx
                .program
                .fns
                .iter()
                .position(|f| f.name == "__inlineWorkerMain" && f.span.file != self.cx.file_id)
        {
            self.call_fn_value(FnId(i as u32), Vec::new(), Ty::Void, span);
        }
        let hook = self
            .cx
            .program
            .fns
            .iter()
            .position(|f| f.name == "__runEventLoop" && f.span.file != self.cx.file_id);
        if let Some(i) = hook {
            self.call_fn_value(FnId(i as u32), Vec::new(), Ty::Void, span);
        }
    }

    fn call_fn_value(&mut self, id: FnId, args: Vec<Operand>, ty: Ty, span: Span) -> Operand {
        let loc = self.loc(span);
        let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
        let next = self.new_block();
        self.terminate(Terminator::Call {
            callee: Callee::Fn(id),
            args,
            dest: dest.clone(),
            next,
            loc,
        });
        self.switch_to(next);
        if ty == Ty::Never {
            self.diverge(Terminator::Unreachable);
        }
        match dest {
            Some(p) => Operand::Copy(p),
            None => Operand::Const(Const::Void),
        }
    }

    fn call(&mut self, e: &Expr, callee: &Expr, args: &[Expr], ty: Ty) -> Operand {
        let loc = self.loc(e.span);
        if let (Some(id), ExprKind::Member { object, .. }) =
            (self.cx.types.extensions.get(&e.id).copied(), &callee.kind)
        {
            // A pikoc extension of a built-in type: the receiver is the first argument (and
            // defaulted parameters get their flags, as in any call).
            let recv = self.expr(object);
            let rt = self.ty_of(object);
            let fname = self.cx.program.func(id).name.clone();
            let mutates = matches!(
                fname.as_str(),
                "__Array_sort"
                    | "__Array_reverse"
                    | "__Array_splice"
                    | "__Array_shift"
                    | "__Array_unshift"
            );
            if !mutates {
                self.object_hook("__trackObject", recv.clone(), &rt, e.span);
            }
            let mut ops = vec![recv.clone()];
            match self.cx.types.arg_slots.get(&e.id).cloned() {
                // A rest parameter: its arguments packed into an array (slot indices count the
                // receiver).
                Some(slots)
                    if slots
                        .iter()
                        .any(|s| matches!(s, pikoc_sema::typeck::Slot::Rest(_))) =>
                {
                    let sig = self.cx.sig(id);
                    for (k, slot) in slots.iter().enumerate().skip(1) {
                        let op = match slot {
                            pikoc_sema::typeck::Slot::Arg(i) => self.expr(&args[*i - 1]),
                            pikoc_sema::typeck::Slot::Rest(is) => {
                                let pt = match self.cx.instance_args(e.id).as_ref() {
                                    Some(targs) => self.mono(&sig.params[k].subst(id.0, targs)),
                                    None => sig.params[k].clone(),
                                };
                                let elem = match &pt {
                                    Ty::Array(t) => (**t).clone(),
                                    _ => Ty::Error,
                                };
                                let vals: Vec<Operand> =
                                    is.iter().map(|i| self.expr(&args[*i - 1])).collect();
                                self.rvalue_to_temp(Rvalue::ArrayNew(elem, vals), pt, e.span)
                            }
                            _ => unreachable!("extension calls take positional arguments"),
                        };
                        ops.push(op);
                    }
                }
                _ => ops.extend(args.iter().map(|a| self.expr(a))),
            }
            let given = ops.len();
            let sig = self.cx.sig(id);
            let defaults: Vec<bool> = self
                .cx
                .program
                .func(id)
                .defaults
                .iter()
                .map(Option::is_some)
                .collect();
            for t in sig.params.iter().skip(given) {
                ops.push(Operand::Const(Const::Undef(t.clone())));
            }
            for (k, d) in defaults.iter().enumerate() {
                if *d {
                    ops.push(Operand::Const(Const::Bool(k < given)));
                }
            }
            let id = match self.cx.instance_args(e.id) {
                Some(targs) => self.cx.instance(id, vec![(id.0, targs)]),
                None => id,
            };
            let r = self.call_fn_value(id, ops, ty, e.span);
            if mutates {
                self.object_hook("__triggerObject", recv, &rt, e.span);
            }
            return r;
        }
        match &callee.kind {
            ExprKind::Member { object, .. } if self.cx.types.derived.contains_key(&e.id) => {
                let d = self.cx.types.derived[&e.id];
                let t = self.ty_of(object);
                self.derived_call(d, object, args.first(), &t, e.span)
            }
            ExprKind::Member { object, name, .. }
                if self.cx.types.param_calls.contains_key(&e.id) =>
            {
                self.param_call(e, object, name, args, ty)
            }
            ExprKind::Member { object, .. } if self.cx.types.int_ariths.contains_key(&e.id) => {
                let name = self.cx.types.int_ariths[&e.id].clone();
                self.int_arith(object, &name, &args[0], ty, e.span)
            }
            ExprKind::Member { object, .. } if self.cx.types.iface_calls.contains_key(&e.id) => {
                let slot = self.cx.types.iface_calls[&e.id];
                let decl = self
                    .cx
                    .types
                    .methods
                    .get(&e.id)
                    .copied()
                    .unwrap_or_else(|| {
                        let Ty::Iface(sid, _, _) = self.ty_of(object) else {
                            unreachable!("interface call")
                        };
                        self.cx.program.struct_def(sid).methods[slot as usize].1
                    });
                let mut ops = vec![self.expr(object)];
                ops.extend(args.iter().map(|a| self.expr(a)));
                let loc = self.loc(e.span);
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Iface { slot, decl },
                    args: ops,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                if ty == Ty::Never {
                    self.diverge(Terminator::Unreachable);
                }
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Member { object, .. }
                if self.cx.types.methods.contains_key(&e.id)
                    && matches!(self.ty_of(object), Ty::Class(..)) =>
            {
                // A class method takes the object reference itself.
                let hm = self.cx.types.methods[&e.id];
                let m = self.method_target(e, hm);
                let mut ops = vec![self.expr(object)];
                let rest = self.call_operands(e, hm, args);
                ops.extend(rest);
                match self.cx.types.virtual_calls.get(&e.id) {
                    Some(&slot) => {
                        let loc = self.loc(e.span);
                        let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                        let next = self.new_block();
                        self.terminate(Terminator::Call {
                            callee: Callee::Virtual { slot, decl: m },
                            args: ops,
                            dest: dest.clone(),
                            next,
                            loc,
                        });
                        self.switch_to(next);
                        if ty == Ty::Never {
                            self.diverge(Terminator::Unreachable);
                        }
                        match dest {
                            Some(p) => Operand::Copy(p),
                            None => Operand::Const(Const::Void),
                        }
                    }
                    None => self.call_fn_value(m, ops, ty, e.span),
                }
            }
            ExprKind::Member { object, .. } if self.cx.types.methods.contains_key(&e.id) => {
                let hm = self.cx.types.methods[&e.id];
                let m = self.method_target(e, hm);
                let recv_ty = self.ty_of(object);
                let recv = self.place_of(object);
                let (this, back) = self.struct_receiver(recv, &recv_ty, e.span);
                let mut ops = vec![this];
                let rest = self.call_operands(e, hm, args);
                ops.extend(rest);
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Fn(m),
                    args: ops,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                self.write_back(back, e.span);
                if ty == Ty::Never {
                    self.diverge(Terminator::Unreachable);
                }
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Member { object, name, .. }
                if matches!(self.ty_of(object), Ty::Ref(_))
                    && (name == "read" || name == "write") =>
            {
                let p = self.ptr_local(object);
                let target = Place {
                    base: mir::Base::Deref(p),
                    proj: Vec::new(),
                };
                if name == "read" {
                    return self.rvalue_to_temp(Rvalue::Use(Operand::Copy(target)), ty, e.span);
                }
                let v = self.expr(&args[0]);
                self.assign(target, Rvalue::Use(v), e.span);
                Operand::Const(Const::Void)
            }
            ExprKind::Member { object, name, .. }
                if matches!(self.ty_of(object), Ty::Array(_) | Ty::Range(_))
                    || (matches!(self.ty_of(object), Ty::Str) && name == "slice") =>
            {
                self.builtin_method(e, object, name, args, ty)
            }
            ExprKind::Member { object, name, .. } if name == "toString" => {
                let v = self.expr(object);
                let t = self.cx.final_ty(object.id);
                self.stringify(v, &t, e.span)
            }
            ExprKind::Fn(f) if REFLECT_FNS.contains(&self.cx.program.func(*f).name.as_str()) => {
                // Reflection (spec §11.3): metadata and accessors made for these types.
                let name = self.cx.program.func(*f).name.clone();
                let args: Vec<Operand> = self.call_operands(e, *f, args);
                let targs: Vec<Ty> = self
                    .cx
                    .types
                    .instances
                    .get(&e.id)
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                    .map(|t| self.mono(t))
                    .collect();
                if name.starts_with("__json")
                    && let Err(bad) =
                        pikoc_sema::typeck::json_ok(self.cx.program, &targs[0], &mut Vec::new())
                {
                    let what = if bad == targs[0] {
                        format!("`{bad}`")
                    } else {
                        format!("`{}` (it holds a `{bad}`)", targs[0])
                    };
                    let _ = what;
                    self.cx
                        .diags
                        .push(pikoc_sema::typeck::json_error(&targs[0], &bad, e.span));
                    return Operand::Const(Const::Undef(ty));
                }
                let what = match name.as_str() {
                    "__jsonRead" => Synth::JsonRead(targs[0].clone()),
                    "__jsonWrite" => Synth::JsonWrite(targs[0].clone()),
                    "__same" => Synth::Same(targs[0].erase()),
                    "__reflectType" | "__reflectTypeOf" => Synth::Info {
                        seen: targs[0].clone(),
                        of: targs[0].clone(),
                        file: e.span.file,
                        dynamic: name == "__reflectTypeOf",
                    },
                    "__reflectGet" => Synth::Get(targs[0].clone(), targs[1].clone()),
                    "__reflectSet" => Synth::Set(targs[0].clone(), targs[1].clone()),
                    _ => Synth::FieldShow(targs[0].clone()),
                };
                // `__reflectType<T>()` takes no value.
                let args = if name == "__reflectType" {
                    Vec::new()
                } else {
                    args
                };
                let id = self.cx.synth(what);
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Fn(id),
                    args,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Fn(_) | ExprKind::Overloaded(_) => {
                let id = &match &callee.kind {
                    ExprKind::Fn(id) => *id,
                    _ => self.cx.types.overloads[&e.id],
                };
                let mut ops: Vec<Operand> = self.call_operands(e, *id, args);
                let id = match self.cx.instance_args(e.id) {
                    Some(targs) => self.cx.instance(*id, vec![(id.0, targs)]),
                    // C's `...` (spec §12.1): a wrapper taking the extra arguments too.
                    None if let Some(extra) = self.cx.types.c_varargs.get(&e.id).cloned() => {
                        let mut tys = Vec::new();
                        for i in extra {
                            tys.push(self.mono(&self.ty_of(&args[i])));
                            ops.push(self.expr(&args[i]));
                        }
                        self.cx.synth(Synth::CVariadic(*id, tys))
                    }
                    None => *id,
                };
                let args = ops;
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Fn(id),
                    args,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                if ty == Ty::Never {
                    self.diverge(Terminator::Unreachable);
                }
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            _ if matches!(self.ty_of(callee), Ty::Ref(f) if matches!(*f, Ty::Fn(..))) => {
                // A C function pointer (spec §12.1).
                let mut ops = vec![self.expr(callee)];
                ops.extend(args.iter().map(|a| self.expr(a)));
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::CPointer,
                    args: ops,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            _ if matches!(self.ty_of(callee), Ty::Fn(..)) => {
                let f = self.expr(callee);
                let n = match self.ty_of(callee) {
                    Ty::Fn(ps, ..) => ps.len(),
                    _ => args.len(),
                };
                let mut ops = vec![f];
                ops.extend(args.iter().map(|a| self.expr(a)));
                // Left-out trailing `void` arguments.
                ops.extend((args.len()..n).map(|_| Operand::Const(Const::Void)));
                let dest = has_value(&ty).then(|| Place::local(self.temp(ty.clone())));
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Indirect,
                    args: ops,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                if ty == Ty::Never {
                    self.diverge(Terminator::Unreachable);
                }
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Builtin(b @ (Builtin::Print | Builtin::Println)) => {
                let mut ops = Vec::new();
                for a in args {
                    let v = self.expr(a);
                    let t = self.ty_of(a);
                    if self.cx.types.formattables.contains_key(&a.id) {
                        ops.push(self.string_form(v, &t, a));
                        continue;
                    }
                    let has_class = |t: &Ty| matches!(t.erase(), Ty::Class(..));
                    let with_class = matches!(&t, Ty::Union(_, ms) if ms.iter().any(has_class));
                    ops.push(
                        if with_class
                            || matches!(
                                t.erase(),
                                Ty::Nullable(_) | Ty::Class(..) | Ty::Array(_) | Ty::Tuple(_)
                            )
                        {
                            self.stringify(v, &t, a.span)
                        } else {
                            v
                        },
                    );
                }
                let args = ops;
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Builtin(*b),
                    args,
                    dest: None,
                    next,
                    loc,
                });
                self.switch_to(next);
                Operand::Const(Const::Void)
            }
            ExprKind::Builtin(Builtin::ReactivityOn) => {
                Operand::Const(Const::Bool(self.cx.types.uses_reactivity))
            }
            ExprKind::Builtin(
                b @ (Builtin::ThrownTag | Builtin::ThrownRaw | Builtin::ThrownText),
            ) => {
                let t = self.ty_of(&args[0]);
                let tag = self.cx.program.throw_tag(&t);
                if *b == Builtin::ThrownTag {
                    return Operand::Const(Const::Int(tag.unwrap_or(0) as i128, IntTy::U32));
                }
                let p = self.cx.program;
                let err = p.error_class.expect("prelude");
                let err_ty = p.struct_def(err).self_ty(err);
                if *b == Builtin::ThrownRaw {
                    // (An `Error`: itself, upcast. A throwable's or `never`'s call is in a
                    // branch that doesn't run for it.)
                    return match &t {
                        Ty::Class(..) => {
                            let v = self.expr(&args[0]);
                            let raw = Place::local(self.temp(err_ty));
                            self.assign(raw.clone(), Rvalue::Use(v), e.span);
                            Operand::Copy(raw)
                        }
                        _ => Operand::Const(Const::Undef(err_ty)),
                    };
                }
                // `__thrown_text`: a struct's `message()`, an enum's form.
                match &t {
                    Ty::Struct(sid, ..) if tag.is_some() => {
                        let v = self.expr(&args[0]);
                        let m = p
                            .struct_def(*sid)
                            .method("message")
                            .expect("checked by conformance");
                        let boxed = self.rvalue_to_temp(
                            Rvalue::BoxNew(t.clone(), v),
                            Ty::Ref(Box::new(t.clone())),
                            e.span,
                        );
                        self.call_fn_value(m, vec![boxed], Ty::Str, e.span)
                    }
                    Ty::Enum(..) if tag.is_some() => {
                        let v = self.expr(&args[0]);
                        let spec = pikoc_sema::format::parse("?").expect("valid spec");
                        self.rvalue_to_temp(Rvalue::Format(v, spec), Ty::Str, e.span)
                    }
                    _ => Operand::Const(Const::Str(String::new())),
                }
            }
            ExprKind::Builtin(Builtin::Identical) => {
                let t = self.ty_of(&args[0]);
                let a = self.expr(&args[0]);
                let b = self.expr(&args[1]);
                self.identical_values(a, b, &t, e.span)
            }
            ExprKind::Builtin(Builtin::CatchPanic) => {
                // Guard { call f; Unguard → null } with a handler that stops the panic and
                // takes its message instead of resuming.
                let f = self.expr(&args[0]);
                let res_ty = Ty::Str.nullable();
                let res = Place::local(self.temp(res_ty.clone()));
                let (body, handler, done) = (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Guard { body, handler });
                self.switch_to(body);
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Indirect,
                    args: vec![f],
                    dest: None,
                    next,
                    loc,
                });
                self.switch_to(next);
                self.unguard();
                self.assign(
                    res.clone(),
                    Rvalue::Use(Operand::Const(Const::Null(res_ty.clone()))),
                    e.span,
                );
                self.terminate(Terminator::Goto(done));
                self.switch_to(handler);
                let msg = Place::local(self.temp(Ty::Str));
                let after = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Builtin(Builtin::PanicTaken),
                    args: Vec::new(),
                    dest: Some(msg.clone()),
                    next: after,
                    loc,
                });
                self.switch_to(after);
                self.assign(
                    res.clone(),
                    Rvalue::WrapSome(Operand::Copy(msg), res_ty),
                    e.span,
                );
                self.terminate(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(res)
            }
            ExprKind::Builtin(
                b @ (Builtin::GcCollect
                | Builtin::GcCollectYoung
                | Builtin::GcPause
                | Builtin::GcResume
                | Builtin::GcDumpRoots
                | Builtin::GcStat
                | Builtin::RefId
                | Builtin::RawArenaNew
                | Builtin::RawArenaFree
                | Builtin::ClockMs
                | Builtin::ParseF64
                | Builtin::Math
                | Builtin::LoopWait
                | Builtin::WorkerOp
                | Builtin::WorkerPost
                | Builtin::WorkerError
                | Builtin::BufOp
                | Builtin::ZlibOp
                | Builtin::Io
                | Builtin::IoText
                | Builtin::ComptimeInfo
                | Builtin::ComptimeReadFile
                | Builtin::MetaEmit),
            ) => {
                let args: Vec<Operand> = args.iter().map(|a| self.expr(a)).collect();
                let dest = matches!(
                    b,
                    Builtin::GcStat
                        | Builtin::RefId
                        | Builtin::RawArenaNew
                        | Builtin::ClockMs
                        | Builtin::ParseF64
                        | Builtin::Math
                        | Builtin::WorkerOp
                        | Builtin::WorkerError
                        | Builtin::BufOp
                        | Builtin::ZlibOp
                        | Builtin::Io
                        | Builtin::IoText
                        | Builtin::ComptimeInfo
                        | Builtin::ComptimeReadFile
                )
                .then(|| {
                    let t = if matches!(
                        b,
                        Builtin::WorkerError
                            | Builtin::ComptimeInfo
                            | Builtin::ComptimeReadFile
                            | Builtin::IoText
                    ) {
                        Ty::Str
                    } else if matches!(b, Builtin::ParseF64 | Builtin::Math) {
                        Ty::Float(pikoc_sema::ty::FloatTy::F64)
                    } else {
                        Ty::INT
                    };
                    Place::local(self.temp(t))
                });
                let next = self.new_block();
                self.terminate(Terminator::Call {
                    callee: Callee::Builtin(*b),
                    args,
                    dest: dest.clone(),
                    next,
                    loc,
                });
                self.switch_to(next);
                match dest {
                    Some(p) => Operand::Copy(p),
                    None => Operand::Const(Const::Void),
                }
            }
            ExprKind::Builtin(Builtin::Assert) => {
                let c = self.expr(&args[0]);
                let ok = self.new_block();
                let fail = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: c,
                    then: ok,
                    else_: fail,
                });
                self.switch_to(fail);
                let msg = match args.get(1) {
                    Some(m) => self.expr(m),
                    None => Operand::Const(Const::Str("assertion failed".into())),
                };
                self.terminate(Terminator::Panic { msg, loc });
                self.switch_to(ok);
                Operand::Const(Const::Void)
            }
            ExprKind::Builtin(Builtin::Panic) => {
                let msg = self.expr(&args[0]);
                self.diverge(Terminator::Panic { msg, loc });
                Operand::Const(Const::Void)
            }
            _ => Operand::Const(Const::Void),
        }
    }
}

/// Whether `t` is a literal type (`1 | 2`), or an array, tuple or nullable of one: what
/// `lits_ok` looks at.
fn lits_in(t: &Ty) -> bool {
    match t {
        Ty::Lits(..) => true,
        Ty::Nullable(t) | Ty::Array(t) | Ty::Fixed(t, _) => lits_in(t),
        Ty::Tuple(ts) => ts.iter().any(lits_in),
        _ => false,
    }
}

/// Whether values of `t` hold one of a literal type (`1 | 2`), itself or in a tuple.
fn holds_lits(t: &Ty) -> bool {
    match t {
        Ty::Lits(..) => true,
        Ty::Nullable(t) => holds_lits(t),
        Ty::Tuple(ts) => ts.iter().any(holds_lits),
        _ => false,
    }
}

/// A literal pattern's value as a constant of the matched type.
fn lit_const(l: &hir::LitPat, ty: &Ty) -> Const {
    // (A member of `1 | "one"` is a literal type.)
    match (l, &ty.erase()) {
        (hir::LitPat::Int(v), Ty::Int(it)) => Const::Int(*v, *it),
        (hir::LitPat::Int(v), Ty::Float(ft)) => Const::Float(*v as f64, *ft),
        (hir::LitPat::Float(v), Ty::Float(ft)) => Const::Float(*v, *ft),
        (hir::LitPat::Str(s), Ty::Char) => Const::Char(s.chars().next().unwrap_or('\0')),
        (hir::LitPat::Str(s), _) => Const::Str(s.clone()),
        (hir::LitPat::Bool(b), _) => Const::Bool(*b),
        _ => unreachable!("type-checked literal pattern"),
    }
}

fn int_const(v: i128, ty: &Ty) -> Operand {
    match ty {
        Ty::Int(it) => Operand::Const(Const::Int(v, *it)),
        Ty::Float(ft) => Operand::Const(Const::Float(v as f64, *ft)),
        _ => Operand::Const(Const::Int(v, IntTy::I64)),
    }
}

/// `(a: i64, ...rest: string[]): bool`: method `f`'s parameters (without `this`) and result,
/// with the type arguments `args` of its type `owner` in place (reflection's
/// `MethodInfo.signature`, #56).
fn method_signature(
    program: &hir::Program,
    types: &Types,
    f: FnId,
    owner: u32,
    args: &[Ty],
) -> String {
    let func = &program.fns[f.0 as usize];
    let sig = &types.sigs[f.0 as usize];
    let n = func.params.len();
    let params: Vec<String> = func
        .params
        .iter()
        .zip(&sig.params)
        .enumerate()
        .filter(|(_, (p, _))| func.local(**p).name != "this")
        .map(|(i, (p, t))| {
            let rest = if func.rest && i + 1 == n { "..." } else { "" };
            format!("{rest}{}: {}", func.local(*p).name, t.subst(owner, args))
        })
        .collect();
    format!("({}): {}", params.join(", "), sig.ret.subst(owner, args))
}

/// Whether `t` has a string form of its own (the checker's rule for `${…}`), so an array or tuple
/// of it shows as JavaScript's `String(xs)` (#379).
fn printable(t: &Ty) -> bool {
    match t {
        Ty::Nullable(inner)
        | Ty::Lits(inner, _)
        | Ty::Distinct(_, _, inner)
        | Ty::Immutable(inner) => printable(inner),
        Ty::Union(_, ms) => ms.iter().all(printable),
        Ty::Array(e) => printable(e),
        Ty::Tuple(ts) => ts.iter().all(printable),
        _ => matches!(
            t,
            Ty::Int(_)
                | Ty::Float(_)
                | Ty::Bool
                | Ty::Char
                | Ty::Str
                | Ty::Param(..)
                | Ty::Class(..)
        ),
    }
}

/// What a global the lowering adds is for.
#[derive(Clone, PartialEq)]
enum SynthGlobal {
    /// The cached `TypeInfo` of a type seen as another from a file (#56).
    TypeInfo(Ty, Ty, pikoc_diag::FileId),
    /// Whether a top-level binding's declaration has run.
    Inited(hir::GlobalId),
}

/// The top-level bindings a function might use before their declarations run: those declared
/// after top-level code of the same file that can call functions (or in such code), and used by
/// some function. Bindings declared before any such code need no check: an imported module's code
/// runs before the importer's, so nothing else can reach them early. The second set: those
/// declared without a value (of a type that isn't nullable), checked wherever a function uses them.
fn early_globals(p: &hir::Program) -> (HashSet<hir::GlobalId>, HashSet<hir::GlobalId>) {
    fn block(b: &hir::Block, f: &mut dyn FnMut(&Expr)) {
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
    fn used(e: &Expr, out: &mut HashSet<hir::GlobalId>) {
        match &e.kind {
            ExprKind::Var(Var::Global(g))
            | ExprKind::Assign {
                target: hir::Target::Var(Var::Global(g)),
                ..
            }
            | ExprKind::IncDec {
                target: hir::Target::Var(Var::Global(g)),
                ..
            } => {
                out.insert(*g);
            }
            _ => {}
        }
        e.for_each_child(&mut |c| used(c, out));
    }
    /// Whether evaluating `e` can run a function (conservatively).
    fn runs_code(e: &Expr) -> bool {
        let here = !matches!(
            e.kind,
            ExprKind::Int(..)
                | ExprKind::Float(..)
                | ExprKind::Str(..)
                | ExprKind::Bool(..)
                | ExprKind::Null
                | ExprKind::Var(..)
                | ExprKind::Fn(..)
                | ExprKind::FnAddr(..)
                | ExprKind::Unary(..)
                | ExprKind::Binary { .. }
                | ExprKind::Assign { .. }
                | ExprKind::IncDec { .. }
                | ExprKind::Object { .. }
                | ExprKind::Array(..)
                | ExprKind::Template { .. }
                | ExprKind::Closure(..)
                | ExprKind::Range { .. }
                | ExprKind::Variant { .. }
                | ExprKind::TypeInfo { .. }
                | ExprKind::TypeValue(..)
                | ExprKind::ConstParam(..)
                | ExprKind::Comptime { .. }
                | ExprKind::As(..)
                | ExprKind::Is { .. }
                | ExprKind::TypeOf(..)
                | ExprKind::If { .. }
                | ExprKind::Block(..)
        );
        if here {
            return true;
        }
        if matches!(e.kind, ExprKind::Closure(..) | ExprKind::Comptime { .. }) {
            return false;
        }
        let mut any = false;
        e.for_each_child(&mut |c| any |= runs_code(c));
        any
    }
    let mut in_fns = HashSet::new();
    for f in p.fns.iter().filter(|f| !f.is_entry) {
        block(&f.body, &mut |e| used(e, &mut in_fns));
    }
    let mut early = HashSet::new();
    let mut late = HashSet::new();
    for f in p.fns.iter().filter(|f| f.is_entry) {
        let mut ran_code_in = HashSet::new();
        for s in &f.body.stmts {
            let (init, span) = match s {
                Stmt::Let { init, span, .. } => (init.as_ref(), *span),
                Stmt::Expr(e) => (Some(e), e.span),
            };
            // (Calls the compiler added, with an empty span: classes' static initializers,
            // which don't count.)
            if span.start != span.end && init.is_some_and(runs_code) {
                ran_code_in.insert(span.file);
            }
            if let Stmt::Let {
                var: Var::Global(g),
                ..
            } = s
                && in_fns.contains(g)
            {
                let no_value = init.is_none() && !matches!(p.global(*g).ty, Some(Ty::Nullable(_)));
                if no_value {
                    late.insert(*g);
                }
                if no_value || ran_code_in.contains(&span.file) {
                    early.insert(*g);
                }
            }
        }
    }
    (early, late)
}
