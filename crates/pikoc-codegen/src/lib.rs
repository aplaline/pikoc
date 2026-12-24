//! LLVM code generation for pikoc (via inkwell).
//!
//! Every MIR local becomes an `alloca` (LLVM's mem2reg cleans this up when optimizing).
//! Integer arithmetic uses the `llvm.*.with.overflow` intrinsics and branches to a call to
//! `pikoc_panic` on overflow; division, shifts and conversions get explicit checks. Strings are
//! pointers to the runtime's `PikocStr`; literals are writable globals with the same layout.
//!
//! Functions are named `pikoc.<name>` with internal linkage, so user names never clash with C
//! symbols; the entry function is the external `pikoc_entry` that the runtime's `main` calls.
//!
//! GC support (shadow-stack frames, type maps, safepoints, write barriers) is in [`gc`].

pub mod wasmgc;
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::debug_info::{AsDIScope, DIFlagsConstants};
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, IntType};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, GlobalValue, IntValue,
    PointerValue,
};
use inkwell::{AddressSpace, FloatPredicate, IntPredicate, OptimizationLevel};
use pikoc_mir::mir::{
    self, Base, BinOp, BlockId, Callee, Const, Loc, Operand, Place, Program, Proj, Rvalue,
    Terminator, UnOp, panics,
};
use pikoc_sema::format::{Align, FormatSpec, Kind, Sign};
use pikoc_sema::hir::Builtin;
use pikoc_sema::{FloatTy, IntTy, Ty};
use std::collections::HashMap;
use std::path::Path;

mod gc;

/// Code generation settings.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub optimize: bool,
    /// Emit DWARF debug info: line tables (spec §14.5).
    pub debug: bool,
    /// The LLVM triple to compile for; `None` is the host's (for its architecture's baseline CPU).
    pub triple: Option<&'static str>,
}

/// The textual LLVM IR for `program` (`pikoc build --emit llvm-ir`).
pub fn emit_llvm_ir(program: &Program) -> String {
    let cx = Context::create();
    let m = generate(&cx, program, Setjmp::Posix, 8, false, false);
    m.print_to_string().to_string()
}

/// Compiles `program` to a native object file for the host or `opts.triple`.
pub fn emit_object(program: &Program, path: &Path, opts: Options) -> Result<(), String> {
    emit_object_with(program, path, opts, None)
}

/// [`emit_object`], with LLVM bitcode linked into the module first: the C shims clang made
/// for externs that pass structs by value (decision 330).
pub fn emit_object_with(
    program: &Program,
    path: &Path,
    opts: Options,
    bitcode: Option<&Path>,
) -> Result<(), String> {
    with_module_and(program, opts, bitcode, |tm, m| {
        tm.write_to_file(m, FileType::Object, path)
            .map_err(|e| e.to_string())
    })
}

/// The textual LLVM IR of `program` as compiled for the host or `opts.triple` (`pikoc build
/// --emit llvm-ir --target …`).
pub fn emit_llvm_ir_for(program: &Program, opts: Options) -> Result<String, String> {
    with_module(program, opts, |_, m| Ok(m.print_to_string().to_string()))
}

/// The CPU a binary for `triple` is compiled for: the architecture's baseline (`x86-64`, else
/// LLVM's `generic`), so it runs on every machine of that architecture.
fn baseline_cpu(triple: &str) -> &'static str {
    if triple.starts_with("x86_64") {
        "x86-64"
    } else {
        "generic"
    }
}

/// The triple, CPU and features to compile for: `triple`, or the host's triple, always with the
/// architecture's baseline CPU (never this machine's own: #117).
fn machine_spec(
    triple: Option<&'static str>,
) -> Result<(inkwell::targets::TargetTriple, String, String), String> {
    Ok(match triple {
        None => {
            Target::initialize_native(&InitializationConfig::default())?;
            let triple = TargetMachine::get_default_triple();
            // The architecture's baseline, not this machine's CPU: a binary built here must run
            // on any machine of its triple (#117; with the host's features it could SIGILL).
            let cpu = baseline_cpu(&triple.as_str().to_string_lossy());
            (triple, cpu.to_string(), String::new())
        }
        Some(t) => {
            Target::initialize_all(&InitializationConfig::default());
            // The baseline CPU, so the binary runs on any machine of the architecture.
            let cpu = baseline_cpu(t);
            // wasm: `try` and panics are setjmp/longjmp, lowered to Wasm exception handling
            // (the final, exnref form), as the runtime's C is.
            let features = if t.starts_with("wasm32") {
                wasm_sjlj();
                // (Guaranteed tail calls too: wasmtime has them.)
                "+exception-handling,+tail-call"
            } else {
                ""
            };
            (
                inkwell::targets::TargetTriple::create(t),
                cpu.to_string(),
                features.to_string(),
            )
        }
    })
}

/// Builds `program`'s module for the host or `opts.triple` (verified, optimized when asked)
/// and hands it to `f` with the target machine.
fn with_module<R>(
    program: &Program,
    opts: Options,
    then: impl FnOnce(&TargetMachine, &Module) -> Result<R, String>,
) -> Result<R, String> {
    with_module_and(program, opts, None, then)
}

fn with_module_and<R>(
    program: &Program,
    opts: Options,
    bitcode: Option<&Path>,
    then: impl FnOnce(&TargetMachine, &Module) -> Result<R, String>,
) -> Result<R, String> {
    let (triple, cpu, features) = machine_spec(opts.triple)?;
    let target = Target::from_triple(&triple).map_err(|e| e.to_string())?;
    let level = if opts.optimize {
        OptimizationLevel::Default
    } else {
        OptimizationLevel::None
    };
    let tm = target
        .create_target_machine(
            &triple,
            &cpu,
            &features,
            level,
            // (PIC on wasm is the dynamic-linking ABI, which programs don't use.)
            if triple.as_str().to_string_lossy().starts_with("wasm32") {
                RelocMode::Static
            } else {
                RelocMode::PIC
            },
            CodeModel::Default,
        )
        .ok_or("cannot create an LLVM target machine")?;
    let cx = Context::create();
    let t = triple.as_str().to_string_lossy();
    let setjmp = if !t.contains("windows") {
        Setjmp::Posix
    } else if t.starts_with("x86_64") {
        Setjmp::Ucrt
    } else {
        Setjmp::Mingw
    };
    let ptr = if t.starts_with("wasm32") { 4 } else { 8 };
    let m = generate(&cx, program, setjmp, ptr, opts.debug, opts.optimize);
    if let Some(bc) = bitcode {
        let other = Module::parse_bitcode_from_path(bc, &cx)
            .map_err(|e| format!("cannot read {}: {e}", bc.display()))?;
        // (The same target; clang's triple may be spelled differently.)
        other.set_triple(&triple);
        other.set_data_layout(&tm.get_target_data().get_data_layout());
        m.link_in_module(other)
            .map_err(|e| format!("linking the C shims failed: {e}"))?;
    }
    // Frame pointers let a panic walk the stack; debug builds also export pikoc's functions, so
    // the trace can name every frame (`dladdr`).
    let mut f = m.get_first_function();
    while let Some(func) = f {
        if func.count_basic_blocks() > 0 {
            func.add_attribute(
                inkwell::attributes::AttributeLoc::Function,
                cx.create_string_attribute("frame-pointer", "all"),
            );
            if !features.is_empty() {
                // (wasm's setjmp lowering checks each function's own features.)
                func.add_attribute(
                    inkwell::attributes::AttributeLoc::Function,
                    cx.create_string_attribute("target-features", &features),
                );
            }
        }
        if !opts.optimize && func.get_name().to_bytes().starts_with(b"pikoc.") {
            func.set_linkage(Linkage::External);
        }
        f = func.get_next_function();
    }
    m.set_triple(&triple);
    m.set_data_layout(&tm.get_target_data().get_data_layout());
    m.verify()
        .map_err(|e| format!("LLVM verification failed:\n{}", e.to_string()))?;
    if opts.optimize {
        m.run_passes(
            "default<O2>",
            &tm,
            inkwell::passes::PassBuilderOptions::create(),
        )
        .map_err(|e| e.to_string())?;
    }
    then(&tm, &m)
}

/// LLVM's options for setjmp/longjmp on wasm (as clang's `-mllvm` flags for the runtime), set
/// before every wasm compile: the in-process lld resets every option to its default at each
/// link, so they don't stay set (callers keep links off meanwhile: `pikoc_lld::lock`). A second
/// parse without a link between is rejected by LLVM, but then the values are still set.
fn wasm_sjlj() {
    {
        let args: Vec<std::ffi::CString> =
            ["pikoc", "-wasm-enable-sjlj", "-wasm-use-legacy-eh=false"]
                .iter()
                .map(|a| std::ffi::CString::new(*a).expect("no NUL"))
                .collect();
        let ptrs: Vec<*const std::ffi::c_char> = args.iter().map(|a| a.as_ptr()).collect();
        // SAFETY: `ptrs` points at NUL-terminated strings that outlive the call; LLVM copies
        // what it keeps.
        unsafe {
            inkwell::llvm_sys::support::LLVMParseCommandLineOptions(
                ptrs.len() as i32,
                ptrs.as_ptr(),
                c"".as_ptr(),
            );
        }
    }
}

/// Which setjmp `try` regions call: one whose longjmp (the runtime's `pikoc_longjmp`) jumps
/// without unwinding or restoring signal masks.
#[derive(Clone, Copy, PartialEq)]
enum Setjmp {
    /// `_setjmp`.
    Posix,
    /// x64 Windows: the UCRT's setjmp with no frame (its longjmp then doesn't unwind).
    Ucrt,
    /// arm64 Windows, where the UCRT's longjmp always unwinds (and fails on frames without
    /// unwind tables): MinGW's `__mingw_setjmp`.
    Mingw,
}

/// `ptr`: the target's pointer size in bytes.
fn generate<'ctx>(
    cx: &'ctx Context,
    program: &Program,
    setjmp: Setjmp,
    ptr: u64,
    debug: bool,
    release: bool,
) -> Module<'ctx> {
    let m = cx.create_module(&program.file);
    if release {
        // Release traces print offsets for `pikoc symbolize` even where the executable keeps
        // its symbols (macOS): the runtime's weak `pikoc_release_trace` is 0 otherwise.
        let g = m.add_global(cx.i32_type(), None, "pikoc_release_trace");
        g.set_initializer(&cx.i32_type().const_int(1, false));
    }
    let dbg = (debug && !program.sources.is_empty()).then(|| Dbg::new(&m, program));
    let mut g = Gen {
        cx,
        m,
        b: cx.create_builder(),
        p: program,
        fns: Vec::new(),
        globals: Vec::new(),
        cstrings: HashMap::new(),
        files: HashMap::new(),
        track: false,
        structs: Vec::new(),
        enums: Vec::new(),
        debug_fns: HashMap::new(),
        enum_eq_fns: HashMap::new(),
        class_infos: Vec::new(),
        generic_structs: Default::default(),
        itables: Vec::new(),
        exception: None,
        layouts: Default::default(),
        setjmp,
        ptr,
        dbg,
    };
    // Struct types first (named, so they can refer to each other), then their bodies.
    g.structs = program
        .structs
        .iter()
        .map(|s| cx.opaque_struct_type(&format!("pikoc.{}", s.name)))
        .collect();
    g.enums = program
        .enums
        .iter()
        .map(|e| cx.opaque_struct_type(&format!("pikoc.enum.{}", e.name)))
        .collect();
    for (i, s) in program.structs.iter().enumerate() {
        let mut fields: Vec<BasicTypeEnum> = s.fields.iter().filter_map(|(_, t)| g.ty(t)).collect();
        if s.is_class {
            // Objects start with a header word (the class's metadata, from P3.10 on).
            fields.insert(0, g.ptr().into());
        }
        g.structs[i].set_body(&fields, false);
    }
    // An enum is `{ i32 tag, [k x i64] payload }`, the payload big enough for every variant.
    for (i, e) in program.enums.iter().enumerate() {
        let words = e
            .variants
            .iter()
            .map(|v| {
                let parts: Vec<(u64, u64)> =
                    v.fields.iter().map(|(_, t)| g.size_align(t)).collect();
                struct_layout(&parts).0.div_ceil(8)
            })
            .max()
            .unwrap_or(0);
        let tag = cx.i32_type().into();
        if words == 0 {
            g.enums[i].set_body(&[tag], false);
        } else {
            let payload = cx.i64_type().array_type(words as u32).into();
            g.enums[i].set_body(&[tag, payload], false);
        }
    }
    g.declare();
    g.debug_shadows();
    g.class_infos();
    let live = pikoc_mir::mir::live_functions(program);
    for (i, l) in live.iter().enumerate() {
        if !*l {
            continue;
        }
        match program.externs.iter().find(|(f, _)| f.0 as usize == i) {
            Some((_, symbol)) => {
                let fixed = program
                    .c_variadic
                    .iter()
                    .find(|(f, _)| f.0 as usize == i)
                    .map(|(_, n)| *n);
                g.extern_body(i, symbol, fixed)
            }
            None => g.function(i),
        }
    }
    // Unreachable functions (the core library's unused code) are dropped.
    for (i, l) in live.iter().enumerate() {
        if !*l {
            // SAFETY: nothing references an unreachable function.
            unsafe { g.fns[i].delete() };
        }
    }
    g.register_gc_globals();
    g.worker_main();
    g.describe_globals();
    if let Some(d) = &g.dbg {
        d.di.finalize();
        let flag = |v: u64| cx.i32_type().const_int(v, false);
        let warn = inkwell::module::FlagBehavior::Warning;
        g.m.add_basic_value_flag("Debug Info Version", warn, flag(3));
        g.m.add_basic_value_flag("Dwarf Version", warn, flag(4));
    }
    g.m
}

/// Debug info being built (spec §14.5): the compile unit, a file per source, and the function
/// being emitted with its current location.
/// Fixed arrays up to this long compare element by element, inline; longer ones in a loop.
const FIXED_EQ_UNROLL: u64 = 8;

struct Dbg<'ctx> {
    di: inkwell::debug_info::DebugInfoBuilder<'ctx>,
    files: Vec<inkwell::debug_info::DIFile<'ctx>>,
    /// The function being emitted: its subprogram and the file its locations are in.
    sub: Option<(inkwell::debug_info::DISubprogram<'ctx>, u32)>,
    loc: Option<inkwell::debug_info::DILocation<'ctx>>,
    /// The function's first line (its variables are declared there).
    line: u32,
    /// Debug types by pikoc type, and those being described (a recursive type refers to a
    /// declaration of itself).
    types: HashMap<Ty, inkwell::debug_info::DIType<'ctx>>,
    building: std::collections::HashSet<Ty>,
    /// For references (strings, arrays, objects): the type of what they point to.
    pointees: HashMap<Ty, inkwell::debug_info::DIType<'ctx>>,
    /// Per thread-local global (by index): a plain global the main thread stores its copy's
    /// address in (DWARF can't locate thread-locals on every target).
    shadows: HashMap<usize, GlobalValue<'ctx>>,
}

impl<'ctx> Dbg<'ctx> {
    fn new(m: &Module<'ctx>, p: &Program) -> Dbg<'ctx> {
        let split = |path: &str| {
            let p = Path::new(path);
            let dir = p
                .parent()
                .map(|d| d.display().to_string())
                .unwrap_or_default();
            let name = p
                .file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_default();
            (name, dir)
        };
        let entry = p
            .sources
            .first()
            .map(|s| s.path.as_str())
            .unwrap_or(&p.file);
        let (name, dir) = split(entry);
        let (di, _cu) = m.create_debug_info_builder(
            true,
            // (lldb knows C: its expressions and formatters work on pikoc's C-like layouts.)
            inkwell::debug_info::DWARFSourceLanguage::C,
            &name,
            &dir,
            concat!("pikoc ", env!("CARGO_PKG_VERSION")),
            false,
            "",
            0,
            "",
            inkwell::debug_info::DWARFEmissionKind::Full,
            0,
            false,
            false,
            "",
            "",
        );
        let files = p
            .sources
            .iter()
            .map(|s| {
                let (name, dir) = split(&s.path);
                di.create_file(&name, &dir)
            })
            .collect();
        Dbg {
            di,
            files,
            sub: None,
            loc: None,
            line: 0,
            types: HashMap::new(),
            building: Default::default(),
            pointees: HashMap::new(),
            shadows: HashMap::new(),
        }
    }
}

struct Gen<'ctx, 'p> {
    setjmp: Setjmp,
    /// The target's pointer size in bytes (layouts: `Program::size_align_with`).
    ptr: u64,
    cx: &'ctx Context,
    m: Module<'ctx>,
    b: Builder<'ctx>,
    p: &'p Program,
    fns: Vec<FunctionValue<'ctx>>,
    globals: Vec<Option<GlobalValue<'ctx>>>,
    cstrings: HashMap<String, GlobalValue<'ctx>>,
    /// The panic location files' names, by `Loc::file`.
    files: HashMap<u32, GlobalValue<'ctx>>,
    /// The function being generated is library code (`Function::track_caller`): its panics
    /// report the call site the program's code stored (decision 322).
    track: bool,
    /// LLVM struct types, by `StructId`.
    structs: Vec<inkwell::types::StructType<'ctx>>,
    /// Generated `${v:?}` helpers, by type.
    debug_fns: HashMap<Ty, FunctionValue<'ctx>>,
    /// LLVM enum types, by `EnumId`.
    enums: Vec<inkwell::types::StructType<'ctx>>,
    /// Generated `==` helpers for enums, by `EnumId`.
    /// Equality functions of generic enum instances (#51), by type.
    enum_eq_fns: HashMap<Ty, FunctionValue<'ctx>>,
    /// Per class: `{ ptr base_info, [n x ptr] vtable }`, which object headers point to.
    class_infos: Vec<Option<GlobalValue<'ctx>>>,
    /// The pending exception (null when none); created when first used.
    exception: Option<GlobalValue<'ctx>>,
    /// LLVM types of instantiated generic structs and classes.
    generic_structs: std::cell::RefCell<HashMap<Ty, inkwell::types::StructType<'ctx>>>,
    /// Interface method tables, by itable index.
    itables: Vec<PointerValue<'ctx>>,
    /// `PikocLayout` constants by type (`true`: a class's objects).
    layouts: std::cell::RefCell<HashMap<(Ty, bool), PointerValue<'ctx>>>,
    /// Debug info, in debug builds.
    dbg: Option<Dbg<'ctx>>,
}

/// A variant's name, fields and whether it was declared with parentheses.
type VariantInfo = (String, Vec<(String, Ty)>, bool);

/// Size and alignment of a C-layout struct with these parts.
use pikoc_mir::mir::struct_layout;

/// Per-function state.
struct FnCx<'ctx, 'p> {
    func: &'p pikoc_mir::mir::Function,
    llfn: FunctionValue<'ctx>,
    locals: Vec<Option<PointerValue<'ctx>>>,
    blocks: Vec<BasicBlock<'ctx>>,
    /// The shadow-stack frame, when locals hold references.
    frame: Option<(PointerValue<'ctx>, inkwell::types::StructType<'ctx>)>,
    /// The type of the place the statement being compiled assigns (a generic enum's
    /// `Rvalue::Variant` takes its layout from it, #51).
    dest: Option<Ty>,
    /// Where a tail call leaves its callee and arguments, in a body that can't make it itself
    /// (see [`Gen::tail_calls_outside`]).
    tails: Option<Tails<'ctx>>,
}

/// The tail calls of a function whose body is a function of its own: `{ which, args… }`, `which`
/// being the callee's index in `callees` plus 1 (0: the body returned), and each callee with the
/// field its arguments start at.
#[derive(Clone)]
struct Tails<'ctx> {
    out: PointerValue<'ctx>,
    ty: inkwell::types::StructType<'ctx>,
    callees: Vec<(u32, u32)>,
}

impl<'ctx> Gen<'ctx, '_> {
    // ------------------------------------------------------------ types

    fn ty(&self, t: &Ty) -> Option<BasicTypeEnum<'ctx>> {
        Some(match t {
            Ty::Int(it) => self.int_ty(it.bits()).into(),
            Ty::Float(FloatTy::F32) => self.cx.f32_type().into(),
            Ty::Float(FloatTy::F64) => self.cx.f64_type().into(),
            Ty::Bool => self.cx.bool_type().into(),
            Ty::Char => self.cx.i32_type().into(),
            Ty::Str | Ty::Ref(_) | Ty::Array(_) | Ty::Class(..) => self.ptr().into(),
            // `{ fn, env }`, like an interface value.
            Ty::Iface(..) | Ty::Fn(..) => self.iface_ty().into(),
            // `{ tag, payload }` (#53).
            Ty::Unknown => self
                .cx
                .struct_type(&[self.cx.i32_type().into(), self.ptr().into()], false)
                .into(),
            Ty::Struct(sid, _, args) if args.is_empty() => self.structs[sid.0 as usize].into(),
            Ty::Struct(..) => self.struct_llty(t).into(),
            Ty::Enum(..) => self.enum_llty(t).into(),
            Ty::Fixed(e, n) => self.elem_ty(e).array_type(*n as u32).into(),
            Ty::Tuple(ts) => {
                let fields: Vec<BasicTypeEnum> = ts.iter().map(|t| self.elem_ty(t)).collect();
                self.cx.struct_type(&fields, false).into()
            }
            Ty::Range(it) => {
                let t = self.int_ty(it.bits());
                self.cx
                    .struct_type(&[t.into(), t.into(), t.into()], false)
                    .into()
            }
            // A reference type's null is the null pointer; values get a presence flag.
            Ty::Nullable(t) if t.is_ref() => self.ptr().into(),
            Ty::Nullable(t) => {
                let inner = self.elem_ty(t);
                self.cx
                    .struct_type(&[self.cx.bool_type().into(), inner], false)
                    .into()
            }
            Ty::Lits(..)
            | Ty::Union(..)
            | Ty::Variant(..)
            | Ty::Distinct(..)
            | Ty::Immutable(_) => {
                return self.ty(&t.erase());
            }
            // Monomorphization removed every type parameter.
            Ty::Void | Ty::Never | Ty::Error | Ty::Null | Ty::Param(..) | Ty::FixedN(..) => {
                return None;
            }
        })
    }

    /// Size and alignment in bytes, as LLVM lays the type out on 64-bit targets.
    fn size_align(&self, t: &Ty) -> (u64, u64) {
        self.p.size_align_with(t, self.ptr)
    }

    /// Whether the target has threads, so globals are per thread: not wasm32 (WASI programs
    /// are single-threaded, and LLVM miscompiles indexing into a stripped `thread_local`
    /// global there).
    fn threads(&self) -> bool {
        self.ptr == 8
    }

    /// A GEP index of the target's index width: 32 bits on wasm32, where LLVM's fast
    /// instruction selection emits invalid code for 64-bit indices into globals (clang only
    /// ever uses 32-bit ones there). Truncating keeps negative offsets right.
    fn index(&self, v: IntValue<'ctx>) -> IntValue<'ctx> {
        if self.ptr == 4 && v.get_type().get_bit_width() > 32 {
            self.b.build_int_truncate(v, self.i32(), "idx").unwrap()
        } else {
            v
        }
    }

    /// The payload layout of one variant.
    /// The fields of variant `v` of the enum type `t`, with its type arguments (#51).
    fn variant_fields(&self, t: &Ty, v: u32) -> Vec<(String, Ty)> {
        let Ty::Enum(eid, _, args) = t else {
            unreachable!("variant of {t}")
        };
        let owner = Ty::enum_owner(*eid);
        self.p.enum_layout(*eid).variants[v as usize]
            .fields
            .iter()
            .map(|(n, f)| (n.clone(), f.subst(owner, args)))
            .collect()
    }

    fn variant_struct(&self, t: &Ty, v: u32) -> inkwell::types::StructType<'ctx> {
        let fields: Vec<BasicTypeEnum> = self
            .variant_fields(t, v)
            .iter()
            .map(|(_, t)| self.elem_ty(t))
            .collect();
        self.cx.struct_type(&fields, false)
    }

    /// The LLVM type of the enum type `t`: `{ i32 tag, [k x i64] payload }`, one per instance
    /// of a generic enum (#51).
    fn enum_llty(&self, t: &Ty) -> inkwell::types::StructType<'ctx> {
        let Ty::Enum(eid, _, args) = t else {
            unreachable!("enum type of {t}")
        };
        if args.is_empty() {
            return self.enums[eid.0 as usize];
        }
        if let Some(st) = self.generic_structs.borrow().get(t) {
            return *st;
        }
        let st = self.cx.opaque_struct_type(&format!("pikoc.enum.{t}"));
        self.generic_structs.borrow_mut().insert(t.clone(), st);
        let n = self.p.enum_layout(*eid).variants.len();
        let words = (0..n as u32)
            .map(|v| {
                let parts: Vec<(u64, u64)> = self
                    .variant_fields(t, v)
                    .iter()
                    .map(|(_, f)| self.size_align(f))
                    .collect();
                struct_layout(&parts).0.div_ceil(8)
            })
            .max()
            .unwrap_or(0);
        let tag = self.cx.i32_type().into();
        if words == 0 {
            st.set_body(&[tag], false);
        } else {
            let payload = self.cx.i64_type().array_type(words as u32).into();
            st.set_body(&[tag, payload], false);
        }
        st
    }

    /// A pointer to field `i` of variant `v` inside the enum value (of type `t`) at `ptr`.
    fn variant_field_ptr(
        &self,
        t: &Ty,
        v: u32,
        i: u32,
        ptr: PointerValue<'ctx>,
    ) -> PointerValue<'ctx> {
        let et = self.enum_llty(t);
        let payload = self.b.build_struct_gep(et, ptr, 1, "payload").unwrap();
        self.b
            .build_struct_gep(self.variant_struct(t, v), payload, i, "")
            .unwrap()
    }

    /// The LLVM struct type of a struct or class type (a class's object, with its header):
    /// one per instantiation of a generic type.
    fn struct_llty(&self, t: &Ty) -> inkwell::types::StructType<'ctx> {
        let (sid, args) = match t {
            Ty::Struct(s, _, a) | Ty::Class(s, _, a) => (*s, a),
            other => unreachable!("struct type of {other}"),
        };
        if args.is_empty() {
            return self.structs[sid.0 as usize];
        }
        if let Some(st) = self.generic_structs.borrow().get(t) {
            return *st;
        }
        let layout = self.p.layout(sid);
        let st = self.cx.opaque_struct_type(&format!("pikoc.{t}"));
        self.generic_structs.borrow_mut().insert(t.clone(), st);
        let owner = Ty::type_owner(sid);
        let mut fields: Vec<BasicTypeEnum> = layout
            .fields
            .iter()
            .filter_map(|(_, f)| self.ty(&f.subst(owner, args)))
            .collect();
        if layout.is_class {
            fields.insert(0, self.ptr().into());
        }
        st.set_body(&fields, false);
        st
    }

    /// The type of an element or tuple part (a placeholder byte for types without values).
    fn elem_ty(&self, t: &Ty) -> BasicTypeEnum<'ctx> {
        self.ty(t).unwrap_or_else(|| self.cx.i8_type().into())
    }

    /// The `PikocArray` header: `{ len, cap, data }`.
    fn array_header(&self) -> inkwell::types::StructType<'ctx> {
        let i64t = self.i64();
        self.cx
            .struct_type(&[i64t.into(), i64t.into(), self.ptr().into()], false)
    }

    /// `a.len` of a `PikocArray*`.
    fn array_len(&self, a: PointerValue<'ctx>) -> IntValue<'ctx> {
        let p = self
            .b
            .build_struct_gep(self.array_header(), a, 0, "len")
            .unwrap();
        self.b
            .build_load(self.i64(), p, "")
            .unwrap()
            .into_int_value()
    }

    /// `a.data` of a `PikocArray*`.
    fn array_data(&self, a: PointerValue<'ctx>) -> PointerValue<'ctx> {
        let p = self
            .b
            .build_struct_gep(self.array_header(), a, 2, "data")
            .unwrap();
        self.b
            .build_load(self.ptr(), p, "")
            .unwrap()
            .into_pointer_value()
    }

    /// A pointer to element `i` of a growable array.
    fn array_elem(
        &self,
        a: PointerValue<'ctx>,
        elem: &Ty,
        i: IntValue<'ctx>,
    ) -> PointerValue<'ctx> {
        let data = self.array_data(a);
        unsafe {
            self.b
                .build_in_bounds_gep(self.elem_ty(elem), data, &[self.index(i)], "elem")
                .unwrap()
        }
    }

    fn size_of(&self, t: &Ty) -> IntValue<'ctx> {
        self.elem_ty(t).size_of().expect("sized type")
    }

    /// A stack slot in the current function's entry block (an `alloca` inside a loop would
    /// grow the stack on every iteration).
    fn entry_alloca(&self, t: BasicTypeEnum<'ctx>, name: &str) -> PointerValue<'ctx> {
        let f = self
            .b
            .get_insert_block()
            .and_then(|b| b.get_parent())
            .expect("inside a function");
        let entry = f.get_first_basic_block().expect("entry block");
        let b = self.cx.create_builder();
        match entry.get_first_instruction() {
            Some(i) => b.position_before(&i),
            None => b.position_at_end(entry),
        }
        b.build_alloca(t, name).unwrap()
    }

    fn int_ty(&self, bits: u32) -> IntType<'ctx> {
        match bits {
            8 => self.cx.i8_type(),
            16 => self.cx.i16_type(),
            32 => self.cx.i32_type(),
            64 => self.cx.i64_type(),
            128 => self.cx.i128_type(),
            _ => unreachable!("no {bits}-bit integer type"),
        }
    }

    fn ptr(&self) -> inkwell::types::PointerType<'ctx> {
        self.cx.ptr_type(AddressSpace::default())
    }

    /// The global holding the pending exception.
    fn exception_slot(&mut self) -> inkwell::values::PointerValue<'ctx> {
        if let Some(g) = self.exception {
            return g.as_pointer_value();
        }
        let ptr = self.ptr();
        let g = self.m.add_global(ptr, None, "pikoc.exception");
        g.set_linkage(Linkage::Internal);
        g.set_thread_local(self.threads());
        g.set_initializer(&ptr.const_null());
        self.exception = Some(g);
        g.as_pointer_value()
    }

    /// The global holding the pending exception's tag.
    fn exception_tag_slot(&mut self) -> inkwell::values::PointerValue<'ctx> {
        if let Some(g) = self.m.get_global("pikoc.exception_tag") {
            return g.as_pointer_value();
        }
        let t = self.i32();
        let g = self.m.add_global(t, None, "pikoc.exception_tag");
        g.set_linkage(Linkage::Internal);
        g.set_thread_local(self.threads());
        g.set_initializer(&t.const_zero());
        g.as_pointer_value()
    }

    fn i32(&self) -> IntType<'ctx> {
        self.cx.i32_type()
    }

    fn i64(&self) -> IntType<'ctx> {
        self.cx.i64_type()
    }

    // ------------------------------------------------------------ declarations

    fn declare(&mut self) {
        for (i, f) in self.p.fns.iter().enumerate() {
            let params: Vec<BasicMetadataTypeEnum> = f
                .params
                .iter()
                .filter_map(|l| self.ty(f.local_ty(*l)))
                .map(Into::into)
                .collect();
            let fn_ty = match self.ty(&f.ret) {
                Some(t) => t.fn_type(&params, false),
                None => self.cx.void_type().fn_type(&params, false),
            };
            let is_entry = i == self.p.entry.0 as usize;
            let (name, linkage) = if is_entry {
                ("pikoc_entry".to_string(), Linkage::External)
            } else if let Some(e) = self.p.exports.iter().find(|e| e.wrapper.0 as usize == i) {
                (export_symbol(e), Linkage::External)
            } else if f.library && f.name == "__runEventLoop" {
                // The browser's runtime resumes the loop from JavaScript (`pikoc_resume`).
                ("pikoc_run_event_loop".to_string(), Linkage::External)
            } else {
                // (No `@` in a symbol: ELF reads it as a version, `<closure@12>`.)
                (
                    format!("pikoc.{}", f.name.replace('@', "#")),
                    Linkage::Internal,
                )
            };
            let func = self.m.add_function(&name, fn_ty, Some(linkage));
            if let Some(e) = self.p.exports.iter().find(|e| e.wrapper.0 as usize == i)
                && e.abi == pikoc_sema::hir::ExportAbi::C
            {
                // C passes `bool` and narrow integers extended, as for extern calls.
                let ext = |t: &Ty| match t {
                    Ty::Bool => Some("zeroext"),
                    Ty::Int(it) if it.bits() < 32 => {
                        Some(if it.signed() { "signext" } else { "zeroext" })
                    }
                    _ => None,
                };
                for (k, l) in f.params.iter().enumerate() {
                    if let Some(a) = ext(f.local_ty(*l)) {
                        let kind = inkwell::attributes::Attribute::get_named_enum_kind_id(a);
                        func.add_attribute(
                            inkwell::attributes::AttributeLoc::Param(k as u32),
                            self.cx.create_enum_attribute(kind, 0),
                        );
                    }
                }
                if let Some(a) = ext(&f.ret) {
                    let kind = inkwell::attributes::Attribute::get_named_enum_kind_id(a);
                    func.add_attribute(
                        inkwell::attributes::AttributeLoc::Return,
                        self.cx.create_enum_attribute(kind, 0),
                    );
                }
            }
            if linkage == Linkage::External && name.starts_with("pikoc_js_") {
                // (A wasm export of the browser's module.)
                let attr = self.cx.create_string_attribute("wasm-export-name", &name);
                func.add_attribute(inkwell::attributes::AttributeLoc::Function, attr);
            }
            self.fns.push(func);
        }
        for (i, gdecl) in self.p.globals.iter().enumerate() {
            let g = self.ty(&gdecl.ty).map(|t| {
                let g = self
                    .m
                    .add_global(t, None, &format!("pikoc.global.{}", gdecl.name));
                g.set_linkage(Linkage::Internal);
                // Module instances are per thread (spec §10.2).
                g.set_thread_local(self.threads());
                g.set_initializer(&t.const_zero());
                g
            });
            let _ = i;
            self.globals.push(g);
        }
    }

    /// The class metadata globals (after functions are declared, for the vtables).
    /// Only classes the live code creates or tests (and their base classes) get one, so
    /// classes nothing uses cost nothing.
    fn class_infos(&mut self) {
        let ptr = self.ptr();
        let used = used_classes(self.p);
        let mut infos = Vec::new();
        for (i, s) in self.p.structs.iter().enumerate() {
            infos.push((s.is_class && used[i]).then(|| {
                let ty = self.cx.struct_type(
                    &[
                        ptr.into(),
                        ptr.array_type(s.meta.vtable.len() as u32).into(),
                    ],
                    false,
                );
                let g = self
                    .m
                    .add_global(ty, None, &format!("pikoc.classinfo.{}", s.name));
                g.set_linkage(Linkage::Internal);
                g.set_constant(true);
                g
            }));
        }
        for (i, s) in self.p.structs.iter().enumerate() {
            let Some(g) = infos[i] else { continue };
            let base = match s.meta.base.and_then(|b| infos[b.0 as usize]) {
                Some(b) => b.as_pointer_value(),
                None => ptr.const_null(),
            };
            let slots: Vec<PointerValue> = s
                .meta
                .vtable
                .iter()
                .map(|f| self.fns[f.0 as usize].as_global_value().as_pointer_value())
                .collect();
            let value = self
                .cx
                .const_struct(&[base.into(), ptr.const_array(&slots).into()], false);
            g.set_initializer(&value);
        }
        // The runtime copies `ArrayBuffer`s' off-heap bytes in messages (spec §10.3): it
        // knows them by their class metadata.
        if let Some(i) = self
            .p
            .structs
            .iter()
            .position(|s| s.is_class && s.name == "ArrayBuffer")
            && let Some(info) = infos[i]
        {
            let g = self.m.add_global(ptr, None, "pikoc_arraybuffer_class");
            g.set_linkage(Linkage::External);
            g.set_constant(true);
            g.set_initializer(&info.as_pointer_value());
        }
        self.class_infos = infos;
        for (i, entries) in self.p.itables.iter().enumerate() {
            let slots: Vec<PointerValue> = entries
                .iter()
                .map(|f| self.fns[f.0 as usize].as_global_value().as_pointer_value())
                .collect();
            // The implementing type's `unknown` tag, then the methods, which the pointer in an
            // interface value points at (`Rvalue::IfaceToUnknown` looks before them).
            let word = if self.ptr == 4 {
                self.i32()
            } else {
                self.i64()
            };
            let tag = word.const_int(u64::from(self.p.itable_tags[i]), false);
            let table = self
                .cx
                .const_struct(&[tag.into(), ptr.const_array(&slots).into()], false);
            let g = self
                .m
                .add_global(table.get_type(), None, &format!("pikoc.itable.{i}"));
            g.set_linkage(Linkage::Internal);
            g.set_constant(true);
            g.set_initializer(&table);
            let one = self.i32().const_int(1, false);
            // (In bounds: the word after the tag, or the end of a table without methods.)
            let methods = unsafe { g.as_pointer_value().const_gep(word, &[one]) };
            self.itables.push(methods);
        }
    }

    /// An interface value's LLVM type: `{ ptr data, ptr itable }`.
    fn iface_ty(&self) -> inkwell::types::StructType<'ctx> {
        self.cx
            .struct_type(&[self.ptr().into(), self.ptr().into()], false)
    }

    /// A runtime function, declared on first use.
    fn rt(&self, name: &str) -> FunctionValue<'ctx> {
        if let Some(f) = self.m.get_function(name) {
            return f;
        }
        let (i32t, i64t, ptr, void) = (self.i32(), self.i64(), self.ptr(), self.cx.void_type());
        let fn_ty = match name {
            "pikoc_print_i64" | "pikoc_print_u64" => void.fn_type(&[i64t.into()], false),
            "pikoc_print_f64" => void.fn_type(&[self.cx.f64_type().into()], false),
            "pikoc_print_f32" => void.fn_type(&[self.cx.f32_type().into()], false),
            "pikoc_print_bool" | "pikoc_print_char" => void.fn_type(&[i32t.into()], false),
            "pikoc_print_string" => void.fn_type(&[ptr.into()], false),
            "pikoc_cstr_new" => ptr.fn_type(&[ptr.into()], false),
            "pikoc_lib_enter" => void.fn_type(&[], false),
            "pikoc_cstr_free" => void.fn_type(&[ptr.into()], false),
            "pikoc_print_newline" => void.fn_type(&[], false),
            "pikoc_panic" => void.fn_type(
                &[
                    ptr.into(),
                    i64t.into(),
                    ptr.into(),
                    i64t.into(),
                    i32t.into(),
                    i32t.into(),
                ],
                false,
            ),
            "pikoc_panic_str" => void.fn_type(
                &[
                    ptr.into(),
                    ptr.into(),
                    i64t.into(),
                    i32t.into(),
                    i32t.into(),
                ],
                false,
            ),
            "pikoc_str_concat" => ptr.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_str_slice" => ptr.fn_type(&[ptr.into(), i64t.into(), i64t.into()], false),
            "pikoc_uncaught" => void.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_fmt_i64" | "pikoc_fmt_u64" => ptr.fn_type(&[i64t.into(), ptr.into()], false),
            "pikoc_fmt_f64" => {
                ptr.fn_type(&[self.cx.f64_type().into(), i32t.into(), ptr.into()], false)
            }
            "pikoc_fmt_str" => ptr.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_fmt_char" | "pikoc_fmt_bool" => ptr.fn_type(&[i32t.into(), ptr.into()], false),
            "pikoc_str_from_i64" | "pikoc_str_from_u64" => ptr.fn_type(&[i64t.into()], false),
            "pikoc_str_from_f64" => ptr.fn_type(&[self.cx.f64_type().into()], false),
            "pikoc_str_from_f32" => ptr.fn_type(&[self.cx.f32_type().into()], false),
            "pikoc_str_from_bool" | "pikoc_str_from_char" => ptr.fn_type(&[i32t.into()], false),
            "pikoc_str_eq" | "pikoc_str_cmp" => i32t.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_str_char_at" => i32t.fn_type(
                &[
                    ptr.into(),
                    i64t.into(),
                    ptr.into(),
                    i64t.into(),
                    i32t.into(),
                    i32t.into(),
                ],
                false,
            ),
            "pikoc_array_new" => ptr.fn_type(&[i64t.into(), i64t.into(), ptr.into()], false),
            "pikoc_gc_alloc" => ptr.fn_type(&[i64t.into(), ptr.into()], false),
            "pikoc_gc_write" => void.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_gc_set_globals" => void.fn_type(&[ptr.into()], false),
            "pikoc_gc_safepoint"
            | "pikoc_gc_collect"
            | "pikoc_gc_collect_young"
            | "pikoc_gc_pause"
            | "pikoc_gc_resume"
            | "pikoc_gc_dump_roots" => void.fn_type(&[], false),
            "pikoc_gc_stat" => i64t.fn_type(&[i64t.into()], false),
            "pikoc_arena_enter" => void.fn_type(&[], false),
            "pikoc_cov_hit" => void.fn_type(&[i64t.into(), i64t.into()], false),
            "pikoc_arena_exit_rescue" => void.fn_type(
                &[
                    ptr.into(),
                    ptr.into(),
                    i64t.into(),
                    i32t.into(),
                    i32t.into(),
                ],
                false,
            ),
            "pikoc_arena_exit" => {
                void.fn_type(&[ptr.into(), i64t.into(), i32t.into(), i32t.into()], false)
            }
            "pikoc_raw_arena_new" => i64t.fn_type(&[i64t.into()], false),
            "pikoc_clock_ms" => i64t.fn_type(&[], false),
            "pikoc_parse_f64" => self.cx.f64_type().fn_type(&[ptr.into()], false),
            "pikoc_panic_taken" => ptr.fn_type(&[], false),
            "pikoc_math" => self.cx.f64_type().fn_type(
                &[
                    self.i64().into(),
                    self.cx.f64_type().into(),
                    self.cx.f64_type().into(),
                ],
                false,
            ),
            "pikoc_worker_op" => i64t.fn_type(&[i64t.into(), i64t.into()], false),
            "pikoc_worker_error" => ptr.fn_type(&[i64t.into()], false),
            "pikoc_worker_take" => {
                void.fn_type(&[i64t.into(), ptr.into(), i64t.into(), ptr.into()], false)
            }
            "pikoc_worker_post" => void.fn_type(
                &[i64t.into(), ptr.into(), i64t.into(), ptr.into(), ptr.into()],
                false,
            ),
            "pikoc_buf_op" | "pikoc_zlib_op" => i64t.fn_type(&[i64t.into(); 4], false),
            "pikoc_io" => i64t.fn_type(
                &[
                    i64t.into(),
                    i64t.into(),
                    i64t.into(),
                    i64t.into(),
                    ptr.into(),
                    ptr.into(),
                ],
                false,
            ),
            "pikoc_io_text" => ptr.fn_type(&[i64t.into()], false),
            "pikoc_loop_wait" => void.fn_type(&[i64t.into()], false),
            "pikoc_raw_arena_free" => void.fn_type(&[i64t.into()], false),
            "pikoc_raw_arena_alloc" => ptr.fn_type(&[i64t.into(), i64t.into(), i64t.into()], false),
            "pikoc_instance_of" => i32t.fn_type(&[ptr.into(), ptr.into()], false),
            "pikoc_show_enter" => i32t.fn_type(&[ptr.into()], false),
            "pikoc_show_leave" => void.fn_type(&[ptr.into()], false),
            "pikoc_hash_u64" => i64t.fn_type(&[i64t.into()], false),
            "pikoc_hash_str" => i64t.fn_type(&[ptr.into()], false),
            "pikoc_hash_combine" => i64t.fn_type(&[i64t.into(), i64t.into()], false),
            "pikoc_array_push" => ptr.fn_type(&[ptr.into(), i64t.into()], false),
            "pikoc_array_pop" => i32t.fn_type(&[ptr.into()], false),
            "pikoc_array_slice" => {
                ptr.fn_type(&[ptr.into(), i64t.into(), i64t.into(), i64t.into()], false)
            }
            "pikoc_ipow_s" | "pikoc_ipow_u" => {
                i64t.fn_type(&[i64t.into(), i64t.into(), i32t.into(), ptr.into()], false)
            }
            "pikoc_guard_push" => void.fn_type(&[ptr.into()], false),
            "pikoc_guard_pop" | "pikoc_resume" => void.fn_type(&[], false),
            "_setjmp" | "__mingw_setjmp" => i32t.fn_type(&[ptr.into()], false),
            // The UCRT's setjmp (what MinGW's `_setjmp` is); with no frame, its longjmp jumps
            // without unwinding, as `_longjmp` does elsewhere.
            "__intrinsic_setjmpex" => i32t.fn_type(&[ptr.into(), ptr.into()], false),
            _ => unreachable!("unknown runtime function {name}"),
        };
        let f = self.m.add_function(name, fn_ty, Some(Linkage::External));
        let attr = |n: &str| {
            self.cx
                .create_enum_attribute(inkwell::attributes::Attribute::get_named_enum_kind_id(n), 0)
        };
        if matches!(name, "_setjmp" | "__intrinsic_setjmpex" | "__mingw_setjmp") {
            f.add_attribute(
                inkwell::attributes::AttributeLoc::Function,
                attr("returns_twice"),
            );
        }
        if name == "pikoc_resume" {
            f.add_attribute(
                inkwell::attributes::AttributeLoc::Function,
                attr("noreturn"),
            );
        }
        // (`pikoc_panic_taken` returns: it hands a caught panic's message over.)
        if name.starts_with("pikoc_panic") && name != "pikoc_panic_taken" {
            let noreturn = self.cx.create_enum_attribute(
                inkwell::attributes::Attribute::get_named_enum_kind_id("noreturn"),
                0,
            );
            let cold = self.cx.create_enum_attribute(
                inkwell::attributes::Attribute::get_named_enum_kind_id("cold"),
                0,
            );
            f.add_attribute(inkwell::attributes::AttributeLoc::Function, noreturn);
            f.add_attribute(inkwell::attributes::AttributeLoc::Function, cold);
        }
        f
    }

    fn intrinsic(&self, name: &str, tys: &[BasicTypeEnum<'ctx>]) -> FunctionValue<'ctx> {
        Intrinsic::find(name)
            .unwrap_or_else(|| panic!("no LLVM intrinsic {name}"))
            .get_declaration(&self.m, tys)
            .unwrap_or_else(|| panic!("cannot declare {name}"))
    }

    /// A private constant byte string (no terminator), for panic messages and file names.
    fn cstring(&mut self, s: &str) -> GlobalValue<'ctx> {
        if let Some(g) = self.cstrings.get(s) {
            return *g;
        }
        let bytes = self.cx.const_string(s.as_bytes(), false);
        let g = self.m.add_global(bytes.get_type(), None, "pikoc.cstr");
        g.set_linkage(Linkage::Private);
        g.set_constant(true);
        g.set_unnamed_addr(true);
        g.set_initializer(&bytes);
        self.cstrings.insert(s.to_string(), g);
        g
    }

    /// A string literal: a writable global laid out like `PikocStr`.
    fn str_literal(&mut self, s: &str) -> PointerValue<'ctx> {
        let i64t = self.i64();
        let data = self.cx.const_string(s.as_bytes(), false);
        let fields: Vec<BasicValueEnum> = vec![
            i64t.const_int(s.len() as u64, false).into(),
            i64t.const_int(s.chars().count() as u64, false).into(),
            // No position cache (-1): literals are constants shared by every thread.
            i64t.const_all_ones().into(),
            i64t.const_zero().into(),
            data.into(),
        ];
        let value = self.cx.const_struct(&fields, false);
        let g = self.m.add_global(value.get_type(), None, "pikoc.str");
        g.set_linkage(Linkage::Private);
        g.set_constant(true);
        g.set_initializer(&value);
        g.set_alignment(8);
        g.as_pointer_value()
    }

    // ------------------------------------------------------------ functions

    /// The body of an `extern "C"` function (spec §12.1, decision 261): a call of the C
    /// symbol (see [`Self::c_call`]).
    fn extern_body(&mut self, index: usize, symbol: &str, fixed: Option<usize>) {
        let func = &self.p.fns[index];
        let llfn = self.fns[index];
        let params: Vec<Ty> = func
            .params
            .iter()
            .map(|l| func.local_ty(*l).clone())
            .collect();
        let ret = func.ret.clone();
        let entry = self.cx.append_basic_block(llfn, "start");
        self.b.position_at_end(entry);
        let vals: Vec<BasicValueEnum<'ctx>> = (0..params.len())
            .map(|k| llfn.get_nth_param(k as u32).expect("parameter"))
            .collect();
        if params
            .iter()
            .chain([&ret])
            .any(|t| matches!(t, Ty::Struct(..)))
        {
            // `@pod` structs by value (decision 330): C's ABI for them is the shim's, which
            // clang compiled (`__pikoc_shim_<symbol>`, see `pikoc_driver::cshim`): it takes
            // pointers to copies, and stores a struct result through the first.
            let mut cparams = Vec::new();
            let mut cvals: Vec<BasicValueEnum<'ctx>> = Vec::new();
            let out = match &ret {
                Ty::Struct(..) => {
                    let st = self.ty(&ret).expect("a struct type");
                    let slot = self.entry_alloca(st, "out");
                    cparams.push(Ty::Ref(Box::new(ret.clone())));
                    cvals.push(slot.into());
                    Some((slot, st))
                }
                _ => None,
            };
            for (t, v) in params.iter().zip(&vals) {
                if matches!(t, Ty::Struct(..)) {
                    let slot = self.entry_alloca(v.get_type(), "arg");
                    self.b.build_store(slot, *v).unwrap();
                    cparams.push(Ty::Ref(Box::new(t.clone())));
                    cvals.push(slot.into());
                } else {
                    cparams.push(t.clone());
                    cvals.push(*v);
                }
            }
            let shim = format!("__pikoc_shim_{symbol}");
            let cret = if out.is_some() { Ty::Void } else { ret.clone() };
            let r = self.c_call(CTarget::Symbol(&shim), &cparams, &cret, &cvals, None);
            match (out, r) {
                (Some((slot, st)), _) => {
                    let v = self.b.build_load(st, slot, "ret").unwrap();
                    self.b.build_return(Some(&v)).unwrap();
                }
                (None, Some(r)) => {
                    self.b.build_return(Some(&r)).unwrap();
                }
                (None, None) => {
                    self.b.build_return(None).unwrap();
                }
            }
            return;
        }
        match self.c_call(CTarget::Symbol(symbol), &params, &ret, &vals, fixed) {
            Some(r) => self.b.build_return(Some(&r)).unwrap(),
            None => self.b.build_return(None).unwrap(),
        };
    }

    /// A call with the C ABI of C function `target` taking `params` (`vals`) and returning
    /// `ret`: each `string` argument is passed as a temporary NUL-terminated copy, `bool` and
    /// integers narrower than an `int` are extended, `isize`/`usize` are 32 bits on wasm32.
    /// A C variadic function (`fixed` parameters, then the extra arguments) gets C's default
    /// argument promotions for the extras: `bool` and narrower integers to `int`, `f32` to
    /// `double`. Returns the result as pikoc sees it.
    fn c_call(
        &mut self,
        target: CTarget<'ctx, '_>,
        params: &[Ty],
        ret: &Ty,
        vals: &[BasicValueEnum<'ctx>],
        fixed: Option<usize>,
    ) -> Option<BasicValueEnum<'ctx>> {
        let zeroext = inkwell::attributes::Attribute::get_named_enum_kind_id("zeroext");
        let signext = inkwell::attributes::Attribute::get_named_enum_kind_id("signext");
        // C wants arguments narrower than an `int` extended.
        let ext = |t: &Ty| match t {
            Ty::Bool => Some(zeroext),
            Ty::Int(it) if it.bits() < 32 => Some(if it.signed() { signext } else { zeroext }),
            _ => None,
        };
        // `isize`/`usize` are C's `ptrdiff_t`/`size_t`: 32 bits on wasm32.
        let narrow = |t: &Ty| self.ptr == 4 && matches!(t, Ty::Int(IntTy::Isize | IntTy::Usize));
        let cty = |t: &Ty| -> Option<BasicTypeEnum<'ctx>> {
            if narrow(t) {
                Some(self.i32().into())
            } else {
                self.ty(t)
            }
        };
        let n_fixed = fixed.unwrap_or(params.len());
        let ps: Vec<BasicMetadataTypeEnum> = params[..n_fixed]
            .iter()
            .filter_map(cty)
            .map(Into::into)
            .collect();
        let fn_ty = match cty(ret) {
            Some(t) => t.fn_type(&ps, fixed.is_some()),
            None => self.cx.void_type().fn_type(&ps, fixed.is_some()),
        };
        let cfn = match target {
            CTarget::Symbol(symbol) => Some(match self.m.get_function(symbol) {
                Some(f) => f,
                None => {
                    let f = self.m.add_function(symbol, fn_ty, Some(Linkage::External));
                    for (k, t) in params[..n_fixed].iter().enumerate() {
                        if let Some(kind) = ext(t) {
                            f.add_attribute(
                                inkwell::attributes::AttributeLoc::Param(k as u32),
                                self.cx.create_enum_attribute(kind, 0),
                            );
                        }
                    }
                    if let Some(kind) = ext(ret) {
                        f.add_attribute(
                            inkwell::attributes::AttributeLoc::Return,
                            self.cx.create_enum_attribute(kind, 0),
                        );
                    }
                    f
                }
            }),
            CTarget::Pointer(_) => None,
        };
        let mut args: Vec<BasicMetadataValueEnum> = Vec::new();
        let mut temps = Vec::new();
        for (k, (t, &v)) in params.iter().zip(vals).enumerate() {
            if *t == Ty::Str {
                let c = basic(
                    self.b
                        .build_call(self.rt("pikoc_cstr_new"), &[v.into()], "cstr")
                        .unwrap(),
                );
                temps.push(c);
                args.push(c.into());
            } else if narrow(t) {
                let n = self
                    .b
                    .build_int_truncate(v.into_int_value(), self.i32(), "")
                    .unwrap();
                args.push(n.into());
            } else if k >= n_fixed {
                // C's default argument promotions.
                let p = match t {
                    Ty::Bool => self
                        .b
                        .build_int_z_extend(v.into_int_value(), self.i32(), "")
                        .unwrap()
                        .into(),
                    Ty::Int(it) if it.bits() < 32 => self
                        .b
                        .build_int_cast_sign_flag(v.into_int_value(), self.i32(), it.signed(), "")
                        .unwrap()
                        .into(),
                    Ty::Float(FloatTy::F32) => self
                        .b
                        .build_float_ext(v.into_float_value(), self.cx.f64_type(), "")
                        .unwrap()
                        .into(),
                    _ => v,
                };
                args.push(p.into());
            } else {
                args.push(v.into());
            }
        }
        let call = match (cfn, target) {
            // Another `extern` block declared this symbol with other types that C passes the
            // same way (`usize` and `ptr<u8>`; sema rejects the rest, #190): call it with this
            // declaration's types.
            (Some(f), _) if f.get_type() != fn_ty => {
                let fp = f.as_global_value().as_pointer_value();
                let call = self.b.build_indirect_call(fn_ty, fp, &args, "r").unwrap();
                for (k, t) in params[..n_fixed].iter().enumerate() {
                    if let Some(kind) = ext(t) {
                        call.add_attribute(
                            inkwell::attributes::AttributeLoc::Param(k as u32),
                            self.cx.create_enum_attribute(kind, 0),
                        );
                    }
                }
                if let Some(kind) = ext(ret) {
                    call.add_attribute(
                        inkwell::attributes::AttributeLoc::Return,
                        self.cx.create_enum_attribute(kind, 0),
                    );
                }
                call
            }
            (Some(f), _) => self.b.build_call(f, &args, "r").unwrap(),
            (None, CTarget::Pointer(fp)) => {
                let call = self.b.build_indirect_call(fn_ty, fp, &args, "r").unwrap();
                if let Some(kind) = ext(ret) {
                    call.add_attribute(
                        inkwell::attributes::AttributeLoc::Return,
                        self.cx.create_enum_attribute(kind, 0),
                    );
                }
                call
            }
            (None, CTarget::Symbol(_)) => unreachable!("declared above"),
        };
        for (k, t) in params[..n_fixed].iter().enumerate() {
            if let Some(kind) = ext(t) {
                call.add_attribute(
                    inkwell::attributes::AttributeLoc::Param(k as u32),
                    self.cx.create_enum_attribute(kind, 0),
                );
            }
        }
        for c in temps {
            self.b
                .build_call(self.rt("pikoc_cstr_free"), &[c.into()], "")
                .unwrap();
        }
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(r) if narrow(ret) => {
                let wide = if matches!(ret, Ty::Int(IntTy::Isize)) {
                    self.b
                        .build_int_s_extend(r.into_int_value(), self.i64(), "")
                } else {
                    self.b
                        .build_int_z_extend(r.into_int_value(), self.i64(), "")
                }
                .unwrap();
                Some(wide.into())
            }
            inkwell::values::ValueKind::Basic(r) if self.ty(ret).is_some() => Some(r),
            _ => None,
        }
    }

    fn function(&mut self, index: usize) {
        let func = &self.p.fns[index];
        self.track = func.track_caller;
        let (llfn, tails) = match self.tail_calls_outside(index) {
            Some((body, tails)) => (body, Some(tails)),
            None => (self.fns[index], None),
        };
        let blocks: Vec<BasicBlock> = (0..func.blocks.len())
            .map(|i| self.cx.append_basic_block(llfn, &format!("bb{i}")))
            .collect();
        let entry = self.cx.prepend_basic_block(blocks[0], "start");
        self.b.position_at_end(entry);
        self.begin_debug(func, llfn);
        if index == self.p.entry.0 as usize {
            self.store_debug_shadows();
        }
        // A C caller's thread may not have run the program's top-level code yet (spec §12.4).
        if self
            .p
            .exports
            .iter()
            .any(|e| e.wrapper.0 as usize == index && e.abi == pikoc_sema::hir::ExportAbi::C)
        {
            self.b
                .build_call(self.rt("pikoc_lib_enter"), &[], "")
                .unwrap();
        }
        // After a `longjmp` to a panic guard, values the optimizer kept in registers would be
        // stale: functions with guards aren't optimized.
        if func
            .blocks
            .iter()
            .any(|b| matches!(b.term, Terminator::Guard { .. }))
        {
            for n in ["optnone", "noinline"] {
                let a = self.cx.create_enum_attribute(
                    inkwell::attributes::Attribute::get_named_enum_kind_id(n),
                    0,
                );
                llfn.add_attribute(inkwell::attributes::AttributeLoc::Function, a);
            }
        }
        let mut locals: Vec<Option<PointerValue>> = func
            .locals
            .iter()
            .enumerate()
            .map(|(i, l)| {
                if self.p.traced(&l.ty) {
                    return None;
                }
                self.ty(&l.ty).map(|t| {
                    let name = l.name.clone().unwrap_or_else(|| format!("t{i}"));
                    self.b.build_alloca(t, &name).unwrap()
                })
            })
            .collect();
        // Locals holding references live in the shadow-stack frame.
        let mut frame_offsets = Vec::new();
        let frame = self.gc_frame(func, &mut locals, &mut frame_offsets);
        let mut arg = 0;
        for p in &func.params {
            if let Some(slot) = locals[p.0 as usize] {
                let v = llfn.get_nth_param(arg).unwrap();
                arg += 1;
                self.b.build_store(slot, v).unwrap();
            }
        }
        self.safepoint(llfn);
        self.declare_variables(func, &locals, frame.map(|f| (f.0, frame_offsets)), entry);
        self.b.build_unconditional_branch(blocks[0]).unwrap();
        let mut fx = FnCx {
            func,
            llfn,
            locals,
            blocks,
            frame,
            dest: None,
            tails,
        };
        let headers = gc::loop_headers(func);
        for (i, bb) in func.blocks.iter().enumerate() {
            self.b.position_at_end(fx.blocks[i]);
            if headers[i] {
                self.safepoint(llfn);
            }
            for s in &bb.stmts {
                self.debug_loc(s.loc);
                fx.dest =
                    matches!(s.rvalue, Rvalue::Variant(..)).then(|| self.place_ty(&fx, &s.place));
                let v = self.rvalue(&mut fx, &s.rvalue, s.loc);
                if let Some(v) = v {
                    self.store(&fx, &s.place, v);
                }
            }
            if let Terminator::Call { loc, .. }
            | Terminator::TailCall { loc, .. }
            | Terminator::Panic { loc, .. } = &bb.term
            {
                self.debug_loc(*loc);
            }
            self.terminator(&mut fx, &bb.term);
        }
        self.end_debug();
    }

    /// On wasm, LLVM turns every call of a function with a `setjmp` (a panic guard) into one that
    /// catches a `longjmp`, also a `musttail` one, whose stack then grows. So the body of a
    /// function with both becomes a function of its own, which leaves the callee and the arguments
    /// of a tail call in its caller's frame; the function itself, without a `setjmp`, makes the
    /// call. Returns the body to fill in.
    fn tail_calls_outside(&mut self, index: usize) -> Option<(FunctionValue<'ctx>, Tails<'ctx>)> {
        let func = &self.p.fns[index];
        // (wasm32 is the only target with 4-byte pointers.)
        if self.ptr != 4
            || !func
                .blocks
                .iter()
                .any(|b| matches!(b.term, Terminator::Guard { .. }))
        {
            return None;
        }
        let i32t = self.i32();
        let mut fields: Vec<BasicTypeEnum> = vec![i32t.into()];
        let mut callees: Vec<(u32, u32)> = Vec::new();
        for b in &func.blocks {
            if let Terminator::TailCall { callee, .. } = &b.term
                && !callees.iter().any(|(c, _)| *c == callee.0)
            {
                callees.push((callee.0, fields.len() as u32));
                let params = self.fns[callee.0 as usize].get_params();
                fields.extend(params.iter().map(|p| p.get_type()));
            }
        }
        if callees.is_empty() {
            return None;
        }
        let ty = self.cx.struct_type(&fields, false);
        let outer = self.fns[index];
        let args = outer.get_params();
        let mut params: Vec<inkwell::types::BasicMetadataTypeEnum> =
            args.iter().map(|p| p.get_type().into()).collect();
        params.push(self.ptr().into());
        let body_ty = match outer.get_type().get_return_type() {
            Some(t) => t.fn_type(&params, false),
            None => self.cx.void_type().fn_type(&params, false),
        };
        let name = format!("{}.body", outer.get_name().to_string_lossy());
        let body = self.m.add_function(&name, body_ty, Some(Linkage::Internal));
        for a in outer.attributes(inkwell::attributes::AttributeLoc::Function) {
            // (The features; an export's name stays with the function itself.)
            if !a.is_string() || a.get_string_kind_id().to_bytes() != b"wasm-export-name" {
                body.add_attribute(inkwell::attributes::AttributeLoc::Function, a);
            }
        }
        // The function itself.
        self.b.unset_current_debug_location();
        self.b
            .position_at_end(self.cx.append_basic_block(outer, "start"));
        let out = self.b.build_alloca(ty, "tail").unwrap();
        self.b.build_store(out, i32t.const_zero()).unwrap();
        let mut vals: Vec<BasicMetadataValueEnum> = args.iter().map(|a| (*a).into()).collect();
        vals.push(out.into());
        let result = self.b.build_call(body, &vals, "").unwrap();
        let which = self.b.build_load(i32t, out, "").unwrap().into_int_value();
        let returned = self.cx.append_basic_block(outer, "returned");
        let cases: Vec<_> = (0..callees.len())
            .map(|k| {
                (
                    i32t.const_int(k as u64 + 1, false),
                    self.cx.append_basic_block(outer, "tailcall"),
                )
            })
            .collect();
        self.b.build_switch(which, returned, &cases).unwrap();
        self.b.position_at_end(returned);
        self.return_call(result);
        for ((callee, first), (_, block)) in callees.iter().zip(&cases) {
            self.b.position_at_end(*block);
            let target = self.fns[*callee as usize];
            let vals: Vec<BasicMetadataValueEnum> = target
                .get_params()
                .iter()
                .enumerate()
                .map(|(k, p)| {
                    let at = self
                        .b
                        .build_struct_gep(ty, out, first + k as u32, "")
                        .unwrap();
                    self.b.build_load(p.get_type(), at, "").unwrap().into()
                })
                .collect();
            let call = self.b.build_call(target, &vals, "").unwrap();
            call.set_tail_call_kind(inkwell::values::LLVMTailCallKind::LLVMTailCallKindMustTail);
            self.return_call(call);
        }
        let out = body.get_last_param().expect("added").into_pointer_value();
        Some((body, Tails { out, ty, callees }))
    }

    /// Returns what `call` returned.
    fn return_call(&self, call: inkwell::values::CallSiteValue<'ctx>) {
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => {
                self.b.build_return(Some(&v as &dyn BasicValue)).unwrap()
            }
            _ => self.b.build_return(None).unwrap(),
        };
    }

    /// Starts `func`'s debug info: a subprogram at its first source location (functions with
    /// none, generated ones, get none).
    fn begin_debug(&mut self, func: &pikoc_mir::mir::Function, llfn: FunctionValue<'ctx>) {
        let Some(d) = &mut self.dbg else {
            return;
        };
        let first = func.blocks.iter().find_map(|b| {
            b.stmts.iter().find_map(|s| s.loc.span).or(match &b.term {
                Terminator::Call { loc, .. }
                | Terminator::TailCall { loc, .. }
                | Terminator::Panic { loc, .. } => loc.span,
                _ => None,
            })
        });
        let Some(span) = first else {
            return;
        };
        let Some(src) = self.p.sources.get(span.file.0 as usize) else {
            return;
        };
        let file = d.files[span.file.0 as usize];
        let (line, col) = src.line_col(span.start);
        let ty =
            d.di.create_subroutine_type(file, None, &[], inkwell::debug_info::DIFlags::ZERO);
        let name = llfn.get_name().to_string_lossy().to_string();
        let sub = d.di.create_function(
            file.as_debug_info_scope(),
            &func.name,
            Some(&name),
            file,
            line,
            ty,
            true,
            true,
            // (Scope line 0: LLVM gives the prologue the scope line, which would put the
            // first line's breakpoint before the parameter stores.)
            0,
            inkwell::debug_info::DIFlags::ZERO,
            false,
        );
        llfn.set_subprogram(sub);
        d.sub = Some((sub, span.file.0));
        d.line = line;
        // The entry code (slots, parameter stores) is line 0, compiler-generated: a breakpoint
        // on the first line stops after it, with the parameters in place.
        let _ = col;
        let loc =
            d.di.create_debug_location(self.cx, 0, 0, sub.as_debug_info_scope(), None);
        self.b.set_current_debug_location(loc);
        d.loc = Some(loc);
    }

    /// Debug variables for the program's globals (top-level bindings, static fields: the
    /// debugger's globals).
    /// The shadow globals of the thread-local ones (see [`Dbg::shadows`]).
    fn debug_shadows(&mut self) {
        if self.dbg.is_none() {
            return;
        }
        for i in 0..self.p.globals.len() {
            let Some(storage) = self.globals.get(i).copied().flatten() else {
                continue;
            };
            if !storage.is_thread_local() {
                continue;
            }
            let name = format!("pikoc.debug.{}", storage.get_name().to_string_lossy());
            let shadow = self.m.add_global(self.ptr(), None, &name);
            shadow.set_linkage(Linkage::Internal);
            shadow.set_initializer(&self.ptr().const_null());
            self.dbg
                .as_mut()
                .expect("debug info")
                .shadows
                .insert(i, shadow);
        }
    }

    /// In the main thread's entry: the addresses of its thread-local globals, for the debugger.
    fn store_debug_shadows(&mut self) {
        let Some(d) = &self.dbg else {
            return;
        };
        let pairs: Vec<(usize, GlobalValue<'ctx>)> =
            d.shadows.iter().map(|(i, g)| (*i, *g)).collect();
        for (i, shadow) in pairs {
            if let Some(storage) = self.globals[i] {
                self.b
                    .build_store(shadow.as_pointer_value(), storage.as_pointer_value())
                    .unwrap();
            }
        }
    }

    fn describe_globals(&mut self) {
        if self.dbg.is_none() {
            return;
        }
        let kind = self.cx.get_kind_id("dbg");
        for (i, g) in self.p.globals.iter().enumerate() {
            let Some(storage) = self.globals.get(i).copied().flatten() else {
                continue;
            };
            if !g.name.starts_with(|c: char| c.is_alphabetic() || c == '_') {
                continue;
            }
            // The program's own globals (the core library's would crowd the debugger's view).
            let src = g
                .span
                .and_then(|s| Some((s, self.p.sources.get(s.file.0 as usize)?)));
            let Some((span, src)) = src else {
                continue;
            };
            if src.library {
                continue;
            }
            let line = src.line_col(span.start).0;
            let Some((ty, deref)) = self.di_variable(&g.ty) else {
                continue;
            };
            let d = self.dbg.as_ref().expect("debug info");
            let file = d.files[span.file.0 as usize];
            // A thread-local is found through its shadow (one more dereference).
            let (storage, mut ops) = match d.shadows.get(&i) {
                Some(shadow) => (*shadow, vec![0x06]),
                None => (storage, Vec::new()),
            };
            if deref {
                ops.push(0x06);
            }
            let expr = d.di.create_expression(ops);
            // (No linkage name: debuggers would show it instead of the pikoc name.)
            let gve = d.di.create_global_variable_expression(
                file.as_debug_info_scope(),
                &g.name,
                "",
                file,
                line,
                ty,
                true,
                Some(expr),
                None,
                0,
            );
            // (inkwell attaches metadata values; debug info is attached as plain metadata.)
            unsafe {
                inkwell::llvm_sys::core::LLVMGlobalSetMetadata(
                    inkwell::values::AsValueRef::as_value_ref(&storage.as_pointer_value()),
                    kind,
                    gve.as_mut_ptr(),
                );
            }
        }
    }

    /// Debug variables for `func`'s named locals and parameters, at their storage (a stack slot,
    /// or the collector's frame for references), declared in the entry block.
    fn declare_variables(
        &mut self,
        func: &pikoc_mir::mir::Function,
        locals: &[Option<PointerValue<'ctx>>],
        frame: Option<(PointerValue<'ctx>, Vec<(usize, u64)>)>,
        entry: BasicBlock<'ctx>,
    ) {
        let Some((sub, file, loc, line)) = self.dbg.as_ref().and_then(|d| {
            let (sub, file) = d.sub?;
            Some((sub, file, d.loc?, d.line))
        }) else {
            return;
        };
        for (i, l) in func.locals.iter().enumerate() {
            let (Some(name), Some(slot)) = (&l.name, locals[i]) else {
                continue;
            };
            // (Hidden locals of desugaring: `<item>`, `$tmp`.)
            if !name.starts_with(|c: char| c.is_alphabetic() || c == '_') {
                continue;
            }
            let Some((ty, deref)) = self.di_variable(&l.ty) else {
                continue;
            };
            let d = self.dbg.as_ref().expect("debug info");
            let f = d.files[file as usize];
            let scope = sub.as_debug_info_scope();
            let param = func.params.iter().position(|p| p.0 as usize == i);
            let flags = DIFlagsConstants::ZERO;
            let var = match param {
                Some(n) => d.di.create_parameter_variable(
                    scope,
                    name,
                    n as u32 + 1,
                    f,
                    line,
                    ty,
                    true,
                    flags,
                ),
                None => {
                    d.di.create_auto_variable(scope, name, f, line, ty, true, flags, 0)
                }
            };
            // (inkwell's `insert_declare_at_end` takes LLVM 23's debug record for an
            // instruction and asserts; the C API inserts the record.)
            // A local in the collector's frame is declared on the frame's slot plus its offset
            // (a declaration on the address inside it gets no location on some targets).
            let mut ops = Vec::new();
            let mut slot = slot;
            if let Some((f, offsets)) = &frame
                && let Some((_, off)) = offsets.iter().find(|(l, _)| *l == i)
            {
                slot = *f;
                ops.extend([0x23, *off as i64]); // DW_OP_plus_uconst
            }
            // (DW_OP_deref: the slot holds the reference.)
            if deref {
                ops.push(0x06);
            }
            let expr = d.di.create_expression(ops);
            unsafe {
                inkwell::llvm_sys::debuginfo::LLVMDIBuilderInsertDeclareRecordAtEnd(
                    d.di.as_mut_ptr(),
                    inkwell::values::AsValueRef::as_value_ref(&slot),
                    var.as_mut_ptr(),
                    expr.as_mut_ptr(),
                    loc.as_mut_ptr(),
                    entry.as_mut_ptr(),
                );
            }
        }
    }

    /// The debug type of a pikoc type: basic types, strings and arrays as pointers to their
    /// runtime structs, structs with their fields, objects as pointers to them, enums as their
    /// tag and payload. `None` for what isn't described yet (generic structs, tuples, closures).
    // (`create_array_type` takes one range per dimension: these arrays have one.)
    #[allow(clippy::single_range_in_vec_init)]
    fn di_type(&mut self, t: &Ty) -> Option<inkwell::debug_info::DIType<'ctx>> {
        use inkwell::debug_info::AsDIScope as _;
        let d = self.dbg.as_ref()?;
        if let Some(t) = d.types.get(t) {
            return Some(*t);
        }
        let file = *d.files.first()?;
        let flags = DIFlagsConstants::ZERO;
        let basic = |d: &Dbg<'ctx>, name: &str, bits: u64, enc: u32| {
            d.di.create_basic_type(name, bits, enc, flags)
                .ok()
                .map(|b| b.as_type())
        };
        // DW_ATE_*
        const BOOLEAN: u32 = 0x02;
        const FLOAT: u32 = 0x04;
        const SIGNED: u32 = 0x05;
        const UNSIGNED: u32 = 0x08;
        const UTF: u32 = 0x10;
        let ptr_bits = self.ptr * 8;
        let i64t = basic(d, "i64", 64, SIGNED)?;
        // (For references: the type they point to.)
        let mut pointee = None;
        let made = match t {
            Ty::Int(it) => {
                let enc = if it.signed() { SIGNED } else { UNSIGNED };
                basic(d, it.name(), u64::from(it.bits()), enc)?
            }
            Ty::Float(f) => basic(d, f.name(), if f.name() == "f32" { 32 } else { 64 }, FLOAT)?,
            Ty::Bool => basic(d, "bool", 8, BOOLEAN)?,
            Ty::Char => basic(d, "char", 32, UTF)?,
            Ty::Str => {
                // `PikocStr`: its lengths, then the UTF-8 bytes.
                let byte = basic(d, "u8", 8, UNSIGNED)?;
                let bytes = d.di.create_array_type(byte, 0, 8, &[0..0]).as_type();
                let scope = file.as_debug_info_scope();
                let fields: Vec<inkwell::debug_info::DIType> = [
                    ("byte_len", i64t, 64, 0),
                    ("char_len", i64t, 64, 64),
                    ("cache_char", i64t, 64, 128),
                    ("cache_byte", i64t, 64, 192),
                    ("data", bytes, 0, 256),
                ]
                .iter()
                .map(|(n, ty, bits, off)| {
                    d.di.create_member_type(scope, n, file, 0, *bits, 8, *off, flags, *ty)
                        .as_type()
                })
                .collect();
                let st =
                    d.di.create_struct_type(
                        scope,
                        "string",
                        file,
                        0,
                        256,
                        64,
                        flags,
                        None,
                        &fields,
                        0,
                        None,
                        "pikoc.string",
                    )
                    .as_type();
                pointee = Some(st);
                d.di.create_pointer_type("string", st, ptr_bits, 64, AddressSpace::default())
                    .as_type()
            }
            Ty::Array(elem) => {
                // `PikocArray`: `len`, `cap`, then the elements.
                let elem = (**elem).clone();
                let e = self.di_type(&elem);
                let d = self.dbg.as_ref()?;
                let any = basic(d, "u8", 8, UNSIGNED)?;
                let e = e.unwrap_or(any);
                let data =
                    d.di.create_pointer_type("", e, ptr_bits, 64, AddressSpace::default())
                        .as_type();
                let scope = file.as_debug_info_scope();
                let fields: Vec<inkwell::debug_info::DIType> =
                    [("len", i64t, 0), ("cap", i64t, 64), ("data", data, 128)]
                        .iter()
                        .map(|(n, ty, off)| {
                            d.di.create_member_type(scope, n, file, 0, 64, 64, *off, flags, *ty)
                                .as_type()
                        })
                        .collect();
                let name = format!("{t}");
                let st =
                    d.di.create_struct_type(
                        scope,
                        &name,
                        file,
                        0,
                        256,
                        64,
                        flags,
                        None,
                        &fields,
                        0,
                        None,
                        &format!("pikoc.{name}"),
                    )
                    .as_type();
                pointee = Some(st);
                d.di.create_pointer_type(&name, st, ptr_bits, 64, AddressSpace::default())
                    .as_type()
            }
            Ty::Struct(sid, _, args) | Ty::Class(sid, _, args) => {
                let class = matches!(t, Ty::Class(..));
                let layout = self.p.layout(*sid).clone();
                // (A generic type's fields with its arguments: `Map<string, i64>`.)
                let name = if args.is_empty() {
                    layout.name.clone()
                } else {
                    t.to_string()
                };
                let owner = Ty::type_owner(*sid);
                let d = self.dbg.as_mut()?;
                if !d.building.insert(t.clone()) {
                    // (Recursive: a declaration of the type being described.)
                    let decl =
                        d.di.create_struct_type(
                            file.as_debug_info_scope(),
                            &name,
                            file,
                            0,
                            0,
                            0,
                            inkwell::debug_info::DIFlags::FWD_DECL,
                            None,
                            &[],
                            0,
                            None,
                            &format!("pikoc.{name}"),
                        )
                        .as_type();
                    return Some(if class {
                        d.di.create_pointer_type(&name, decl, ptr_bits, 64, AddressSpace::default())
                            .as_type()
                    } else {
                        decl
                    });
                }
                let mut parts: Vec<(u64, u64)> = Vec::new();
                if class {
                    parts.push((self.ptr, self.ptr));
                }
                let mut fields = Vec::new();
                for (n, ft) in &layout.fields {
                    let ft = if args.is_empty() {
                        ft.clone()
                    } else {
                        ft.subst(owner, args)
                    };
                    if self.ty(&ft).is_none() {
                        continue;
                    }
                    parts.push(self.size_align(&ft));
                    fields.push((n.clone(), ft));
                }
                let offsets = Self::part_offsets(&parts);
                let (size, align) = struct_layout(&parts);
                let skip = usize::from(class);
                let mut members = Vec::new();
                for (k, (n, ft)) in fields.iter().enumerate() {
                    let (sz, al) = self.size_align(ft);
                    let Some(mt) = self.di_type(ft) else {
                        continue;
                    };
                    let d = self.dbg.as_ref()?;
                    members.push(
                        d.di.create_member_type(
                            file.as_debug_info_scope(),
                            n,
                            file,
                            0,
                            sz * 8,
                            (al * 8) as u32,
                            offsets[k + skip] * 8,
                            flags,
                            mt,
                        )
                        .as_type(),
                    );
                }
                let d = self.dbg.as_mut()?;
                d.building.remove(t);
                let st =
                    d.di.create_struct_type(
                        file.as_debug_info_scope(),
                        &name,
                        file,
                        0,
                        size * 8,
                        (align * 8) as u32,
                        flags,
                        None,
                        &members,
                        0,
                        None,
                        &format!("pikoc.{name}"),
                    )
                    .as_type();
                if class {
                    pointee = Some(st);
                    d.di.create_pointer_type(&name, st, ptr_bits, 64, AddressSpace::default())
                        .as_type()
                } else {
                    st
                }
            }
            // A nullable reference is the reference (null when absent).
            Ty::Nullable(inner) if matches!(**inner, Ty::Str | Ty::Array(_) | Ty::Class(..)) => {
                let inner = (**inner).clone();
                self.di_type(&inner)?
            }
            Ty::Enum(eid, name, _) => {
                // `{ i32 tag, [k x i64] payload }`.
                let (size, _) = self.size_align(t);
                let variants: Vec<String> = self
                    .p
                    .enum_layout(*eid)
                    .variants
                    .iter()
                    .map(|v| v.name.clone())
                    .collect();
                let d = self.dbg.as_ref()?;
                let i32t = basic(d, "i32", 32, SIGNED)?;
                let scope = file.as_debug_info_scope();
                // The tag as an enumeration: the debugger shows the variant's name.
                let enumerators: Vec<_> = variants
                    .iter()
                    .enumerate()
                    .map(|(i, v)| d.di.create_enumerator(v, i as i64, false))
                    .collect();
                let tag =
                    d.di.create_enumeration_type(
                        scope,
                        &format!("{name}.tag"),
                        file,
                        0,
                        32,
                        32,
                        &enumerators,
                        i32t,
                    )
                    .as_type();
                let mut members = vec![
                    d.di.create_member_type(scope, "tag", file, 0, 32, 32, 0, flags, tag)
                        .as_type(),
                ];
                if size > 8 {
                    let words = (size - 8) / 8;
                    let payload =
                        d.di.create_array_type(i64t, words * 64, 64, &[0..words as i64])
                            .as_type();
                    members.push(
                        d.di.create_member_type(
                            scope,
                            "payload",
                            file,
                            0,
                            words * 64,
                            64,
                            64,
                            flags,
                            payload,
                        )
                        .as_type(),
                    );
                }
                d.di.create_struct_type(
                    scope,
                    name,
                    file,
                    0,
                    size * 8,
                    64,
                    flags,
                    None,
                    &members,
                    0,
                    None,
                    &format!("pikoc.enum.{name}"),
                )
                .as_type()
            }
            _ => return None,
        };
        let d = self.dbg.as_mut()?;
        d.types.insert(t.clone(), made);
        if let Some(p) = pointee {
            d.pointees.insert(t.clone(), p);
        }
        Some(made)
    }

    /// How a variable of type `t` is described: its debug type and whether its location is
    /// dereferenced. A (non-null) string, array or object is described as what it points to,
    /// so a debugger shows `"hello"` rather than an address and the summary; a nullable one
    /// stays a pointer (`NULL` when absent).
    fn di_variable(&mut self, t: &Ty) -> Option<(inkwell::debug_info::DIType<'ctx>, bool)> {
        let ty = self.di_type(t)?;
        match self.dbg.as_ref()?.pointees.get(t) {
            Some(p) if matches!(t, Ty::Str | Ty::Array(_) | Ty::Class(..)) => Some((*p, true)),
            _ => Some((ty, false)),
        }
    }

    /// The source location of what's emitted next (spans in another file than the function's,
    /// such as inlined library code, keep the previous one).
    fn debug_loc(&mut self, loc: Loc) {
        let Some(d) = &mut self.dbg else {
            return;
        };
        let (Some((sub, file)), Some(span)) = (d.sub, loc.span) else {
            return;
        };
        if span.file.0 != file {
            return;
        }
        let Some(src) = self.p.sources.get(file as usize) else {
            return;
        };
        let (line, col) = src.line_col(span.start);
        let l =
            d.di.create_debug_location(self.cx, line, col, sub.as_debug_info_scope(), None);
        self.b.set_current_debug_location(l);
        d.loc = Some(l);
    }

    fn end_debug(&mut self) {
        if let Some(d) = &mut self.dbg {
            d.sub = None;
            d.loc = None;
            self.b.unset_current_debug_location();
        }
    }

    /// Runs `f` (which emits a helper function) without the current function's location, then
    /// restores it: a location belongs to its own function.
    fn without_debug_loc<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.dbg.as_ref().and_then(|d| d.loc);
        if saved.is_some() {
            self.b.unset_current_debug_location();
        }
        let sub = self.dbg.as_mut().and_then(|d| d.sub.take());
        let r = f(self);
        if let Some(d) = &mut self.dbg {
            d.sub = sub;
            d.loc = saved;
        }
        if let Some(l) = saved {
            self.b.set_current_debug_location(l);
        }
        r
    }

    /// A pointer to a place: the base's storage, then one GEP per field.
    fn place_ptr(&self, fx: &FnCx<'ctx, '_>, p: &Place) -> Option<PointerValue<'ctx>> {
        let (mut ptr, mut ty) = match p.base {
            Base::Local(l) => (fx.locals[l.0 as usize]?, fx.func.local_ty(l).clone()),
            Base::Global(g) => (
                self.globals[g.0 as usize]?.as_pointer_value(),
                self.p.globals[g.0 as usize].ty.clone(),
            ),
            Base::Deref(l) => {
                let slot = fx.locals[l.0 as usize]?;
                let target = self
                    .b
                    .build_load(self.ptr(), slot, "")
                    .unwrap()
                    .into_pointer_value();
                let Ty::Ref(inner) = fx.func.local_ty(l) else {
                    unreachable!("deref of non-reference")
                };
                (target, (**inner).clone())
            }
        };
        for pr in &p.proj {
            ptr = match (pr, &ty) {
                (Proj::Field(i), Ty::Class(..)) => {
                    // Through the object reference; field 0 is the header.
                    let obj = self
                        .b
                        .build_load(self.ptr(), ptr, "")
                        .unwrap()
                        .into_pointer_value();
                    self.b
                        .build_struct_gep(self.struct_llty(&ty), obj, i + 1, "")
                        .unwrap()
                }
                (Proj::Field(i), _) => {
                    let st = self.ty(&ty).expect("aggregate").into_struct_type();
                    self.b.build_struct_gep(st, ptr, *i, "").unwrap()
                }
                (Proj::Index(l), Ty::Fixed(..)) => {
                    let i = self.load_index(fx, *l);
                    let at = self.ty(&ty).expect("array");
                    let zero = self.i64().const_zero();
                    unsafe {
                        self.b
                            .build_in_bounds_gep(at, ptr, &[zero, self.index(i)], "")
                            .unwrap()
                    }
                }
                (Proj::Index(l), Ty::Array(elem)) => {
                    let i = self.load_index(fx, *l);
                    let a = self
                        .b
                        .build_load(self.ptr(), ptr, "")
                        .unwrap()
                        .into_pointer_value();
                    self.array_elem(a, elem, i)
                }
                (Proj::VariantField(v, i), et @ Ty::Enum(..)) => {
                    self.variant_field_ptr(et, *v, *i, ptr)
                }
                (Proj::Payload, Ty::Nullable(inner)) if inner.is_ref() => ptr,
                (Proj::Payload, Ty::Nullable(_)) => {
                    let st = self.ty(&ty).expect("nullable").into_struct_type();
                    self.b.build_struct_gep(st, ptr, 1, "").unwrap()
                }
                (pr, t) => unreachable!("projection {pr:?} of {t}"),
            };
            ty = mir::project(&ty, pr, |f| self.p.field_ty(f));
        }
        Some(ptr)
    }

    fn load_index(&self, fx: &FnCx<'ctx, '_>, l: pikoc_mir::mir::Local) -> IntValue<'ctx> {
        let slot = fx.locals[l.0 as usize].expect("index local");
        self.b
            .build_load(self.i64(), slot, "idx")
            .unwrap()
            .into_int_value()
    }

    fn place_ty(&self, fx: &FnCx<'ctx, '_>, p: &Place) -> Ty {
        self.p.place_ty(fx.func, p)
    }

    fn store(&self, fx: &FnCx<'ctx, '_>, p: &Place, v: BasicValueEnum<'ctx>) {
        if let Some(ptr) = self.place_ptr(fx, p) {
            self.b.build_store(ptr, v).unwrap();
            let t = self.place_ty(fx, p);
            if self.p.traced(&t) && self.place_in_heap(fx, p) {
                self.barrier(ptr, &t);
            }
        }
    }

    fn operand_ty(&self, fx: &FnCx<'ctx, '_>, o: &Operand) -> Ty {
        match o {
            Operand::Copy(p) => self.place_ty(fx, p),
            Operand::Const(c) => c.ty(),
        }
    }

    fn operand(&mut self, fx: &FnCx<'ctx, '_>, o: &Operand) -> Option<BasicValueEnum<'ctx>> {
        match o {
            Operand::Copy(p) => {
                let ty = self.ty(&self.place_ty(fx, p))?;
                let ptr = self.place_ptr(fx, p)?;
                Some(self.b.build_load(ty, ptr, "").unwrap())
            }
            Operand::Const(c) => Some(match c {
                Const::Int(v, it) => self.int_ty(it.bits()).const_int(*v as u64, false).into(),
                Const::Float(v, FloatTy::F32) => self.cx.f32_type().const_float(*v).into(),
                Const::Float(v, FloatTy::F64) => self.cx.f64_type().const_float(*v).into(),
                Const::Bool(b) => self.cx.bool_type().const_int(u64::from(*b), false).into(),
                Const::Char(c) => self.i32().const_int(*c as u64, false).into(),
                Const::Str(s) => self.str_literal(s).into(),
                Const::Null(t) => self.ty(t)?.const_zero(),
                Const::Undef(t) => self.ty(t)?.const_zero(),
                Const::Void => return None,
            }),
        }
    }

    // ------------------------------------------------------------ panics and checks

    /// The name of file `i` of `Program::files` (0: the entry file), as a C string.
    fn file_global(&mut self, i: u32) -> (GlobalValue<'ctx>, u64) {
        let name = self.p.files.get(i as usize).unwrap_or(&self.p.file).clone();
        if let Some(g) = self.files.get(&i) {
            return (*g, name.len() as u64);
        }
        let g = self.cstring(&name);
        self.files.insert(i, g);
        (g, name.len() as u64)
    }

    fn loc_args(&mut self, loc: Loc) -> [BasicMetadataValueEnum<'ctx>; 4] {
        let (file, len) = self.file_global(loc.file);
        let own: [BasicValueEnum<'ctx>; 4] = [
            file.as_pointer_value().into(),
            self.i64().const_int(len, false).into(),
            self.i32().const_int(loc.line as u64, false).into(),
            self.i32().const_int(loc.col as u64, false).into(),
        ];
        if !self.track {
            return own.map(Into::into);
        }
        // Library code: the program's call into it, if it stored one (else its own location).
        let site = self.site_globals();
        let line = self
            .b
            .build_load(self.i32(), site[2], "")
            .unwrap()
            .into_int_value();
        let set = self
            .b
            .build_int_compare(IntPredicate::NE, line, self.i32().const_zero(), "")
            .unwrap();
        let tys: [BasicTypeEnum<'ctx>; 4] = [
            self.ptr().into(),
            self.i64().into(),
            self.i32().into(),
            self.i32().into(),
        ];
        let mut out: Vec<BasicMetadataValueEnum<'ctx>> = Vec::new();
        for i in 0..4 {
            let v = self.b.build_load(tys[i], site[i], "").unwrap();
            out.push(self.b.build_select(set, v, own[i], "").unwrap().into());
        }
        [out[0], out[1], out[2], out[3]]
    }

    /// The runtime's call-site globals: file, file length, line, column (per thread).
    fn site_globals(&self) -> [PointerValue<'ctx>; 4] {
        [
            self.runtime_global("pikoc_site_file", self.ptr().into()),
            self.runtime_global("pikoc_site_file_len", self.i64().into()),
            self.runtime_global("pikoc_site_line", self.i32().into()),
            self.runtime_global("pikoc_site_col", self.i32().into()),
        ]
    }

    /// Before a call from the program's code into library code: stores the call's location for
    /// the library's panics (decision 322).
    fn store_site(&mut self, callee: Option<pikoc_sema::hir::FnId>, loc: Loc) {
        let Some(id) = callee else { return };
        if self.track || !self.p.fns[id.0 as usize].track_caller || loc.line == 0 {
            return;
        }
        let (file, len) = self.file_global(loc.file);
        let site = self.site_globals();
        let vals: [BasicValueEnum<'ctx>; 4] = [
            file.as_pointer_value().into(),
            self.i64().const_int(len, false).into(),
            self.i32().const_int(loc.line as u64, false).into(),
            self.i32().const_int(loc.col as u64, false).into(),
        ];
        for (p, v) in site.iter().zip(vals) {
            self.b.build_store(*p, v).unwrap();
        }
    }

    /// Emits a call to `pikoc_panic` with a fixed message, then `unreachable`.
    fn panic_here(&mut self, msg: &str, loc: Loc) {
        let m = self.cstring(msg);
        let [f, fl, l, c] = self.loc_args(loc);
        let args = [
            m.as_pointer_value().into(),
            self.i64().const_int(msg.len() as u64, false).into(),
            f,
            fl,
            l,
            c,
        ];
        self.b
            .build_call(self.rt("pikoc_panic"), &args, "")
            .unwrap();
        self.b.build_unreachable().unwrap();
    }

    /// Panics with `msg` when `bad` is true; continues in a fresh block otherwise.
    fn check(&mut self, fx: &FnCx<'ctx, '_>, bad: IntValue<'ctx>, msg: &str, loc: Loc) {
        let fail = self.cx.append_basic_block(fx.llfn, "panic");
        let ok = self.cx.append_basic_block(fx.llfn, "ok");
        self.b.build_conditional_branch(bad, fail, ok).unwrap();
        self.b.position_at_end(fail);
        self.panic_here(msg, loc);
        self.b.position_at_end(ok);
    }

    // ------------------------------------------------------------ rvalues

    fn rvalue(
        &mut self,
        fx: &mut FnCx<'ctx, '_>,
        rv: &Rvalue,
        loc: Loc,
    ) -> Option<BasicValueEnum<'ctx>> {
        match rv {
            Rvalue::Use(o) => self.operand(fx, o),
            Rvalue::Unary(op, o) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                Some(match (op, &t) {
                    (UnOp::Not, _) => self.b.build_not(v.into_int_value(), "").unwrap().into(),
                    (UnOp::BitNot, _) => self.b.build_not(v.into_int_value(), "").unwrap().into(),
                    (UnOp::Neg, Ty::Float(_)) => self
                        .b
                        .build_float_neg(v.into_float_value(), "")
                        .unwrap()
                        .into(),
                    (UnOp::Neg, Ty::Int(it)) => {
                        let zero = v.into_int_value().get_type().const_zero();
                        self.overflowing(fx, "sub", *it, zero, v.into_int_value(), loc)
                            .into()
                    }
                    _ => unreachable!("type-checked unary"),
                })
            }
            Rvalue::Binary(op, a, b) => {
                let t = self.operand_ty(fx, a);
                let bt = self.operand_ty(fx, b);
                let x = self.operand(fx, a)?;
                let y = self.operand(fx, b)?;
                Some(self.binary(fx, *op, &t, &bt, x, y, loc))
            }
            Rvalue::Cast(o, to) => {
                let from = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                Some(self.cast(fx, v, &from, to, loc))
            }
            Rvalue::PtrOffset(p, n, sub) => {
                let Ty::Ref(elem) = self.operand_ty(fx, p) else {
                    unreachable!("a pointer")
                };
                let nt = self.operand_ty(fx, n);
                let p = self.operand(fx, p)?.into_pointer_value();
                let n = self.operand(fx, n)?.into_int_value();
                let signed = matches!(nt.erase(), Ty::Int(it) if it.signed());
                let mut n = self
                    .b
                    .build_int_cast_sign_flag(n, self.i64(), signed, "")
                    .unwrap();
                if *sub {
                    n = self.b.build_int_neg(n, "").unwrap();
                }
                let et = self.elem_ty(&elem);
                Some(unsafe { self.b.build_gep(et, p, &[self.index(n)], "ptr").unwrap() }.into())
            }
            Rvalue::WorkerTake(t, h) => {
                let h = self.operand(fx, h)?;
                let lt = self.ty(t)?;
                let slot = self.entry_alloca(lt, "msg");
                let (size, _) = self.size_align(t);
                let layout = self.layout(t);
                self.b
                    .build_call(
                        self.rt("pikoc_worker_take"),
                        &[
                            h.into(),
                            slot.into(),
                            self.i64().const_int(size, false).into(),
                            layout.into(),
                        ],
                        "",
                    )
                    .unwrap();
                Some(self.b.build_load(lt, slot, "msg").unwrap())
            }
            Rvalue::RawArenaAlloc(t, h, n) => {
                let (size, align) = self.size_align(t);
                let h = self.operand(fx, h)?.into_int_value();
                let n = self.operand(fx, n)?.into_int_value();
                let i64t = self.i64();
                let bytes = self
                    .b
                    .build_int_mul(n, i64t.const_int(size, false), "bytes")
                    .unwrap();
                let r = self
                    .b
                    .build_call(
                        self.rt("pikoc_raw_arena_alloc"),
                        &[h.into(), bytes.into(), i64t.const_int(align, false).into()],
                        "",
                    )
                    .unwrap();
                Some(basic(r))
            }
            Rvalue::SizeOf(t, align) => {
                let (size, alignment) = self.size_align(t);
                let v = if *align { alignment } else { size };
                Some(self.i64().const_int(v, false).into())
            }
            Rvalue::BitCast(o, to) => {
                let v = self.operand(fx, o)?;
                let t = self.ty(to).expect("a number type");
                Some(self.b.build_bit_cast(v, t, "bits").unwrap())
            }
            Rvalue::ToStr(o) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                let (name, arg) = self.primitive_arg(&t, v, "pikoc_str_from")?;
                Some(basic(
                    self.b.build_call(self.rt(&name), &[arg], "").unwrap(),
                ))
            }
            Rvalue::Format(o, spec) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                // (A `T?`'s debug form, as in generic code: `null` or the value's.)
                if pikoc_sema::format::is_compound(&t)
                    || (matches!(t, Ty::Nullable(_)) && spec.kind == Kind::Debug)
                {
                    let text = self.debug_value(&t, v);
                    // Width, fill and alignment apply to the whole text.
                    let outer = FormatSpec {
                        kind: Kind::Default,
                        ..*spec
                    };
                    return Some(self.format(&Ty::Str, text, &outer));
                }
                Some(self.format(&t, v, spec))
            }
            Rvalue::Aggregate(t, ops) => {
                let st = self.struct_llty(t);
                let Ty::Struct(sid, _, args) = t else {
                    unreachable!("aggregate of {t}")
                };
                let mut agg = st.get_undef();
                let mut index = 0;
                let owner = Ty::type_owner(*sid);
                for (o, (_, fty)) in ops.iter().zip(&self.p.layout(*sid).fields) {
                    if self.ty(&fty.subst(owner, args)).is_none() {
                        continue;
                    }
                    let v = self.operand(fx, o).expect("field value");
                    agg = self
                        .b
                        .build_insert_value(agg, v, index, "")
                        .unwrap()
                        .into_struct_value();
                    index += 1;
                }
                Some(agg.into())
            }
            Rvalue::Ref(place) => self.place_ptr(fx, place).map(Into::into),
            Rvalue::Tuple(t, ops) => {
                let lt = self.ty(t).expect("aggregate type");
                let mut agg = match t {
                    Ty::Fixed(..) => lt.into_array_type().get_undef().as_basic_value_enum(),
                    _ => lt.into_struct_type().get_undef().as_basic_value_enum(),
                };
                for (i, o) in ops.iter().enumerate() {
                    let Some(v) = self.operand(fx, o) else {
                        continue;
                    };
                    agg = match agg {
                        BasicValueEnum::ArrayValue(a) => self
                            .b
                            .build_insert_value(a, v, i as u32, "")
                            .unwrap()
                            .as_basic_value_enum(),
                        BasicValueEnum::StructValue(st) => self
                            .b
                            .build_insert_value(st, v, i as u32, "")
                            .unwrap()
                            .as_basic_value_enum(),
                        _ => unreachable!(),
                    };
                }
                Some(agg)
            }
            Rvalue::Repeat(o, n) => {
                let et = self.operand_ty(fx, o);
                let v = self.operand(fx, o);
                let at = self.elem_ty(&et).array_type(*n as u32);
                let mut agg = at.get_undef();
                if let Some(v) = v {
                    for i in 0..*n {
                        agg = self
                            .b
                            .build_insert_value(agg, v, i as u32, "")
                            .unwrap()
                            .into_array_value();
                    }
                }
                Some(agg.into())
            }
            Rvalue::ArrayNew(elem, ops) => {
                let size = self.size_of(elem);
                let n = self.i64().const_int(ops.len() as u64, false);
                let layout = self.layout(elem);
                let a = basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_array_new"),
                            &[size.into(), n.into(), layout.into()],
                            "",
                        )
                        .unwrap(),
                )
                .into_pointer_value();
                for (i, o) in ops.iter().enumerate() {
                    if let Some(v) = self.operand(fx, o) {
                        let idx = self.i64().const_int(i as u64, false);
                        let p = self.array_elem(a, elem, idx);
                        self.b.build_store(p, v).unwrap();
                    }
                }
                Some(a.into())
            }
            Rvalue::ArraySlice(a, b, c) => {
                let Ty::Array(elem) = self.operand_ty(fx, a) else {
                    unreachable!("slice of non-array")
                };
                let arr = self.operand(fx, a)?;
                let start = self.operand(fx, b)?;
                let end = self.operand(fx, c)?;
                let size = self.size_of(&elem);
                Some(basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_array_slice"),
                            &[arr.into(), size.into(), start.into(), end.into()],
                            "",
                        )
                        .unwrap(),
                ))
            }
            Rvalue::ArrayLen(o) => {
                let a = self.operand(fx, o)?.into_pointer_value();
                Some(self.array_len(a).into())
            }
            Rvalue::ArrayPush(a, v) => {
                let Ty::Array(elem) = self.operand_ty(fx, a) else {
                    unreachable!("push to non-array")
                };
                let arr = self.operand(fx, a)?;
                let val = self.operand(fx, v);
                let size = self.size_of(&elem);
                let slot = basic(
                    self.b
                        .build_call(self.rt("pikoc_array_push"), &[arr.into(), size.into()], "")
                        .unwrap(),
                )
                .into_pointer_value();
                if let Some(val) = val {
                    self.b.build_store(slot, val).unwrap();
                    if self.p.traced(&elem) {
                        self.barrier(slot, &elem);
                    }
                }
                None
            }
            Rvalue::ArrayPop(a) => {
                let Ty::Array(elem) = self.operand_ty(fx, a) else {
                    unreachable!("pop from non-array")
                };
                let arr = self.operand(fx, a)?.into_pointer_value();
                let popped = basic(
                    self.b
                        .build_call(self.rt("pikoc_array_pop"), &[arr.into()], "")
                        .unwrap(),
                )
                .into_int_value();
                let popped = self
                    .b
                    .build_int_compare(IntPredicate::NE, popped, self.i32().const_zero(), "")
                    .unwrap();
                // The removed element is at the new length (still inside the allocation, which
                // always has room for at least 4 elements, so the load is safe when empty too).
                let len = self.array_len(arr);
                let p = self.array_elem(arr, &elem, len);
                let v = self.b.build_load(self.elem_ty(&elem), p, "").unwrap();
                // The slot forgets what it held, so the collector doesn't keep a popped object
                // alive (#72). (Clearing a reference needs no barrier.)
                if self.p.traced(&elem) {
                    let zero = self.elem_ty(&elem).const_zero();
                    self.b.build_store(p, zero).unwrap();
                }
                if matches!(*elem, Ty::Nullable(_)) {
                    // A nullable element is its own result (`T??` is `T?`): `null` when empty.
                    let null = self.ty(&elem).expect("nullable").const_zero();
                    return Some(self.b.build_select(popped, v, null, "").unwrap());
                }
                Some(self.wrap_flagged(&elem, popped, v))
            }
            Rvalue::Variant(eid, v, ops) => {
                // (A generic enum's instance: the destination's type, #51.)
                let enum_t = match fx.dest.clone().map(|t| t.erase()) {
                    Some(t @ Ty::Enum(e, _, _)) if e == *eid => t,
                    _ => Ty::Enum(
                        *eid,
                        self.p.enum_layout(*eid).name.as_str().into(),
                        std::sync::Arc::from([]),
                    ),
                };
                let et = self.enum_llty(&enum_t);
                let slot = self.entry_alloca(et.into(), "variant");
                let tag = self.b.build_struct_gep(et, slot, 0, "tag").unwrap();
                self.b
                    .build_store(tag, self.i32().const_int(u64::from(*v), false))
                    .unwrap();
                for (i, o) in ops.iter().enumerate() {
                    if let Some(val) = self.operand(fx, o) {
                        let p = self.variant_field_ptr(&enum_t, *v, i as u32, slot);
                        self.b.build_store(p, val).unwrap();
                    }
                }
                Some(self.b.build_load(et, slot, "").unwrap())
            }
            Rvalue::New(t) => {
                let Ty::Class(sid, _, _) = t else {
                    unreachable!("new of {t}")
                };
                let size = self.struct_llty(t).size_of().expect("sized class");
                let layout = self.object_layout(t);
                let obj = basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_gc_alloc"),
                            &[size.into(), layout.into()],
                            "obj",
                        )
                        .unwrap(),
                )
                .into_pointer_value();
                // The header points at the class's metadata.
                let info = self.class_infos[sid.0 as usize].expect("class info");
                self.b.build_store(obj, info.as_pointer_value()).unwrap();
                Some(obj.into())
            }
            Rvalue::ToIface(o, it) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                let data = match t {
                    Ty::Class(..) => v.into_pointer_value(),
                    _ => {
                        // Box the struct.
                        let size = self.size_of(&t);
                        let layout = self.layout(&t);
                        let b = basic(
                            self.b
                                .build_call(
                                    self.rt("pikoc_gc_alloc"),
                                    &[size.into(), layout.into()],
                                    "box",
                                )
                                .unwrap(),
                        )
                        .into_pointer_value();
                        self.b.build_store(b, v).unwrap();
                        b
                    }
                };
                let fat = self.iface_ty().get_undef();
                let fat = self.b.build_insert_value(fat, data, 0, "").unwrap();
                let table = self.itables[*it as usize];
                Some(
                    self.b
                        .build_insert_value(fat, table, 1, "")
                        .unwrap()
                        .as_basic_value_enum(),
                )
            }
            Rvalue::Closure(f, ops) => {
                // The environment: the captures in a heap tuple (none: a null pointer).
                let env = if ops.is_empty() {
                    self.ptr().const_null()
                } else {
                    let tys: Vec<Ty> = ops.iter().map(|o| self.operand_ty(fx, o)).collect();
                    let tt = Ty::Tuple(tys);
                    let st = self.ty(&tt).expect("tuple").into_struct_type();
                    let size = self.size_of(&tt);
                    let layout = self.layout(&tt);
                    let env = basic(
                        self.b
                            .build_call(
                                self.rt("pikoc_gc_alloc"),
                                &[size.into(), layout.into()],
                                "env",
                            )
                            .unwrap(),
                    )
                    .into_pointer_value();
                    for (i, o) in ops.iter().enumerate() {
                        if let Some(v) = self.operand(fx, o) {
                            let p = self.b.build_struct_gep(st, env, i as u32, "").unwrap();
                            self.b.build_store(p, v).unwrap();
                        }
                    }
                    env
                };
                let fnptr = self.fns[f.0 as usize].as_global_value().as_pointer_value();
                let v = self.iface_ty().get_undef();
                let v = self.b.build_insert_value(v, fnptr, 0, "").unwrap();
                Some(
                    self.b
                        .build_insert_value(v, env, 1, "")
                        .unwrap()
                        .as_basic_value_enum(),
                )
            }
            Rvalue::BoxNew(t, o) => {
                let size = self.size_of(t);
                let layout = self.layout(t);
                let cell = basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_gc_alloc"),
                            &[size.into(), layout.into()],
                            "cell",
                        )
                        .unwrap(),
                )
                .into_pointer_value();
                if let Some(v) = self.operand(fx, o) {
                    self.b.build_store(cell, v).unwrap();
                }
                Some(cell.into())
            }
            Rvalue::Hash(o) => {
                let t = self.operand_ty(fx, o).erase();
                let v = self.operand(fx, o)?;
                let i64t = self.i64();
                let r = match &t {
                    Ty::Str => self
                        .b
                        .build_call(self.rt("pikoc_hash_str"), &[v.into()], "")
                        .unwrap(),
                    _ => {
                        let bits = match &t {
                            Ty::Int(it) => self
                                .b
                                .build_int_cast_sign_flag(v.into_int_value(), i64t, it.signed(), "")
                                .unwrap(),
                            Ty::Float(ft) => {
                                let d = match ft {
                                    FloatTy::F64 => v.into_float_value(),
                                    FloatTy::F32 => self
                                        .b
                                        .build_float_ext(
                                            v.into_float_value(),
                                            self.cx.f64_type(),
                                            "",
                                        )
                                        .unwrap(),
                                };
                                // (`-0.0 == 0.0`: adding 0.0 makes them one. So are all NaNs.)
                                let zero = self.cx.f64_type().const_zero();
                                let d = self.b.build_float_add(d, zero, "").unwrap();
                                let bits =
                                    self.b.build_bit_cast(d, i64t, "").unwrap().into_int_value();
                                let nan = self
                                    .b
                                    .build_float_compare(FloatPredicate::UNO, d, d, "")
                                    .unwrap();
                                self.b
                                    .build_select(
                                        nan,
                                        i64t.const_int(f64::NAN.to_bits(), false),
                                        bits,
                                        "",
                                    )
                                    .unwrap()
                                    .into_int_value()
                            }
                            _ => self
                                .b
                                .build_int_z_extend(v.into_int_value(), i64t, "")
                                .unwrap(),
                        };
                        self.b
                            .build_call(self.rt("pikoc_hash_u64"), &[bits.into()], "")
                            .unwrap()
                    }
                };
                Some(basic(r))
            }
            Rvalue::HashCombine(a, b) => {
                let x = self.operand(fx, a)?;
                let y = self.operand(fx, b)?;
                Some(basic(
                    self.b
                        .build_call(self.rt("pikoc_hash_combine"), &[x.into(), y.into()], "")
                        .unwrap(),
                ))
            }
            Rvalue::IfaceData(o) => {
                let v = self.operand(fx, o)?;
                Some(
                    self.b
                        .build_extract_value(v.into_struct_value(), 0, "data")
                        .unwrap(),
                )
            }
            Rvalue::SetException(o, t) => {
                let v = self.operand(fx, o)?;
                let tag = self.operand(fx, t)?;
                let slot = self.exception_slot();
                self.b.build_store(slot, v).unwrap();
                let tslot = self.exception_tag_slot();
                self.b.build_store(tslot, tag).unwrap();
                None
            }
            Rvalue::ExceptionTag => {
                let tslot = self.exception_tag_slot();
                Some(self.b.build_load(self.i32(), tslot, "tag").unwrap())
            }
            Rvalue::TakeException(_) => {
                let slot = self.exception_slot();
                let ptr = self.ptr();
                let v = self.b.build_load(ptr, slot, "exc").unwrap();
                self.b.build_store(slot, ptr.const_null()).unwrap();
                Some(v)
            }
            Rvalue::Comptime(..) => unreachable!("comptime code runs before code generation"),
            Rvalue::FnAddr(f) => Some(
                self.fns[f.0 as usize]
                    .as_global_value()
                    .as_pointer_value()
                    .into(),
            ),
            Rvalue::ExceptionPending => {
                let slot = self.exception_slot();
                let ptr = self.ptr();
                let v = self
                    .b
                    .build_load(ptr, slot, "exc")
                    .unwrap()
                    .into_pointer_value();
                Some(self.b.build_is_not_null(v, "pending").unwrap().into())
            }
            Rvalue::InstanceOf(o, class) => {
                let sid = &mir::class_id(class);
                let v = self.operand(fx, o)?;
                let info = self.class_infos[sid.0 as usize].expect("class info");
                let r = basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_instance_of"),
                            &[v.into(), info.as_pointer_value().into()],
                            "",
                        )
                        .unwrap(),
                )
                .into_int_value();
                Some(
                    self.b
                        .build_int_compare(IntPredicate::NE, r, self.i32().const_zero(), "")
                        .unwrap()
                        .into(),
                )
            }
            Rvalue::ShowEnter(o) => {
                let v = self.operand(fx, o)?;
                let r = basic(
                    self.b
                        .build_call(self.rt("pikoc_show_enter"), &[v.into()], "")
                        .unwrap(),
                )
                .into_int_value();
                Some(
                    self.b
                        .build_int_compare(IntPredicate::NE, r, self.i32().const_zero(), "")
                        .unwrap()
                        .into(),
                )
            }
            Rvalue::ShowLeave(o) => {
                let v = self.operand(fx, o)?;
                self.b
                    .build_call(self.rt("pikoc_show_leave"), &[v.into()], "")
                    .unwrap();
                None
            }
            Rvalue::Tag(o) | Rvalue::UnknownTag(o) => {
                let v = self.operand(fx, o)?;
                Some(
                    self.b
                        .build_extract_value(v.into_struct_value(), 0, "tag")
                        .unwrap(),
                )
            }
            Rvalue::ToUnknown(o, tag) => {
                // `{ tag, payload }` (#53); no payload is a null pointer.
                let payload = match o {
                    Operand::Const(Const::Void) => self.ptr().const_null().into(),
                    _ => self.operand(fx, o)?,
                };
                let t = self.ty(&Ty::Unknown).expect("a type").into_struct_type();
                let v = self
                    .b
                    .build_insert_value(
                        t.get_undef(),
                        self.i32().const_int(u64::from(*tag), false),
                        0,
                        "",
                    )
                    .unwrap();
                let v = self.b.build_insert_value(v, payload, 1, "").unwrap();
                Some(v.into_struct_value().into())
            }
            Rvalue::IfaceToUnknown(o) => {
                let fat = self.operand(fx, o)?.into_struct_value();
                let data = self.b.build_extract_value(fat, 0, "data").unwrap();
                let table = self
                    .b
                    .build_extract_value(fat, 1, "itable")
                    .unwrap()
                    .into_pointer_value();
                let word = if self.ptr == 4 {
                    self.i32()
                } else {
                    self.i64()
                };
                let back = word.const_int(u64::MAX, true);
                let at = unsafe { self.b.build_gep(word, table, &[back], "tag").unwrap() };
                let tag = self.b.build_load(word, at, "tag").unwrap().into_int_value();
                let tag = self
                    .b
                    .build_int_truncate_or_bit_cast(tag, self.i32(), "tag")
                    .unwrap();
                let t = self.ty(&Ty::Unknown).expect("a type").into_struct_type();
                let v = self
                    .b
                    .build_insert_value(t.get_undef(), tag, 0, "")
                    .unwrap();
                let v = self.b.build_insert_value(v, data, 1, "").unwrap();
                Some(v.into_struct_value().into())
            }
            Rvalue::FromUnknown(o, _) => {
                let v = self.operand(fx, o)?;
                Some(
                    self.b
                        .build_extract_value(v.into_struct_value(), 1, "payload")
                        .unwrap(),
                )
            }
            Rvalue::WrapSome(o, t) => {
                let v = self.operand(fx, o)?;
                let Ty::Nullable(inner) = t else {
                    unreachable!("wrap into {t}")
                };
                let yes = self.cx.bool_type().const_int(1, false);
                Some(self.wrap_flagged(inner, yes, v))
            }
            Rvalue::IsNull(o) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                Some(self.is_null(&t, v).into())
            }
            Rvalue::Unwrap(o) => {
                let t = self.operand_ty(fx, o);
                let v = self.operand(fx, o)?;
                Some(self.payload(&t, v))
            }
            Rvalue::InBounds(i, n) => {
                let i = self.operand(fx, i)?.into_int_value();
                let n = self.operand(fx, n)?.into_int_value();
                Some(
                    self.b
                        .build_int_compare(IntPredicate::ULT, i, n, "")
                        .unwrap()
                        .into(),
                )
            }
            Rvalue::Overflows(op, a, b) | Rvalue::Wrapping(op, a, b) => {
                let Ty::Int(it) = self.operand_ty(fx, a).erase() else {
                    unreachable!("integer arithmetic")
                };
                let x = self.operand(fx, a)?.into_int_value();
                let y = self.operand(fx, b)?.into_int_value();
                if let Rvalue::Wrapping(..) = rv {
                    // Plain LLVM arithmetic wraps.
                    return Some(
                        match op {
                            BinOp::Add => self.b.build_int_add(x, y, ""),
                            BinOp::Sub => self.b.build_int_sub(x, y, ""),
                            _ => self.b.build_int_mul(x, y, ""),
                        }
                        .unwrap()
                        .into(),
                    );
                }
                let name = format!(
                    "llvm.{}{}.with.overflow",
                    if it.signed() { "s" } else { "u" },
                    match op {
                        BinOp::Add => "add",
                        BinOp::Sub => "sub",
                        _ => "mul",
                    }
                );
                let f = self.intrinsic(&name, &[x.get_type().into()]);
                let r = basic(self.b.build_call(f, &[x.into(), y.into()], "").unwrap())
                    .into_struct_value();
                Some(self.b.build_extract_value(r, 1, "").unwrap())
            }
            Rvalue::StrSlice(o, a, b) => {
                let s = self.operand(fx, o)?;
                let a = self.operand(fx, a)?;
                let b = self.operand(fx, b)?;
                Some(basic(
                    self.b
                        .build_call(
                            self.rt("pikoc_str_slice"),
                            &[s.into(), a.into(), b.into()],
                            "",
                        )
                        .unwrap(),
                ))
            }
            Rvalue::StrLen(o) => {
                let s = self.operand(fx, o)?.into_pointer_value();
                Some(self.str_len(s).into())
            }
            Rvalue::StrCharAt(o, i) => {
                let s = self.operand(fx, o)?.into_pointer_value();
                let i = self.operand(fx, i)?.into_int_value();
                // Unsigned compare: negative indices are out of bounds too.
                let len = self.str_len(s);
                let bad = self
                    .b
                    .build_int_compare(IntPredicate::UGE, i, len, "")
                    .unwrap();
                self.check(fx, bad, panics::INDEX, loc);
                let [f, fl, l, c] = self.loc_args(loc);
                let r = self
                    .b
                    .build_call(
                        self.rt("pikoc_str_char_at"),
                        &[s.into(), i.into(), f, fl, l, c],
                        "",
                    )
                    .unwrap();
                Some(basic(r))
            }
        }
    }

    /// A `T?` from a presence flag and a value (null when `present` is false).
    fn wrap_flagged(
        &self,
        inner: &Ty,
        present: IntValue<'ctx>,
        v: BasicValueEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        if inner.is_ref() {
            let null = self.ptr().const_null();
            return self.b.build_select(present, v, null.into(), "").unwrap();
        }
        let st = self
            .ty(&Ty::Nullable(Box::new(inner.clone())))
            .expect("nullable")
            .into_struct_type();
        let s = self
            .b
            .build_insert_value(st.get_undef(), present, 0, "")
            .unwrap();
        self.b
            .build_insert_value(s, v, 1, "")
            .unwrap()
            .as_basic_value_enum()
    }

    fn is_null(&self, t: &Ty, v: BasicValueEnum<'ctx>) -> IntValue<'ctx> {
        match t {
            Ty::Nullable(inner) if inner.is_ref() => {
                self.b.build_is_null(v.into_pointer_value(), "").unwrap()
            }
            Ty::Nullable(_) => {
                let flag = self
                    .b
                    .build_extract_value(v.into_struct_value(), 0, "")
                    .unwrap()
                    .into_int_value();
                self.b.build_not(flag, "").unwrap()
            }
            _ => self.cx.bool_type().const_zero(),
        }
    }

    fn payload(&self, t: &Ty, v: BasicValueEnum<'ctx>) -> BasicValueEnum<'ctx> {
        match t {
            Ty::Nullable(inner) if !inner.is_ref() => self
                .b
                .build_extract_value(v.into_struct_value(), 1, "")
                .unwrap(),
            _ => v,
        }
    }

    /// `==` on values of type `t`: field by field for structs, tuples, fixed arrays, ranges.
    fn value_eq(
        &mut self,
        t: &Ty,
        x: BasicValueEnum<'ctx>,
        y: BasicValueEnum<'ctx>,
    ) -> IntValue<'ctx> {
        let parts: Vec<Ty> = match t {
            Ty::Struct(sid, _, args) => self
                .p
                .layout(*sid)
                .fields
                .iter()
                .map(|(_, t)| t.subst(Ty::type_owner(*sid), args))
                .filter(|t| self.ty(t).is_some())
                .collect(),
            Ty::Tuple(ts) => ts.clone(),
            Ty::Range(it) => vec![Ty::Int(*it); 3],
            // (Big ones as a loop, not one comparison per element: #73.)
            Ty::Fixed(e, n) if *n > FIXED_EQ_UNROLL && x.is_array_value() => {
                return self.fixed_eq_loop(e, *n, x, y);
            }
            Ty::Fixed(e, n) => vec![(**e).clone(); *n as usize],
            Ty::Str => return self.str_binary(BinOp::Eq, x, y).into_int_value(),
            // Identity (pointers: the address).
            Ty::Class(..) | Ty::Ref(_) => {
                let (a, b) = (
                    self.b
                        .build_ptr_to_int(x.into_pointer_value(), self.i64(), "")
                        .unwrap(),
                    self.b
                        .build_ptr_to_int(y.into_pointer_value(), self.i64(), "")
                        .unwrap(),
                );
                return self
                    .b
                    .build_int_compare(IntPredicate::EQ, a, b, "")
                    .unwrap();
            }
            Ty::Enum(..) => {
                let f = self.enum_eq_fn(t);
                let et = self.enum_llty(t);
                let a = self.entry_alloca(et.into(), "eq.a");
                let b = self.entry_alloca(et.into(), "eq.b");
                self.b.build_store(a, x).unwrap();
                self.b.build_store(b, y).unwrap();
                return basic(self.b.build_call(f, &[a.into(), b.into()], "").unwrap())
                    .into_int_value();
            }
            // References: the runtime's comparisons are null-safe.
            Ty::Nullable(inner) if inner.is_ref() => return self.value_eq(inner, x, y),
            Ty::Nullable(inner) => {
                // Same presence, and equal payloads if present (a null's payload is zero).
                let (nx, ny) = (self.is_null(t, x), self.is_null(t, y));
                let same = self
                    .b
                    .build_int_compare(IntPredicate::EQ, nx, ny, "")
                    .unwrap();
                let (px, py) = (self.payload(t, x), self.payload(t, y));
                let peq = self.value_eq(inner, px, py);
                let ok = self.b.build_or(nx, peq, "").unwrap();
                return self.b.build_and(same, ok, "").unwrap();
            }
            Ty::Float(_) => {
                return self
                    .b
                    .build_float_compare(
                        FloatPredicate::OEQ,
                        x.into_float_value(),
                        y.into_float_value(),
                        "",
                    )
                    .unwrap();
            }
            _ => {
                return self
                    .b
                    .build_int_compare(IntPredicate::EQ, x.into_int_value(), y.into_int_value(), "")
                    .unwrap();
            }
        };
        let mut acc = self.cx.bool_type().const_int(1, false);
        for (i, pt) in parts.iter().enumerate() {
            let (a, b) = match (x, y) {
                (BasicValueEnum::ArrayValue(a), BasicValueEnum::ArrayValue(b)) => (
                    self.b.build_extract_value(a, i as u32, "").unwrap(),
                    self.b.build_extract_value(b, i as u32, "").unwrap(),
                ),
                _ => (
                    self.b
                        .build_extract_value(x.into_struct_value(), i as u32, "")
                        .unwrap(),
                    self.b
                        .build_extract_value(y.into_struct_value(), i as u32, "")
                        .unwrap(),
                ),
            };
            let eq = self.value_eq(pt, a, b);
            acc = self.b.build_and(acc, eq, "").unwrap();
        }
        acc
    }

    /// `==` on fixed arrays longer than [`FIXED_EQ_UNROLL`]: a loop over the elements (in
    /// memory), ending at the first that differs.
    fn fixed_eq_loop(
        &mut self,
        e: &Ty,
        n: u64,
        x: BasicValueEnum<'ctx>,
        y: BasicValueEnum<'ctx>,
    ) -> IntValue<'ctx> {
        let at = x.get_type().into_array_type();
        let et = at.get_element_type();
        let (pa, pb) = (
            self.entry_alloca(at.into(), "eq.a"),
            self.entry_alloca(at.into(), "eq.b"),
        );
        let slot = self.entry_alloca(self.i64().into(), "eq.i");
        let res = self.entry_alloca(self.cx.bool_type().into(), "eq.r");
        self.b.build_store(pa, x).unwrap();
        self.b.build_store(pb, y).unwrap();
        self.b.build_store(slot, self.i64().const_zero()).unwrap();
        self.b
            .build_store(res, self.cx.bool_type().const_int(1, false))
            .unwrap();
        let f = self
            .b
            .get_insert_block()
            .and_then(|b| b.get_parent())
            .expect("inside a function");
        let head = self.cx.append_basic_block(f, "eq.head");
        let body = self.cx.append_basic_block(f, "eq.body");
        let next = self.cx.append_basic_block(f, "eq.next");
        let done = self.cx.append_basic_block(f, "eq.done");
        self.b.build_unconditional_branch(head).unwrap();
        self.b.position_at_end(head);
        let i = self
            .b
            .build_load(self.i64(), slot, "")
            .unwrap()
            .into_int_value();
        let more = self
            .b
            .build_int_compare(IntPredicate::ULT, i, self.i64().const_int(n, false), "")
            .unwrap();
        self.b.build_conditional_branch(more, body, done).unwrap();
        self.b.position_at_end(body);
        let zero = self.i64().const_zero();
        // SAFETY: `i < n`, inside both arrays.
        let (ea, eb) = unsafe {
            (
                self.b.build_in_bounds_gep(at, pa, &[zero, i], "").unwrap(),
                self.b.build_in_bounds_gep(at, pb, &[zero, i], "").unwrap(),
            )
        };
        let a = self.b.build_load(et, ea, "").unwrap();
        let b = self.b.build_load(et, eb, "").unwrap();
        let eq = self.value_eq(e, a, b);
        self.b.build_store(res, eq).unwrap();
        self.b.build_conditional_branch(eq, next, done).unwrap();
        self.b.position_at_end(next);
        let i1 = self
            .b
            .build_int_add(i, self.i64().const_int(1, false), "")
            .unwrap();
        self.b.build_store(slot, i1).unwrap();
        self.b.build_unconditional_branch(head).unwrap();
        self.b.position_at_end(done);
        self.b
            .build_load(self.cx.bool_type(), res, "")
            .unwrap()
            .into_int_value()
    }

    /// `pikoc.eq.<Name>(ptr, ptr) -> i1`: same variant and equal payload fields.
    fn enum_eq_fn(&mut self, t: &Ty) -> FunctionValue<'ctx> {
        self.without_debug_loc(|g| g.enum_eq_fn_body(t))
    }

    fn enum_eq_fn_body(&mut self, t: &Ty) -> FunctionValue<'ctx> {
        let Ty::Enum(eid, _, args) = t else {
            unreachable!("enum equality of {t}")
        };
        let eid = *eid;
        if let Some(f) = self.enum_eq_fns.get(t) {
            return *f;
        }
        let layout_name = if args.is_empty() {
            self.p.enum_layout(eid).name.clone()
        } else {
            t.to_string()
        };
        let fn_ty = self
            .cx
            .bool_type()
            .fn_type(&[self.ptr().into(), self.ptr().into()], false);
        let f = self.m.add_function(
            &format!("pikoc.eq.{layout_name}"),
            fn_ty,
            Some(Linkage::Internal),
        );
        self.enum_eq_fns.insert(t.clone(), f);
        let saved = self.b.get_insert_block();
        let entry = self.cx.append_basic_block(f, "entry");
        let yes = self.cx.append_basic_block(f, "equal");
        let no = self.cx.append_basic_block(f, "different");
        self.b.position_at_end(entry);
        let (a, b) = (
            f.get_nth_param(0).unwrap().into_pointer_value(),
            f.get_nth_param(1).unwrap().into_pointer_value(),
        );
        let et = self.enum_llty(t);
        let load_tag = |g: &Self, p: PointerValue<'ctx>| {
            let tp = g.b.build_struct_gep(et, p, 0, "").unwrap();
            g.b.build_load(g.i32(), tp, "").unwrap().into_int_value()
        };
        let (ta, tb) = (load_tag(self, a), load_tag(self, b));
        let same = self
            .b
            .build_int_compare(IntPredicate::EQ, ta, tb, "")
            .unwrap();
        let dispatch = self.cx.append_basic_block(f, "dispatch");
        self.b.build_conditional_branch(same, dispatch, no).unwrap();
        let n = self.p.enum_layout(eid).variants.len();
        let variants: Vec<Vec<Ty>> = (0..n as u32)
            .map(|v| {
                self.variant_fields(t, v)
                    .into_iter()
                    .map(|(_, f)| f)
                    .collect()
            })
            .collect();
        let mut cases = Vec::new();
        for (vi, fields) in variants.iter().enumerate() {
            if fields.is_empty() {
                continue;
            }
            let bb = self.cx.append_basic_block(f, "variant");
            cases.push((self.i32().const_int(vi as u64, false), bb));
            self.b.position_at_end(bb);
            let mut acc = self.cx.bool_type().const_int(1, false);
            for (i, ft) in fields.iter().enumerate() {
                let Some(lt) = self.ty(ft) else { continue };
                let pa = self.variant_field_ptr(t, vi as u32, i as u32, a);
                let pb = self.variant_field_ptr(t, vi as u32, i as u32, b);
                let x = self.b.build_load(lt, pa, "").unwrap();
                let y = self.b.build_load(lt, pb, "").unwrap();
                let eq = self.value_eq(ft, x, y);
                acc = self.b.build_and(acc, eq, "").unwrap();
            }
            self.b.build_return(Some(&acc)).unwrap();
        }
        self.b.position_at_end(dispatch);
        self.b.build_switch(ta, yes, &cases).unwrap();
        self.b.position_at_end(yes);
        self.b
            .build_return(Some(&self.cx.bool_type().const_int(1, false)))
            .unwrap();
        self.b.position_at_end(no);
        self.b
            .build_return(Some(&self.cx.bool_type().const_zero()))
            .unwrap();
        if let Some(bb) = saved {
            self.b.position_at_end(bb);
        }
        f
    }

    /// The debug text of an enum at `this`, returned from inside the helper `f`:
    /// `Shape.Circle(r: 1)`, `Color.Red`.
    fn debug_enum_body(&mut self, t: &Ty, f: FunctionValue<'ctx>, this: PointerValue<'ctx>) {
        let Ty::Enum(eid, _, _) = t else {
            unreachable!("debug text of {t}")
        };
        let layout = self.p.enum_layout(*eid);
        let name = layout.name.clone();
        let variants: Vec<VariantInfo> = layout
            .variants
            .iter()
            .enumerate()
            .map(|(vi, v)| {
                (
                    v.name.clone(),
                    self.variant_fields(t, vi as u32),
                    v.has_parens,
                )
            })
            .collect();
        let et = self.enum_llty(t);
        let tp = self.b.build_struct_gep(et, this, 0, "").unwrap();
        let tag = self
            .b
            .build_load(self.i32(), tp, "")
            .unwrap()
            .into_int_value();
        let dispatch = self.b.get_insert_block().unwrap();
        let mut cases = Vec::new();
        let mut default = None;
        for (vi, (vname, fields, parens)) in variants.iter().enumerate() {
            let bb = self.cx.append_basic_block(f, "variant");
            if default.is_none() {
                default = Some(bb);
            }
            cases.push((self.i32().const_int(vi as u64, false), bb));
            self.b.position_at_end(bb);
            let text: BasicValueEnum = if fields.is_empty() && !parens {
                self.str_literal(&format!("{name}.{vname}")).into()
            } else {
                let mut acc: BasicValueEnum = self.str_literal(&format!("{name}.{vname}(")).into();
                for (i, (fname, ft)) in fields.iter().enumerate() {
                    let sep = if i == 0 {
                        format!("{fname}: ")
                    } else {
                        format!(", {fname}: ")
                    };
                    let sep = self.str_literal(&sep).into();
                    acc = self.concat(acc, sep);
                    let p = self.variant_field_ptr(t, vi as u32, i as u32, this);
                    let t = self.debug_at(ft, p);
                    acc = self.concat(acc, t);
                }
                let close = self.str_literal(")").into();
                self.concat(acc, close)
            };
            self.b.build_return(Some(&text)).unwrap();
        }
        self.b.position_at_end(dispatch);
        match default {
            Some(d) => {
                self.b.build_switch(tag, d, &cases).unwrap();
            }
            None => {
                self.b.build_unreachable().unwrap();
            }
        }
    }

    /// The debug text of a value, via a generated `pikoc.debug.<n>` helper.
    fn debug_value(&mut self, t: &Ty, v: BasicValueEnum<'ctx>) -> BasicValueEnum<'ctx> {
        if let Ty::Class(sid, _, _) = t {
            let _ = v;
            let name = format!("<{}>", self.p.layout(*sid).name);
            return self.str_literal(&name).into();
        }
        if let Ty::Nullable(_) = t {
            let tmp = self.entry_alloca(self.ty(t).expect("nullable"), "debug.arg");
            self.b.build_store(tmp, v).unwrap();
            return self.debug_at(t, tmp);
        }
        let f = self.debug_fn(t);
        let tmp = self.entry_alloca(self.ty(t).expect("debuggable type"), "debug.arg");
        self.b.build_store(tmp, v).unwrap();
        basic(self.b.build_call(f, &[tmp.into()], "").unwrap())
    }

    fn concat(&self, a: BasicValueEnum<'ctx>, b: BasicValueEnum<'ctx>) -> BasicValueEnum<'ctx> {
        basic(
            self.b
                .build_call(self.rt("pikoc_str_concat"), &[a.into(), b.into()], "")
                .unwrap(),
        )
    }

    /// The debug text of the value at `p` (of type `t`).
    fn debug_at(&mut self, t: &Ty, p: PointerValue<'ctx>) -> BasicValueEnum<'ctx> {
        if let Ty::Class(sid, _, _) = t {
            let name = format!("<{}>", self.p.layout(*sid).name);
            return self.str_literal(&name).into();
        }
        if let Ty::Nullable(inner) = t {
            // "null", or the payload's debug text.
            let lt = self.ty(t).expect("nullable");
            let v = self.b.build_load(lt, p, "").unwrap();
            let is_null = self.is_null(t, v);
            let f = self
                .b
                .get_insert_block()
                .and_then(|b| b.get_parent())
                .expect("inside a function");
            let null_bb = self.cx.append_basic_block(f, "null");
            let some_bb = self.cx.append_basic_block(f, "some");
            let join = self.cx.append_basic_block(f, "join");
            self.b
                .build_conditional_branch(is_null, null_bb, some_bb)
                .unwrap();
            self.b.position_at_end(null_bb);
            let null_text: BasicValueEnum = self.str_literal("null").into();
            self.b.build_unconditional_branch(join).unwrap();
            self.b.position_at_end(some_bb);
            let pp = if inner.is_ref() {
                p
            } else {
                self.b
                    .build_struct_gep(lt.into_struct_type(), p, 1, "")
                    .unwrap()
            };
            let text = self.debug_at(inner, pp);
            let some_end = self.b.get_insert_block().unwrap();
            self.b.build_unconditional_branch(join).unwrap();
            self.b.position_at_end(join);
            let phi = self.b.build_phi(self.ptr(), "").unwrap();
            phi.add_incoming(&[(&null_text, null_bb), (&text, some_end)]);
            return phi.as_basic_value();
        }
        if pikoc_sema::format::is_compound(t) {
            let g = self.debug_fn(t);
            return basic(self.b.build_call(g, &[p.into()], "").unwrap());
        }
        let Some(lt) = self.ty(t) else {
            return self.str_literal("").into();
        };
        let v = self.b.build_load(lt, p, "").unwrap();
        let debug = FormatSpec {
            kind: Kind::Debug,
            ..FormatSpec::default()
        };
        self.format(t, v, &debug)
    }

    /// `pikoc.debug.<n>(ptr) -> PikocStr*` for a struct, tuple, array or range: the same text as
    /// the interpreter's `debug_value`.
    fn debug_fn(&mut self, t: &Ty) -> FunctionValue<'ctx> {
        self.without_debug_loc(|g| g.debug_fn_body(t))
    }

    fn debug_fn_body(&mut self, t: &Ty) -> FunctionValue<'ctx> {
        if let Some(f) = self.debug_fns.get(t) {
            return *f;
        }
        let fn_ty = self.ptr().fn_type(&[self.ptr().into()], false);
        let name = match t {
            Ty::Struct(sid, _, _) => format!("pikoc.debug.{}", self.p.layout(*sid).name),
            _ => format!("pikoc.debug.{}", self.debug_fns.len()),
        };
        let f = self.m.add_function(&name, fn_ty, Some(Linkage::Internal));
        self.debug_fns.insert(t.clone(), f);
        let saved = self.b.get_insert_block();
        let entry = self.cx.append_basic_block(f, "entry");
        self.b.position_at_end(entry);
        let this = f.get_nth_param(0).unwrap().into_pointer_value();
        let lt = self.ty(t).expect("debuggable type");
        if let Ty::Enum(..) = t {
            self.debug_enum_body(t, f, this);
            if let Some(bb) = saved {
                self.b.position_at_end(bb);
            }
            return f;
        }
        let text = match t {
            Ty::Struct(sid, _, args) => {
                let layout_name = self.p.layout(*sid).name.clone();
                // (An anonymous object's name is its field names: it shows as `{ a: 1 }`, #53.)
                let layout_name = if layout_name.starts_with('{') {
                    String::new()
                } else {
                    format!("{layout_name} ")
                };
                let owner = Ty::type_owner(*sid);
                let fields: Vec<(String, Ty)> = self
                    .p
                    .layout(*sid)
                    .fields
                    .iter()
                    .map(|(n, t)| (n.clone(), t.subst(owner, args)))
                    .collect();
                let st = lt.into_struct_type();
                let mut acc: BasicValueEnum = if fields.is_empty() {
                    self.str_literal(&format!("{layout_name}{{}}")).into()
                } else {
                    self.str_literal(&format!("{layout_name}{{ ")).into()
                };
                let mut index = 0;
                for (i, (name, fty)) in fields.iter().enumerate() {
                    let sep = if i == 0 {
                        format!("{name}: ")
                    } else {
                        format!(", {name}: ")
                    };
                    let sep = self.str_literal(&sep).into();
                    acc = self.concat(acc, sep);
                    if self.ty(fty).is_none() {
                        continue;
                    }
                    let p = self.b.build_struct_gep(st, this, index, "").unwrap();
                    index += 1;
                    let text = self.debug_at(fty, p);
                    acc = self.concat(acc, text);
                }
                if !fields.is_empty() {
                    let close = self.str_literal(" }").into();
                    acc = self.concat(acc, close);
                }
                acc
            }
            Ty::Tuple(ts) => {
                let st = lt.into_struct_type();
                let mut acc: BasicValueEnum = self.str_literal("[").into();
                for (i, et) in ts.iter().enumerate() {
                    if i > 0 {
                        let sep = self.str_literal(", ").into();
                        acc = self.concat(acc, sep);
                    }
                    let p = self.b.build_struct_gep(st, this, i as u32, "").unwrap();
                    let text = self.debug_at(et, p);
                    acc = self.concat(acc, text);
                }
                let close = self.str_literal("]").into();
                self.concat(acc, close)
            }
            Ty::Range(it) => {
                let st = lt.into_struct_type();
                let part = |g: &mut Self, i: u32| {
                    let p = g.b.build_struct_gep(st, this, i, "").unwrap();
                    let v = g.b.build_load(g.int_ty(it.bits()), p, "").unwrap();
                    let (name, arg) = g
                        .primitive_arg(&Ty::Int(*it), v, "pikoc_str_from")
                        .expect("integer");
                    (v, basic(g.b.build_call(g.rt(&name), &[arg], "").unwrap()))
                };
                let (_, a) = part(self, 0);
                let (_, b) = part(self, 1);
                let (sv, s) = part(self, 2);
                let dots = self.str_literal("..").into();
                let ab = self.concat(a, dots);
                let ab = self.concat(ab, b);
                let open = self.str_literal("(").into();
                let stepped = self.concat(open, ab);
                let mid = self.str_literal(").step(").into();
                let stepped = self.concat(stepped, mid);
                let stepped = self.concat(stepped, s);
                let close = self.str_literal(")").into();
                let stepped = self.concat(stepped, close);
                let one = sv.into_int_value().get_type().const_int(1, false);
                let is_one = self
                    .b
                    .build_int_compare(IntPredicate::EQ, sv.into_int_value(), one, "")
                    .unwrap();
                self.b.build_select(is_one, ab, stepped, "").unwrap()
            }
            Ty::Fixed(et, _) | Ty::Array(et) => {
                let (data, len) = match t {
                    Ty::Fixed(_, n) => (this, self.i64().const_int(*n, false)),
                    _ => {
                        let a = self
                            .b
                            .build_load(self.ptr(), this, "")
                            .unwrap()
                            .into_pointer_value();
                        (self.array_data(a), self.array_len(a))
                    }
                };
                let acc = self.b.build_alloca(self.ptr(), "acc").unwrap();
                let i = self.b.build_alloca(self.i64(), "i").unwrap();
                let open: BasicValueEnum = self.str_literal("[").into();
                self.b.build_store(acc, open).unwrap();
                self.b.build_store(i, self.i64().const_zero()).unwrap();
                let cond = self.cx.append_basic_block(f, "cond");
                let body = self.cx.append_basic_block(f, "body");
                let done = self.cx.append_basic_block(f, "done");
                self.b.build_unconditional_branch(cond).unwrap();
                self.b.position_at_end(cond);
                let iv = self
                    .b
                    .build_load(self.i64(), i, "")
                    .unwrap()
                    .into_int_value();
                let more = self
                    .b
                    .build_int_compare(IntPredicate::ULT, iv, len, "")
                    .unwrap();
                self.b.build_conditional_branch(more, body, done).unwrap();
                self.b.position_at_end(body);
                let first = self
                    .b
                    .build_int_compare(IntPredicate::EQ, iv, self.i64().const_zero(), "")
                    .unwrap();
                let empty: BasicValueEnum = self.str_literal("").into();
                let comma: BasicValueEnum = self.str_literal(", ").into();
                let sep = self.b.build_select(first, empty, comma, "").unwrap();
                let cur = self.b.build_load(self.ptr(), acc, "").unwrap();
                let cur = self.concat(cur, sep);
                let et_ll = self.elem_ty(et);
                let p = unsafe {
                    self.b
                        .build_in_bounds_gep(et_ll, data, &[self.index(iv)], "")
                        .unwrap()
                };
                let text = self.debug_at(et, p);
                let cur = self.concat(cur, text);
                self.b.build_store(acc, cur).unwrap();
                let next = self
                    .b
                    .build_int_add(iv, self.i64().const_int(1, false), "")
                    .unwrap();
                self.b.build_store(i, next).unwrap();
                self.b.build_unconditional_branch(cond).unwrap();
                self.b.position_at_end(done);
                let cur = self.b.build_load(self.ptr(), acc, "").unwrap();
                let close = self.str_literal("]").into();
                self.concat(cur, close)
            }
            _ => unreachable!("debug helper for {t}"),
        };
        self.b.build_return(Some(&text)).unwrap();
        if let Some(bb) = saved {
            self.b.position_at_end(bb);
        }
        f
    }

    /// A constant `PikocFmt` (see `pikoc_rt.h`) for a spec.
    fn fmt_global(&self, spec: &FormatSpec) -> PointerValue<'ctx> {
        let i32t = self.i32();
        let c = |v: i64| i32t.const_int(v as u64, true);
        let fields: Vec<BasicValueEnum> = vec![
            c(spec.fill as i64).into(),
            c(match spec.align {
                None => 0,
                Some(Align::Left) => 1,
                Some(Align::Right) => 2,
                Some(Align::Center) => 3,
            })
            .into(),
            c(match spec.sign {
                Sign::Minus => 0,
                Sign::Plus => 1,
                Sign::Space => 2,
            })
            .into(),
            c(spec.alternate as i64).into(),
            c(spec.zero as i64).into(),
            c(spec.width.map_or(-1, i64::from)).into(),
            c(spec.precision.map_or(-1, i64::from)).into(),
            c(match spec.kind {
                Kind::Default => 0,
                Kind::Dec => 1,
                Kind::Hex => 2,
                Kind::HexUpper => 3,
                Kind::Oct => 4,
                Kind::Bin => 5,
                Kind::Exp => 6,
                Kind::ExpUpper => 7,
                Kind::Fixed => 8,
                Kind::Percent => 9,
                Kind::Debug => 10,
            })
            .into(),
        ];
        let value = self.cx.const_struct(&fields, false);
        let g = self.m.add_global(value.get_type(), None, "pikoc.fmt");
        g.set_linkage(Linkage::Private);
        g.set_constant(true);
        g.set_initializer(&value);
        g.as_pointer_value()
    }

    fn format(
        &mut self,
        t: &Ty,
        v: BasicValueEnum<'ctx>,
        spec: &FormatSpec,
    ) -> BasicValueEnum<'ctx> {
        let f = self.fmt_global(spec).into();
        let call = |g: &Self, name: &str, args: &[BasicMetadataValueEnum<'ctx>]| {
            basic(g.b.build_call(g.rt(name), args, "").unwrap())
        };
        match t {
            Ty::Int(it) => {
                let wide = self
                    .b
                    .build_int_cast_sign_flag(v.into_int_value(), self.i64(), it.signed(), "")
                    .unwrap();
                call(
                    self,
                    if it.signed() {
                        "pikoc_fmt_i64"
                    } else {
                        "pikoc_fmt_u64"
                    },
                    &[wide.into(), f],
                )
            }
            Ty::Float(ft) => {
                let d = match ft {
                    FloatTy::F64 => v.into_float_value(),
                    FloatTy::F32 => self
                        .b
                        .build_float_ext(v.into_float_value(), self.cx.f64_type(), "")
                        .unwrap(),
                };
                let is_f32 = self.i32().const_int(u64::from(*ft == FloatTy::F32), false);
                call(self, "pikoc_fmt_f64", &[d.into(), is_f32.into(), f])
            }
            Ty::Str => call(self, "pikoc_fmt_str", &[v.into(), f]),
            Ty::Char => call(self, "pikoc_fmt_char", &[v.into(), f]),
            Ty::Bool => {
                let w = self
                    .b
                    .build_int_z_extend(v.into_int_value(), self.i32(), "")
                    .unwrap();
                call(self, "pikoc_fmt_bool", &[w.into(), f])
            }
            _ => unreachable!("format spec on {t}"),
        }
    }

    /// Loads `PikocStr.char_len` (the second field).
    fn str_len(&self, s: PointerValue<'ctx>) -> IntValue<'ctx> {
        let i64t = self.i64();
        let header = self
            .cx
            .struct_type(&[i64t.into(), i64t.into(), i64t.into(), i64t.into()], false);
        let p = self.b.build_struct_gep(header, s, 1, "char_len").unwrap();
        self.b.build_load(i64t, p, "").unwrap().into_int_value()
    }

    fn str_binary(
        &mut self,
        op: BinOp,
        a: BasicValueEnum<'ctx>,
        b: BasicValueEnum<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let zero = self.i32().const_zero();
        match op {
            BinOp::Add => basic(
                self.b
                    .build_call(self.rt("pikoc_str_concat"), &[a.into(), b.into()], "")
                    .unwrap(),
            ),
            BinOp::Eq | BinOp::Ne => {
                let eq = basic(
                    self.b
                        .build_call(self.rt("pikoc_str_eq"), &[a.into(), b.into()], "")
                        .unwrap(),
                )
                .into_int_value();
                let pred = if op == BinOp::Eq {
                    IntPredicate::NE
                } else {
                    IntPredicate::EQ
                };
                self.b.build_int_compare(pred, eq, zero, "").unwrap().into()
            }
            _ => {
                let c = basic(
                    self.b
                        .build_call(self.rt("pikoc_str_cmp"), &[a.into(), b.into()], "")
                        .unwrap(),
                )
                .into_int_value();
                self.b
                    .build_int_compare(int_predicate(op, true), c, zero, "")
                    .unwrap()
                    .into()
            }
        }
    }

    /// `a op b` with an overflow check (`op` is `add`, `sub` or `mul`).
    fn overflowing(
        &mut self,
        fx: &FnCx<'ctx, '_>,
        op: &str,
        it: IntTy,
        a: IntValue<'ctx>,
        b: IntValue<'ctx>,
        loc: Loc,
    ) -> IntValue<'ctx> {
        let name = format!(
            "llvm.{}{op}.with.overflow",
            if it.signed() { "s" } else { "u" }
        );
        let f = self.intrinsic(&name, &[a.get_type().into()]);
        let r = self.b.build_call(f, &[a.into(), b.into()], "").unwrap();
        let r = match r.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => v.into_struct_value(),
            _ => unreachable!(),
        };
        let value = self
            .b
            .build_extract_value(r, 0, "")
            .unwrap()
            .into_int_value();
        let overflow = self
            .b
            .build_extract_value(r, 1, "")
            .unwrap()
            .into_int_value();
        self.check(fx, overflow, panics::OVERFLOW, loc);
        value
    }

    #[allow(clippy::too_many_arguments)]
    fn binary(
        &mut self,
        fx: &FnCx<'ctx, '_>,
        op: BinOp,
        t: &Ty,
        rhs_ty: &Ty,
        x: BasicValueEnum<'ctx>,
        y: BasicValueEnum<'ctx>,
        loc: Loc,
    ) -> BasicValueEnum<'ctx> {
        use BinOp::*;
        match t {
            Ty::Int(it) => {
                let (a, b) = (x.into_int_value(), y.into_int_value());
                let it = *it;
                let signed = it.signed();
                match op {
                    Add => self.overflowing(fx, "add", it, a, b, loc).into(),
                    Sub => self.overflowing(fx, "sub", it, a, b, loc).into(),
                    Mul => self.overflowing(fx, "mul", it, a, b, loc).into(),
                    Div | Rem => {
                        let ity = a.get_type();
                        let zero = self
                            .b
                            .build_int_compare(IntPredicate::EQ, b, ity.const_zero(), "")
                            .unwrap();
                        self.check(fx, zero, panics::DIV_ZERO, loc);
                        if !signed {
                            return if op == Div {
                                self.b.build_int_unsigned_div(a, b, "").unwrap().into()
                            } else {
                                self.b.build_int_unsigned_rem(a, b, "").unwrap().into()
                            };
                        }
                        let minus_one = ity.const_all_ones();
                        let b_m1 = self
                            .b
                            .build_int_compare(IntPredicate::EQ, b, minus_one, "")
                            .unwrap();
                        if op == Div {
                            let min = ity.const_int(1u64 << (it.bits() - 1), false);
                            let a_min = self
                                .b
                                .build_int_compare(IntPredicate::EQ, a, min, "")
                                .unwrap();
                            let both = self.b.build_and(a_min, b_m1, "").unwrap();
                            self.check(fx, both, panics::OVERFLOW, loc);
                            self.b.build_int_signed_div(a, b, "").unwrap().into()
                        } else {
                            // `MIN % -1` is UB in LLVM; the result is 0 (as `x % 1`).
                            let safe = self
                                .b
                                .build_select(b_m1, ity.const_int(1, false), b, "")
                                .unwrap()
                                .into_int_value();
                            self.b.build_int_signed_rem(a, safe, "").unwrap().into()
                        }
                    }
                    Pow => self.int_pow(fx, it, a, b, loc).into(),
                    Shl | Shr | UShr => {
                        let Ty::Int(rit) = rhs_ty else { unreachable!() };
                        // Compare the amount as unsigned, so negative amounts fail too.
                        let bits = b.get_type().const_int(it.bits() as u64, false);
                        let bad = self
                            .b
                            .build_int_compare(IntPredicate::UGE, b, bits, "")
                            .unwrap();
                        let _ = rit;
                        self.check(fx, bad, panics::SHIFT, loc);
                        let amount = self
                            .b
                            .build_int_cast_sign_flag(b, a.get_type(), false, "")
                            .unwrap();
                        match op {
                            Shl => self.b.build_left_shift(a, amount, "").unwrap().into(),
                            Shr => self
                                .b
                                .build_right_shift(a, amount, signed, "")
                                .unwrap()
                                .into(),
                            _ => self
                                .b
                                .build_right_shift(a, amount, false, "")
                                .unwrap()
                                .into(),
                        }
                    }
                    BitAnd => self.b.build_and(a, b, "").unwrap().into(),
                    BitOr => self.b.build_or(a, b, "").unwrap().into(),
                    BitXor => self.b.build_xor(a, b, "").unwrap().into(),
                    _ => {
                        let pred = int_predicate(op, signed);
                        self.b.build_int_compare(pred, a, b, "").unwrap().into()
                    }
                }
            }
            Ty::Float(ft) => {
                let (a, b) = (x.into_float_value(), y.into_float_value());
                match op {
                    Add => self.b.build_float_add(a, b, "").unwrap().into(),
                    Sub => self.b.build_float_sub(a, b, "").unwrap().into(),
                    Mul => self.b.build_float_mul(a, b, "").unwrap().into(),
                    Div => self.b.build_float_div(a, b, "").unwrap().into(),
                    Rem => self.b.build_float_rem(a, b, "").unwrap().into(),
                    Pow => {
                        let f = self.intrinsic("llvm.pow", &[a.get_type().into()]);
                        let _ = ft;
                        match self
                            .b
                            .build_call(f, &[a.into(), b.into()], "")
                            .unwrap()
                            .try_as_basic_value()
                        {
                            inkwell::values::ValueKind::Basic(v) => v,
                            _ => unreachable!(),
                        }
                    }
                    _ => {
                        let pred = match op {
                            Eq => FloatPredicate::OEQ,
                            Ne => FloatPredicate::UNE,
                            Lt => FloatPredicate::OLT,
                            Le => FloatPredicate::OLE,
                            Gt => FloatPredicate::OGT,
                            Ge => FloatPredicate::OGE,
                            _ => unreachable!("type-checked float op"),
                        };
                        self.b.build_float_compare(pred, a, b, "").unwrap().into()
                    }
                }
            }
            Ty::Str => self.str_binary(op, x, y),
            // Function values (`__identical`, #67): the same code and the same environment.
            Ty::Fn(..) => {
                let (a, b) = (x.into_struct_value(), y.into_struct_value());
                let mut eq = self.cx.bool_type().const_int(1, false);
                for i in 0..2 {
                    let (p, q) = (
                        self.b.build_extract_value(a, i, "").unwrap(),
                        self.b.build_extract_value(b, i, "").unwrap(),
                    );
                    let (p, q) = (
                        self.b
                            .build_ptr_to_int(p.into_pointer_value(), self.i64(), "")
                            .unwrap(),
                        self.b
                            .build_ptr_to_int(q.into_pointer_value(), self.i64(), "")
                            .unwrap(),
                    );
                    let same = self
                        .b
                        .build_int_compare(IntPredicate::EQ, p, q, "")
                        .unwrap();
                    eq = self.b.build_and(eq, same, "").unwrap();
                }
                if op == BinOp::Ne {
                    self.b.build_not(eq, "").unwrap().into()
                } else {
                    eq.into()
                }
            }
            Ty::Struct(..)
            | Ty::Class(..)
            | Ty::Ref(_)
            | Ty::Enum(..)
            | Ty::Tuple(_)
            | Ty::Fixed(..)
            | Ty::Range(_)
            | Ty::Nullable(_) => {
                let eq = self.value_eq(t, x, y);
                if op == BinOp::Ne {
                    self.b.build_not(eq, "").unwrap().into()
                } else {
                    eq.into()
                }
            }
            Ty::Bool if matches!(op, BitAnd | BitOr | BitXor) => {
                let (a, b) = (x.into_int_value(), y.into_int_value());
                match op {
                    BitAnd => self.b.build_and(a, b, "").unwrap().into(),
                    BitOr => self.b.build_or(a, b, "").unwrap().into(),
                    _ => self.b.build_xor(a, b, "").unwrap().into(),
                }
            }
            Ty::Bool | Ty::Char => {
                let pred = int_predicate(op, false);
                self.b
                    .build_int_compare(pred, x.into_int_value(), y.into_int_value(), "")
                    .unwrap()
                    .into()
            }
            _ => unreachable!("binary {op:?} on {t}"),
        }
    }

    fn int_pow(
        &mut self,
        fx: &FnCx<'ctx, '_>,
        it: IntTy,
        a: IntValue<'ctx>,
        b: IntValue<'ctx>,
        loc: Loc,
    ) -> IntValue<'ctx> {
        let i64t = self.i64();
        let signed = it.signed();
        if signed {
            let neg = self
                .b
                .build_int_compare(IntPredicate::SLT, b, b.get_type().const_zero(), "")
                .unwrap();
            self.check(fx, neg, panics::NEG_EXPONENT, loc);
        }
        let a64 = self
            .b
            .build_int_cast_sign_flag(a, i64t, signed, "")
            .unwrap();
        let b64 = self
            .b
            .build_int_cast_sign_flag(b, i64t, signed, "")
            .unwrap();
        let flag = self.entry_alloca(self.i32().into(), "pow.overflow");
        let f = self.rt(if signed {
            "pikoc_ipow_s"
        } else {
            "pikoc_ipow_u"
        });
        let bits = self.i32().const_int(it.bits() as u64, false);
        let r = self
            .b
            .build_call(f, &[a64.into(), b64.into(), bits.into(), flag.into()], "")
            .unwrap();
        let r = match r.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => v.into_int_value(),
            _ => unreachable!(),
        };
        let ov = self
            .b
            .build_load(self.i32(), flag, "")
            .unwrap()
            .into_int_value();
        let bad = self
            .b
            .build_int_compare(IntPredicate::NE, ov, self.i32().const_zero(), "")
            .unwrap();
        self.check(fx, bad, panics::OVERFLOW, loc);
        self.b
            .build_int_cast_sign_flag(r, a.get_type(), signed, "")
            .unwrap()
    }

    fn cast(
        &mut self,
        fx: &FnCx<'ctx, '_>,
        v: BasicValueEnum<'ctx>,
        from: &Ty,
        to: &Ty,
        loc: Loc,
    ) -> BasicValueEnum<'ctx> {
        let from_int = match from {
            Ty::Int(it) => Some(*it),
            Ty::Char => Some(IntTy::U32),
            _ => None,
        };
        match (from_int, from, to) {
            (Some(fi), _, Ty::Int(ti)) => {
                self.int_to_int(fx, v.into_int_value(), fi, *ti, loc).into()
            }
            (Some(fi), _, Ty::Char) => {
                let x = v.into_int_value();
                if fi.bits() > 8 {
                    let x32 = self
                        .b
                        .build_int_cast_sign_flag(x, self.i32(), fi.signed(), "")
                        .unwrap();
                    let i32t = self.i32();
                    let too_big = self
                        .b
                        .build_int_compare(
                            IntPredicate::UGT,
                            x32,
                            i32t.const_int(0x10FFFF, false),
                            "",
                        )
                        .unwrap();
                    let lo = self
                        .b
                        .build_int_compare(
                            IntPredicate::UGE,
                            x32,
                            i32t.const_int(0xD800, false),
                            "",
                        )
                        .unwrap();
                    let hi = self
                        .b
                        .build_int_compare(
                            IntPredicate::ULE,
                            x32,
                            i32t.const_int(0xDFFF, false),
                            "",
                        )
                        .unwrap();
                    let surrogate = self.b.build_and(lo, hi, "").unwrap();
                    let bad = self.b.build_or(too_big, surrogate, "").unwrap();
                    self.check(fx, bad, panics::CHAR_CAST, loc);
                    x32.into()
                } else {
                    self.b.build_int_z_extend(x, self.i32(), "").unwrap().into()
                }
            }
            (Some(fi), _, Ty::Float(ft)) => {
                let fty = if *ft == FloatTy::F32 {
                    self.cx.f32_type()
                } else {
                    self.cx.f64_type()
                };
                let x = v.into_int_value();
                if fi.signed() {
                    self.b.build_signed_int_to_float(x, fty, "").unwrap().into()
                } else {
                    self.b
                        .build_unsigned_int_to_float(x, fty, "")
                        .unwrap()
                        .into()
                }
            }
            (None, Ty::Float(_), Ty::Int(ti)) => {
                let x = v.into_float_value();
                let fty = x.get_type();
                let trunc = self.intrinsic("llvm.trunc", &[fty.into()]);
                let t = match self
                    .b
                    .build_call(trunc, &[x.into()], "")
                    .unwrap()
                    .try_as_basic_value()
                {
                    inkwell::values::ValueKind::Basic(v) => v.into_float_value(),
                    _ => unreachable!(),
                };
                // Exact power-of-two bounds: min ≤ t < max + 1 (false for NaN).
                let lo = fty.const_float(ti.min() as f64);
                let hi = fty.const_float((ti.max() + 1) as f64);
                let ge = self
                    .b
                    .build_float_compare(FloatPredicate::OGE, t, lo, "")
                    .unwrap();
                let lt = self
                    .b
                    .build_float_compare(FloatPredicate::OLT, t, hi, "")
                    .unwrap();
                let ok = self.b.build_and(ge, lt, "").unwrap();
                let bad = self.b.build_not(ok, "").unwrap();
                self.check(fx, bad, panics::FLOAT_CAST, loc);
                let ity = self.int_ty(ti.bits());
                if ti.signed() {
                    self.b.build_float_to_signed_int(x, ity, "").unwrap().into()
                } else {
                    self.b
                        .build_float_to_unsigned_int(x, ity, "")
                        .unwrap()
                        .into()
                }
            }
            (None, Ty::Float(_), Ty::Float(ft)) => {
                let fty = if *ft == FloatTy::F32 {
                    self.cx.f32_type()
                } else {
                    self.cx.f64_type()
                };
                self.b
                    .build_float_cast(v.into_float_value(), fty, "")
                    .unwrap()
                    .into()
            }
            _ if from == to => v,
            _ => unreachable!("cast from {from} to {to}"),
        }
    }

    /// Integer conversion with a range check, done in 128 bits.
    fn int_to_int(
        &mut self,
        fx: &FnCx<'ctx, '_>,
        x: IntValue<'ctx>,
        fi: IntTy,
        ti: IntTy,
        loc: Loc,
    ) -> IntValue<'ctx> {
        let target = self.int_ty(ti.bits());
        if ti.min() <= fi.min() && fi.max() <= ti.max() {
            return self
                .b
                .build_int_cast_sign_flag(x, target, fi.signed(), "")
                .unwrap();
        }
        let i128t = self.cx.i128_type();
        let wide = self
            .b
            .build_int_cast_sign_flag(x, i128t, fi.signed(), "")
            .unwrap();
        let c = |v: i128| i128t.const_int_arbitrary_precision(&[v as u64, (v >> 64) as u64]);
        let lo = self
            .b
            .build_int_compare(IntPredicate::SLT, wide, c(ti.min()), "")
            .unwrap();
        let hi = self
            .b
            .build_int_compare(IntPredicate::SGT, wide, c(ti.max()), "")
            .unwrap();
        let bad = self.b.build_or(lo, hi, "").unwrap();
        self.check(fx, bad, panics::INT_CAST, loc);
        self.b.build_int_truncate(wide, target, "").unwrap()
    }

    // ------------------------------------------------------------ terminators

    fn terminator(&mut self, fx: &mut FnCx<'ctx, '_>, t: &Terminator) {
        let bb = |b: &BlockId| fx.blocks[b.0 as usize];
        match t {
            Terminator::Goto(target) => {
                self.b.build_unconditional_branch(bb(target)).unwrap();
            }
            Terminator::Branch { cond, then, else_ } => {
                let (then, else_) = (bb(then), bb(else_));
                let c = self
                    .operand(fx, cond)
                    .expect("bool condition")
                    .into_int_value();
                self.b.build_conditional_branch(c, then, else_).unwrap();
            }
            Terminator::Switch {
                value,
                cases,
                otherwise,
            } => {
                let v = self
                    .operand(fx, value)
                    .expect("an integer to switch on")
                    .into_int_value();
                let it = v.get_type();
                let cs: Vec<_> = cases
                    .iter()
                    .map(|(k, b)| (it.const_int(*k as u64, false), bb(b)))
                    .collect();
                self.b.build_switch(v, bb(otherwise), &cs).unwrap();
            }
            Terminator::Return(v) => {
                let v = v.as_ref().and_then(|o| self.operand(fx, o));
                self.gc_pop(fx);
                match v {
                    Some(v) => self.b.build_return(Some(&v as &dyn BasicValue)).unwrap(),
                    None => self.b.build_return(None).unwrap(),
                };
            }
            Terminator::Call {
                callee,
                args,
                dest,
                next,
                loc,
            } => {
                let next = bb(next);
                let target = match callee {
                    Callee::Fn(id)
                    | Callee::Virtual { decl: id, .. }
                    | Callee::Iface { decl: id, .. } => Some(*id),
                    _ => None,
                };
                self.store_site(target, *loc);
                match callee {
                    Callee::Fn(id) => {
                        let vals: Vec<BasicMetadataValueEnum> = args
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .map(Into::into)
                            .collect();
                        let r = self
                            .b
                            .build_call(self.fns[id.0 as usize], &vals, "")
                            .unwrap();
                        if let (Some(d), inkwell::values::ValueKind::Basic(v)) =
                            (dest, r.try_as_basic_value())
                        {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::CPointer => {
                        let ft = self.operand_ty(fx, &args[0]);
                        let Ty::Ref(inner) = ft else {
                            unreachable!("a C function pointer call of `{ft}`")
                        };
                        let Ty::Fn(ps, r, _) = *inner else {
                            unreachable!("a C function pointer call")
                        };
                        let fp = self
                            .operand(fx, &args[0])
                            .expect("a pointer")
                            .into_pointer_value();
                        let vals: Vec<BasicValueEnum<'ctx>> = args[1..]
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .collect();
                        let res = self.c_call(CTarget::Pointer(fp), &ps, &r, &vals, None);
                        if let (Some(d), Some(v)) = (dest, res) {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::Indirect => {
                        let Ty::Fn(ps, r, _) = self.operand_ty(fx, &args[0]) else {
                            unreachable!("indirect call of a non-function")
                        };
                        let vals: Vec<BasicMetadataValueEnum> = args
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .map(Into::into)
                            .collect();
                        let closure = vals[0].into_struct_value();
                        let fnptr = self
                            .b
                            .build_extract_value(closure, 0, "fn")
                            .unwrap()
                            .into_pointer_value();
                        let env = self.b.build_extract_value(closure, 1, "env").unwrap();
                        let mut call_args: Vec<BasicMetadataValueEnum> = vec![env.into()];
                        call_args.extend(vals[1..].iter().copied());
                        let mut ptys: Vec<BasicMetadataTypeEnum> = vec![self.ptr().into()];
                        ptys.extend(
                            ps.iter()
                                .filter_map(|t| self.ty(t))
                                .map(BasicMetadataTypeEnum::from),
                        );
                        let fn_ty = match self.ty(&r) {
                            Some(t) => t.fn_type(&ptys, false),
                            None => self.cx.void_type().fn_type(&ptys, false),
                        };
                        let res = self
                            .b
                            .build_indirect_call(fn_ty, fnptr, &call_args, "")
                            .unwrap();
                        if let (Some(d), inkwell::values::ValueKind::Basic(v)) =
                            (dest, res.try_as_basic_value())
                        {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::Iface { slot, decl } => {
                        let vals: Vec<BasicMetadataValueEnum> = args
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .map(Into::into)
                            .collect();
                        let fat = vals[0].into_struct_value();
                        let table = self
                            .b
                            .build_extract_value(fat, 1, "itable")
                            .unwrap()
                            .into_pointer_value();
                        let idx = self.i64().const_int(u64::from(*slot), false);
                        let slot_ptr = unsafe {
                            self.b
                                .build_gep(self.ptr(), table, &[self.index(idx)], "slot")
                                .unwrap()
                        };
                        let fnptr = self
                            .b
                            .build_load(self.ptr(), slot_ptr, "method")
                            .unwrap()
                            .into_pointer_value();
                        // (From the call itself: a generic interface's own method is typed
                        // with its type parameters, its implementations with their arguments.)
                        let _ = decl;
                        let ptys: Vec<BasicMetadataTypeEnum> = args
                            .iter()
                            .filter_map(|a| self.ty(&self.operand_ty(fx, a)))
                            .map(BasicMetadataTypeEnum::from)
                            .collect();
                        let ret = dest.as_ref().and_then(|d| self.ty(&self.place_ty(fx, d)));
                        let fn_ty = match ret {
                            Some(t) => t.fn_type(&ptys, false),
                            None => self.cx.void_type().fn_type(&ptys, false),
                        };
                        let r = self.b.build_indirect_call(fn_ty, fnptr, &vals, "").unwrap();
                        if let (Some(d), inkwell::values::ValueKind::Basic(v)) =
                            (dest, r.try_as_basic_value())
                        {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::Virtual { slot, decl } => {
                        let vals: Vec<BasicMetadataValueEnum> = args
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .map(Into::into)
                            .collect();
                        // header → class info → vtable[slot] (info word 0 is the base).
                        let obj = vals[0].into_pointer_value();
                        let info = self
                            .b
                            .build_load(self.ptr(), obj, "info")
                            .unwrap()
                            .into_pointer_value();
                        let idx = self.i64().const_int(1 + u64::from(*slot), false);
                        let slot_ptr = unsafe {
                            self.b
                                .build_gep(self.ptr(), info, &[self.index(idx)], "slot")
                                .unwrap()
                        };
                        let fnptr = self
                            .b
                            .build_load(self.ptr(), slot_ptr, "method")
                            .unwrap()
                            .into_pointer_value();
                        let fn_ty = self.fns[decl.0 as usize].get_type();
                        let r = self.b.build_indirect_call(fn_ty, fnptr, &vals, "").unwrap();
                        if let (Some(d), inkwell::values::ValueKind::Basic(v)) =
                            (dest, r.try_as_basic_value())
                        {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::Builtin(b @ (Builtin::Print | Builtin::Println)) => {
                        for a in args {
                            let t = self.operand_ty(fx, a);
                            if let Some(v) = self.operand(fx, a) {
                                self.print(&t, v);
                            }
                        }
                        if *b == Builtin::Println {
                            self.b
                                .build_call(self.rt("pikoc_print_newline"), &[], "")
                                .unwrap();
                        }
                    }
                    Callee::Builtin(Builtin::CovHit) => {
                        let id = self.operand(fx, &args[0]).expect("a counter id");
                        let n = self.operand(fx, &args[1]).expect("a counter count");
                        self.b
                            .build_call(self.rt("pikoc_cov_hit"), &[id.into(), n.into()], "")
                            .unwrap();
                    }
                    Callee::Builtin(Builtin::ArenaEnter) => {
                        self.b
                            .build_call(self.rt("pikoc_arena_enter"), &[], "")
                            .unwrap();
                    }
                    Callee::Builtin(Builtin::ArenaExit) => {
                        let args = self.loc_args(*loc);
                        self.b
                            .build_call(self.rt("pikoc_arena_exit"), &args, "")
                            .unwrap();
                    }
                    Callee::Builtin(Builtin::ArenaExitRescue) => {
                        let slot = self.exception_slot();
                        let mut args = vec![slot.into()];
                        args.extend(self.loc_args(*loc));
                        self.b
                            .build_call(self.rt("pikoc_arena_exit_rescue"), &args, "")
                            .unwrap();
                    }
                    Callee::Builtin(Builtin::WorkerPost) => {
                        let h = self.operand(fx, &args[0]).expect("a handle");
                        let t = self.operand_ty(fx, &args[1]);
                        let (size, _) = self.size_align(&t);
                        let slot = match (self.ty(&t), self.operand(fx, &args[1])) {
                            (Some(lt), Some(v)) => {
                                let s = self.entry_alloca(lt, "msg");
                                self.b.build_store(s, v).unwrap();
                                s
                            }
                            _ => self.ptr().const_null(),
                        };
                        let layout = self.layout(&t);
                        // The buffers to move rather than copy (an `int[]` of handles).
                        let transfer = match args.get(2) {
                            Some(a) => self
                                .operand(fx, a)
                                .map_or(self.ptr().const_null(), |v| v.into_pointer_value()),
                            None => self.ptr().const_null(),
                        };
                        self.b
                            .build_call(
                                self.rt("pikoc_worker_post"),
                                &[
                                    h.into(),
                                    slot.into(),
                                    self.i64().const_int(size, false).into(),
                                    layout.into(),
                                    transfer.into(),
                                ],
                                "",
                            )
                            .unwrap();
                    }
                    Callee::Builtin(
                        b @ (Builtin::RawArenaNew
                        | Builtin::RawArenaFree
                        | Builtin::ClockMs
                        | Builtin::ParseF64
                        | Builtin::Math
                        | Builtin::PanicTaken
                        | Builtin::LoopWait
                        | Builtin::WorkerOp
                        | Builtin::WorkerError
                        | Builtin::BufOp
                        | Builtin::ZlibOp
                        | Builtin::Io
                        | Builtin::IoText),
                    ) => {
                        let name = match b {
                            Builtin::BufOp => "pikoc_buf_op",
                            Builtin::ZlibOp => "pikoc_zlib_op",
                            Builtin::Io => "pikoc_io",
                            Builtin::IoText => "pikoc_io_text",
                            Builtin::RawArenaNew => "pikoc_raw_arena_new",
                            Builtin::RawArenaFree => "pikoc_raw_arena_free",
                            Builtin::ClockMs => "pikoc_clock_ms",
                            Builtin::ParseF64 => "pikoc_parse_f64",
                            Builtin::Math => "pikoc_math",
                            Builtin::PanicTaken => "pikoc_panic_taken",
                            Builtin::WorkerOp => "pikoc_worker_op",
                            Builtin::WorkerError => "pikoc_worker_error",
                            _ => "pikoc_loop_wait",
                        };
                        let vals: Vec<BasicMetadataValueEnum> = args
                            .iter()
                            .filter_map(|a| self.operand(fx, a))
                            .map(Into::into)
                            .collect();
                        let r = self.b.build_call(self.rt(name), &vals, "").unwrap();
                        if let (Some(d), inkwell::values::ValueKind::Basic(v)) =
                            (dest, r.try_as_basic_value())
                        {
                            self.store(fx, d, v);
                        }
                    }
                    Callee::Builtin(Builtin::RefId) => {
                        let x = self.operand(fx, &args[0]).expect("a reference");
                        let r = self
                            .b
                            .build_ptr_to_int(x.into_pointer_value(), self.i64(), "id")
                            .unwrap();
                        if let Some(d) = dest {
                            self.store(fx, d, r.into());
                        }
                    }
                    Callee::Builtin(Builtin::GcStat) => {
                        let i = self.operand(fx, &args[0]).expect("int");
                        let r = basic(
                            self.b
                                .build_call(self.rt("pikoc_gc_stat"), &[i.into()], "")
                                .unwrap(),
                        );
                        if let Some(d) = dest {
                            self.store(fx, d, r);
                        }
                    }
                    Callee::Builtin(
                        b @ (Builtin::GcCollect
                        | Builtin::GcCollectYoung
                        | Builtin::GcPause
                        | Builtin::GcResume
                        | Builtin::GcDumpRoots),
                    ) => {
                        let name = match b {
                            Builtin::GcCollect => "pikoc_gc_collect",
                            Builtin::GcCollectYoung => "pikoc_gc_collect_young",
                            Builtin::GcPause => "pikoc_gc_pause",
                            Builtin::GcResume => "pikoc_gc_resume",
                            _ => "pikoc_gc_dump_roots",
                        };
                        self.b.build_call(self.rt(name), &[], "").unwrap();
                    }
                    // Comptime-only builtins reached at run time (`std/meta` helpers in a
                    // function a decorator didn't run): the interpreter's panic (#6).
                    Callee::Builtin(
                        b @ (Builtin::MetaEmit | Builtin::ComptimeInfo | Builtin::ComptimeReadFile),
                    ) => {
                        let msg = format!("`{}` is only available at comptime", b.name());
                        self.panic_here(&msg, *loc);
                        return;
                    }
                    Callee::Builtin(_) => unreachable!("lowered to control flow"),
                }
                self.b.build_unconditional_branch(next).unwrap();
            }
            Terminator::Guard { body, handler } => {
                // A jmp_buf (large enough for every supported target) in this frame.
                let buf_ty = self.i64().array_type(64);
                let buf = self.entry_alloca(buf_ty.into(), "guard");
                // x64 Windows' setjmp saves the XMM registers with aligned stores.
                buf.as_instruction()
                    .expect("an alloca")
                    .set_alignment(16)
                    .unwrap();
                self.b
                    .build_call(self.rt("pikoc_guard_push"), &[buf.into()], "")
                    .unwrap();
                let call = match self.setjmp {
                    Setjmp::Ucrt => {
                        let null = self.cx.ptr_type(AddressSpace::default()).const_null();
                        self.b.build_call(
                            self.rt("__intrinsic_setjmpex"),
                            &[buf.into(), null.into()],
                            "",
                        )
                    }
                    Setjmp::Mingw => {
                        self.b
                            .build_call(self.rt("__mingw_setjmp"), &[buf.into()], "")
                    }
                    Setjmp::Posix => self.b.build_call(self.rt("_setjmp"), &[buf.into()], ""),
                };
                let r = basic(call.unwrap()).into_int_value();
                let normal = self
                    .b
                    .build_int_compare(IntPredicate::EQ, r, self.i32().const_zero(), "")
                    .unwrap();
                self.b
                    .build_conditional_branch(
                        normal,
                        fx.blocks[body.0 as usize],
                        fx.blocks[handler.0 as usize],
                    )
                    .unwrap();
            }
            Terminator::Unguard(next) => {
                self.b
                    .build_call(self.rt("pikoc_guard_pop"), &[], "")
                    .unwrap();
                self.b
                    .build_unconditional_branch(fx.blocks[next.0 as usize])
                    .unwrap();
            }
            Terminator::Resume => {
                self.b.build_call(self.rt("pikoc_resume"), &[], "").unwrap();
                self.b.build_unreachable().unwrap();
            }
            Terminator::Uncaught { class, msg } => {
                let c = self.operand(fx, class).expect("class name");
                let m = self.operand(fx, msg).expect("message");
                self.b
                    .build_call(self.rt("pikoc_uncaught"), &[c.into(), m.into()], "")
                    .unwrap();
                self.b.build_unreachable().unwrap();
            }
            Terminator::Panic { msg, loc } => {
                let m = self.operand(fx, msg).expect("string message");
                let [f, fl, l, c] = self.loc_args(*loc);
                self.b
                    .build_call(self.rt("pikoc_panic_str"), &[m.into(), f, fl, l, c], "")
                    .unwrap();
                self.b.build_unreachable().unwrap();
            }
            Terminator::Unreachable => {
                self.b.build_unreachable().unwrap();
            }
            Terminator::TailCall { callee, args, loc } => {
                self.store_site(Some(*callee), *loc);
                let vals: Vec<BasicMetadataValueEnum> = args
                    .iter()
                    .filter_map(|a| self.operand(fx, a))
                    .map(Into::into)
                    .collect();
                // The callee gets the arguments in registers and roots them itself.
                self.gc_pop(fx);
                if let Some(t) = &fx.tails {
                    let k = t.callees.iter().position(|(c, _)| *c == callee.0);
                    let k = k.expect("a tail callee");
                    for (i, v) in vals.iter().enumerate() {
                        let v = BasicValueEnum::try_from(*v).expect("a value");
                        let field = t.callees[k].1 + i as u32;
                        let at = self.b.build_struct_gep(t.ty, t.out, field, "").unwrap();
                        self.b.build_store(at, v).unwrap();
                    }
                    let which = self.i32().const_int(k as u64 + 1, false);
                    self.b.build_store(t.out, which).unwrap();
                    match fx.llfn.get_type().get_return_type() {
                        Some(r) => self.b.build_return(Some(&r.const_zero())).unwrap(),
                        None => self.b.build_return(None).unwrap(),
                    };
                    return;
                }
                let call = self
                    .b
                    .build_call(self.fns[callee.0 as usize], &vals, "")
                    .unwrap();
                // Guaranteed: LLVM refuses a `musttail` it can't honor.
                call.set_tail_call_kind(
                    inkwell::values::LLVMTailCallKind::LLVMTailCallKindMustTail,
                );
                self.return_call(call);
            }
        }
    }

    /// The runtime function `<prefix>_<kind>` for a primitive, and the argument it takes
    /// (integers widened to 64 bits, `bool` as `i32`).
    fn primitive_arg(
        &self,
        t: &Ty,
        v: BasicValueEnum<'ctx>,
        prefix: &str,
    ) -> Option<(String, BasicMetadataValueEnum<'ctx>)> {
        let (kind, arg): (&str, BasicMetadataValueEnum) = match t {
            Ty::Int(it) => {
                let wide = self
                    .b
                    .build_int_cast_sign_flag(v.into_int_value(), self.i64(), it.signed(), "")
                    .unwrap();
                (if it.signed() { "i64" } else { "u64" }, wide.into())
            }
            Ty::Float(FloatTy::F64) => ("f64", v.into()),
            Ty::Float(FloatTy::F32) => ("f32", v.into()),
            Ty::Bool => {
                let w = self
                    .b
                    .build_int_z_extend(v.into_int_value(), self.i32(), "")
                    .unwrap();
                ("bool", w.into())
            }
            Ty::Char => ("char", v.into()),
            Ty::Str => ("string", v.into()),
            _ => return None,
        };
        Some((format!("{prefix}_{kind}"), arg))
    }

    fn print(&mut self, t: &Ty, v: BasicValueEnum<'ctx>) {
        if let Some((name, arg)) = self.primitive_arg(t, v, "pikoc_print") {
            self.b.build_call(self.rt(&name), &[arg], "").unwrap();
        }
    }
}

/// The value of a call that returns one.
fn basic(call: inkwell::values::CallSiteValue<'_>) -> BasicValueEnum<'_> {
    match call.try_as_basic_value() {
        inkwell::values::ValueKind::Basic(v) => v,
        _ => unreachable!("call returns void"),
    }
}

fn int_predicate(op: BinOp, signed: bool) -> IntPredicate {
    match (op, signed) {
        (BinOp::Eq, _) => IntPredicate::EQ,
        (BinOp::Ne, _) => IntPredicate::NE,
        (BinOp::Lt, true) => IntPredicate::SLT,
        (BinOp::Le, true) => IntPredicate::SLE,
        (BinOp::Gt, true) => IntPredicate::SGT,
        (BinOp::Ge, true) => IntPredicate::SGE,
        (BinOp::Lt, false) => IntPredicate::ULT,
        (BinOp::Le, false) => IntPredicate::ULE,
        (BinOp::Gt, false) => IntPredicate::UGT,
        (BinOp::Ge, false) => IntPredicate::UGE,
        _ => unreachable!("not a comparison: {op:?}"),
    }
}

/// Which classes need metadata: those live functions create (`New`) or test (`InstanceOf`),
/// and their base classes. (The runtime's `pikoc_arraybuffer_class` is weak: null without
/// `ArrayBuffer`s.)
fn used_classes(p: &pikoc_mir::Program) -> Vec<bool> {
    let mut used = vec![false; p.structs.len()];
    let live = pikoc_mir::mir::live_functions(p);
    for (f, l) in p.fns.iter().zip(&live) {
        if !*l {
            continue;
        }
        for b in &f.blocks {
            for st in &b.stmts {
                match &st.rvalue {
                    Rvalue::New(Ty::Class(sid, _, _))
                    | Rvalue::InstanceOf(_, Ty::Class(sid, _, _)) => {
                        used[sid.0 as usize] = true;
                    }
                    _ => {}
                }
            }
        }
    }
    // A class's metadata points at its base class's.
    for i in 0..used.len() {
        if used[i] {
            let mut b = p.structs[i].meta.base;
            while let Some(s) = b {
                used[s.0 as usize] = true;
                b = p.structs[s.0 as usize].meta.base;
            }
        }
    }
    used
}

/// The symbol of an `@export`ed function's wrapper: `pikoc_js_<name>` for JavaScript (the glue
/// calls it), the plain name for C.
pub fn export_symbol(e: &pikoc_mir::mir::Export) -> String {
    match e.abi {
        pikoc_sema::hir::ExportAbi::Js => format!("pikoc_js_{}", e.name),
        // (A struct by value: the wrapper takes pointers and a C shim of the export's own name
        // calls it, #76.)
        pikoc_sema::hir::ExportAbi::C if export_takes_struct(e) => {
            format!("__pikoc_export_{}", e.name)
        }
        pikoc_sema::hir::ExportAbi::C => e.name.clone(),
    }
}

/// Whether a C export passes a struct by value (then a C shim is its symbol, #76).
pub fn export_takes_struct(e: &pikoc_mir::mir::Export) -> bool {
    e.params
        .iter()
        .map(|(_, t)| t)
        .chain(std::iter::once(&e.ret))
        .any(|t| matches!(t, pikoc_sema::ty::Ty::Struct(..)))
}

#[cfg(test)]
mod cpu_tests {
    use super::{baseline_cpu, machine_spec};

    #[test]
    fn baseline_cpus() {
        assert_eq!(baseline_cpu("x86_64-unknown-linux-gnu"), "x86-64");
        assert_eq!(baseline_cpu("aarch64-unknown-linux-gnu"), "generic");
        assert_eq!(baseline_cpu("aarch64-apple-darwin"), "generic");
    }

    /// #117: a host build is for the architecture's baseline, not this machine's CPU and its
    /// features (a binary built on one machine died with SIGILL on another of the same kind).
    #[test]
    fn host_builds_use_the_baseline_cpu() {
        let (triple, cpu, features) = machine_spec(None).unwrap();
        assert_eq!(cpu, baseline_cpu(&triple.as_str().to_string_lossy()));
        assert_eq!(features, "");
    }
}

/// What [`Gen::c_call`] calls: a C symbol, or a C function pointer.
#[derive(Clone, Copy)]
enum CTarget<'ctx, 's> {
    Symbol(&'s str),
    Pointer(inkwell::values::PointerValue<'ctx>),
}
