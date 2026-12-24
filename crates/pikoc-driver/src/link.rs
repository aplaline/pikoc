//! Linking through lld (spec §15.2), without a system linker: the C runtime is compiled for
//! the target by clang (once, cached), then lld links it with the program's object file.
//!
//! Linux only so far. `linux-gnu` links dynamically against generated glibc stubs
//! ([`crate::glibc`]), compiled with Zig's multi-version glibc headers and our own start files
//! (`runtime/glibc`); `linux-musl` links statically with musl compiled from source
//! ([`crate::musl`]). Neither needs a C library installed.

use crate::notices::{self, Part};
use crate::target::{Arch, Env, Target};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, OnceLock};

/// Bump to invalidate cached runtime builds made by older compilers.
pub(crate) const RUNTIME_CACHE_FORMAT: u32 = 3;

/// lld's `-m` for an architecture.
pub(crate) fn emulation(a: Arch) -> &'static str {
    match a {
        Arch::X86_64 => "elf_x86_64",
        Arch::Aarch64 => "aarch64linux",
        Arch::Wasm32 => unreachable!("wasm isn't linux"),
    }
}

/// The oldest macOS programs run on (spec §15.3) and the SDK the stubs are from
/// (`third_party/zig-libc/darwin/SDKSettings.json`).
const MACOS_MIN: &str = "13.0";
const MACOS_SDK: &str = "15.5";

/// The runtime's compile arguments for macOS: Zig's macOS headers, then clang's.
fn darwin_libc(cc: &Clang) -> Libc {
    let mut args = vec![format!("-mmacos-version-min={MACOS_MIN}")];
    for d in [
        pikoc_runtime::zig_libc_dir().join("include/any-macos-any"),
        PathBuf::from(format!("{}/include", cc.resource_dir)),
    ] {
        args.push("-isystem".into());
        args.push(d.display().to_string());
    }
    Libc {
        name: "darwin".into(),
        args,
        start: Vec::new(),
    }
}

/// Links `obj` with the runtime into the executable `exe` for macOS, against `libSystem`'s
/// `.tbd` stubs (no SDK needed). dyld calls `main` (`LC_MAIN`), so there are no start files;
/// `libSystem` re-exports compiler-rt. arm64 executables get lld's ad-hoc signature.
pub fn link_macos(
    t: Target,
    obj: &Path,
    exe: &Path,
    debug: bool,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let runtime = runtime_objects(t, &darwin_libc(cc))?;
    let arch = match t.arch {
        Arch::X86_64 => "x86_64",
        _ => "arm64",
    };
    let mut args: Vec<String> = vec![
        "-arch".into(),
        arch.into(),
        "-platform_version".into(),
        "macos".into(),
        MACOS_MIN.into(),
        MACOS_SDK.into(),
        "-dead_strip".into(),
        "-o".into(),
        exe.display().to_string(),
    ];
    if debug {
        // Panic traces name frames through the dynamic symbol table.
        args.push("-export_dynamic".into());
    }
    args.push(obj.display().to_string());
    args.push("--start-lib".into());
    args.extend(paths(&runtime.lazy));
    args.push("--end-lib".into());
    args.push(
        pikoc_runtime::zig_libc_dir()
            .join("darwin/libSystem.tbd")
            .display()
            .to_string(),
    );
    // `@link` libraries (spec §12.1): libSystem's parts are linked already; the others are
    // found in `lib_dirs` (`.tbd`, `.dylib` or `.a`).
    let libsystem = ["c", "m", "pthread", "dl", "System", "rt", "util", "resolv"];
    let wanted: Vec<&String> = links
        .iter()
        .filter(|l| !libsystem.contains(&l.as_str()))
        .collect();
    if !wanted.is_empty() {
        args.extend(lib_dirs.iter().map(|d| format!("-L{}", d.display())));
        args.extend(wanted.iter().map(|l| format!("-l{l}")));
    }
    if let Some(n) = notices {
        args.extend(["-map".into(), notices::map_file(n).display().to_string()]);
    }
    pikoc_lld::link_macho(&args).map_err(|e| {
        let hint = if e.contains("library not found") {
            format!("\n({})", lib_dirs_hint(t))
        } else {
            String::new()
        };
        format!("linking failed:\n{e}{hint}")
    })?;
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
        ],
        &[],
    )
}

/// Writes the notices file (if one is wanted) from the map the link wrote (#106).
fn write_notices(
    notices: Option<&Path>,
    offered: &[(Part, &[PathBuf])],
    always: &[Part],
) -> Result<(), String> {
    match notices {
        Some(n) => notices::write(n, &notices::map_file(n), offered, always),
        None => Ok(()),
    }
}

/// The ELF and wasm linkers' map option, for the notices file `notices` (#106).
fn map_arg(args: &mut Vec<String>, notices: Option<&Path>) {
    if let Some(n) = notices {
        args.push(format!("-Map={}", notices::map_file(n).display()));
    }
}

/// Mbed TLS's objects among the runtime's (`mbedtls_*.o`).
/// The runtime objects of one vendored library (`mbedtls_`, `miniz_`).
fn prefixed(runtime: &RuntimeObjects, prefix: &str) -> Vec<PathBuf> {
    runtime
        .lazy
        .iter()
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with(prefix))
        })
        .cloned()
        .collect()
}

/// Links `obj` with the runtime into the module `exe` for `wasm32-wasi` (P8.5a): wasi-libc's
/// start file (it calls `main`), then the program, the runtime, wasi-libc and compiler-rt as
/// needed. An 8 MiB stack: wasm's default 64 KiB is too little for deep recursion.
pub fn link_wasi(
    t: Target,
    obj: &Path,
    exe: &Path,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let wasi = crate::wasi::libc(t, cc)?;
    let runtime = runtime_objects(t, &crate::wasi::runtime_libc(cc))?;
    let builtins = crate::builtins::objects(t, cc)?;
    let mut args: Vec<String> = vec![
        "-z".into(),
        "stack-size=8388608".into(),
        "--gc-sections".into(),
        "-o".into(),
        exe.display().to_string(),
        wasi.start.display().to_string(),
        obj.display().to_string(),
    ];
    // (`main` eagerly: wasi-libc's `__main_void` has a weak `__main_argc_argv` of its own.)
    args.extend(paths(&main_object(&runtime)));
    args.extend(paths(&static_libs(t, links, lib_dirs)?));
    for group in [&runtime.lazy, &wasi.lib, &builtins] {
        args.push("--start-lib".into());
        args.extend(paths(group));
        args.push("--end-lib".into());
    }
    map_arg(&mut args, notices);
    pikoc_lld::link_wasm(&args).map_err(|e| format!("linking failed:\n{e}"))?;
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
            (Part::CompilerRt, &builtins),
        ],
        &[Part::WasiLibc, Part::WasiAdapter],
    )?;
    crate::wasi::componentize(exe)
}

/// Links `obj` with the runtime into `wasm` for the browser (decision 258): a module with no
/// `_start`, whose `pikoc_start`/`pikoc_resume` the JavaScript glue calls; wasi-libc's few WASI
/// calls are the glue's too.
pub fn link_browser(
    t: Target,
    obj: &Path,
    wasm: &Path,
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let wasi = crate::wasi::libc(t, cc)?;
    let runtime = runtime_objects(t, &crate::wasi::runtime_libc_for(cc, true))?;
    let builtins = crate::builtins::objects(t, cc)?;
    let mut args: Vec<String> = vec![
        "-z".into(),
        "stack-size=8388608".into(),
        "--gc-sections".into(),
        "--no-entry".into(),
        "-o".into(),
        wasm.display().to_string(),
        obj.display().to_string(),
    ];
    args.extend(paths(&main_object(&runtime)));
    for group in [&runtime.lazy, &wasi.lib, &builtins] {
        args.push("--start-lib".into());
        args.extend(paths(group));
        args.push("--end-lib".into());
    }
    map_arg(&mut args, notices);
    pikoc_lld::link_wasm(&args).map_err(|e| format!("linking failed:\n{e}"))?;
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
            (Part::CompilerRt, &builtins),
        ],
        &[Part::WasiLibc],
    )
}

/// The WasmGC build's companion for `std/crypto` (#69, #78): Mbed TLS, Ed25519 and
/// `pikoc_crypto.c` as a linear-memory module of their own, which the glue loads next to the
/// program and calls with the bytes of each operation (`pikoc_crypto_op`, `malloc`, `free`).
/// The same code as every other build, so the results are the same.
pub fn link_crypto_wasm(wasm: &Path) -> Result<(), String> {
    let t = Target::parse("wasm32-browser").expect("a target");
    let cc = clang()?;
    let wasi = crate::wasi::libc(t, cc)?;
    let runtime = runtime_objects(t, &crate::wasi::runtime_libc_for(cc, true))?;
    let builtins = crate::builtins::objects(t, cc)?;
    let crypto: Vec<PathBuf> = runtime
        .lazy
        .iter()
        .filter(|p| p.file_name().is_some_and(|n| n == "pikoc_crypto.o"))
        .cloned()
        .collect();
    if crypto.is_empty() {
        return Err("the runtime has no pikoc_crypto.o".into());
    }
    let mut args: Vec<String> = vec![
        "--no-entry".into(),
        "--gc-sections".into(),
        "--strip-debug".into(),
        "--export=pikoc_crypto_op".into(),
        "--export=malloc".into(),
        "--export=free".into(),
        "-o".into(),
        wasm.display().to_string(),
    ];
    args.extend(paths(&crypto));
    for group in [&runtime.lazy, &wasi.lib, &builtins] {
        args.push("--start-lib".into());
        args.extend(paths(group));
        args.push("--end-lib".into());
    }
    pikoc_lld::link_wasm(&args).map_err(|e| format!("linking the crypto module failed:\n{e}"))
}

/// The runtime's `main` (`pikoc_main.c`), for links that must take it whatever else is lazy.
fn main_object(runtime: &RuntimeObjects) -> Vec<PathBuf> {
    runtime
        .lazy
        .iter()
        .filter(|p| p.file_name().is_some_and(|n| n == "pikoc_main.o"))
        .cloned()
        .collect()
}

/// A library for C programs (`pikoc build --lib`, spec §12.4): linux-gnu only so far.
fn library_runtime(t: Target) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    use crate::target::Os;
    let cc = clang()?;
    // The runtime as each target's programs have it (#76: macOS, Windows, musl too).
    let libc = match (t.os, t.env) {
        (Os::Linux, Env::Gnu) => gnu_libc(t, cc)?,
        (Os::Linux, _) => {
            let m = crate::musl::libc(t, cc)?;
            crate::musl::runtime_libc(t, cc, &m)
        }
        (Os::Macos, _) => darwin_libc(cc),
        (Os::Windows, _) => Libc {
            name: "mingw".into(),
            args: crate::mingw::runtime_args(cc),
            start: Vec::new(),
        },
        _ => {
            return Err(format!(
                "`--lib` isn't supported for {t}: build a wasm module instead"
            ));
        }
    };
    let runtime = runtime_objects(t, &libc)?;
    // (No `main`: the C program has its own.)
    let objs = runtime
        .lazy
        .into_iter()
        .filter(|p| p.file_name().is_none_or(|n| n != "pikoc_main.o"))
        .collect();
    Ok((objs, crate::builtins::objects(t, cc)?))
}

/// A static library: the program's object, the runtime's and compiler-rt's, archived with
/// LLVM's archive writer (`pikoc ar`, with pikoc's own clang) or `llvm-ar` (next to clang), so a C
/// linker takes only what's used.
pub fn link_static_lib(t: Target, obj: &Path, out: &Path) -> Result<(), String> {
    let (runtime, builtins) = library_runtime(t)?;
    let cc = clang()?;
    let mut ar = if cc.pre.is_empty() {
        Command::new(
            cc.exe
                .parent()
                .map(|d| d.join("llvm-ar"))
                .filter(|p| p.is_file())
                .unwrap_or_else(|| "llvm-ar".into()),
        )
    } else {
        let mut c = Command::new(&cc.exe);
        c.arg("ar");
        c
    };
    let _ = std::fs::remove_file(out);
    let res = ar
        .arg("rcsD")
        .arg(out)
        .arg(obj)
        .args(&runtime)
        .args(&builtins)
        .output()
        .map_err(|e| format!("cannot run {}: {e}", ar.get_program().display()))?;
    if !res.status.success() {
        return Err(format!(
            "archiving failed:\n{}",
            String::from_utf8_lossy(&res.stderr)
        ));
    }
    Ok(())
}

/// A shared library exporting only `exports` (a version script hides the runtime's symbols),
/// against the glibc stubs like an executable.
pub fn link_shared_lib(
    t: Target,
    obj: &Path,
    out: &Path,
    exports: &[String],
    links: &[String],
    lib_dirs: &[PathBuf],
) -> Result<(), String> {
    use crate::target::Os;
    match (t.os, t.env) {
        (Os::Macos, _) => return link_dylib(t, obj, out, exports, links, lib_dirs),
        (Os::Windows, _) => return link_dll(t, obj, out, exports, links, lib_dirs),
        (Os::Linux, Env::Musl) => return link_musl_so(t, obj, out, exports),
        _ => {}
    }
    let (runtime, builtins) = library_runtime(t)?;
    let cc = clang()?;
    let stubs = crate::glibc::stubs(t, cc)?;
    let script = out.with_extension("pikoc-version");
    let globals: String = exports.iter().map(|e| format!("{e}; ")).collect();
    std::fs::write(&script, format!("{{ global: {globals}local: *; }};\n"))
        .map_err(|e| format!("cannot write {}: {e}", script.display()))?;
    let soname = out
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut args = common_args(t);
    args.extend(["-shared".to_string(), "-soname".into(), soname]);
    args.push(format!("--version-script={}", script.display()));
    args.push("-o".into());
    args.push(out.display().to_string());
    args.push(obj.display().to_string());
    lazy(&mut args, &runtime);
    lazy(&mut args, &builtins);
    args.push("--as-needed".into());
    args.extend(paths(&stubs));
    args.extend(system_libs(t, links, &stubs, lib_dirs));
    let r = pikoc_lld::link_elf(&args).map_err(|e| format!("linking failed:\n{e}"));
    let _ = std::fs::remove_file(&script);
    r
}

/// A version script exporting `exports` only (ELF shared libraries).
fn version_script(out: &Path, exports: &[String]) -> Result<PathBuf, String> {
    let script = out.with_extension("pikoc-version");
    let globals: String = exports.iter().map(|e| format!("{e}; ")).collect();
    std::fs::write(&script, format!("{{ global: {globals}local: *; }};\n"))
        .map_err(|e| format!("cannot write {}: {e}", script.display()))?;
    Ok(script)
}

/// A musl shared library (#76): musl's libc stays undefined, for the loading program's
/// `libc.so` (a musl library can't carry its own: there's one libc per process).
fn link_musl_so(t: Target, obj: &Path, out: &Path, exports: &[String]) -> Result<(), String> {
    let (runtime, builtins) = library_runtime(t)?;
    let script = version_script(out, exports)?;
    let soname = out
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut args = common_args(t);
    args.extend(["-shared".to_string(), "-soname".into(), soname]);
    args.push(format!("--version-script={}", script.display()));
    args.push("-o".into());
    args.push(out.display().to_string());
    args.push(obj.display().to_string());
    lazy(&mut args, &runtime);
    lazy(&mut args, &builtins);
    let r = pikoc_lld::link_elf(&args).map_err(|e| format!("linking failed:\n{e}"));
    let _ = std::fs::remove_file(&script);
    r
}

/// A macOS dynamic library (#76): `@rpath/<name>` as its install name, only the exports
/// visible.
fn link_dylib(
    t: Target,
    obj: &Path,
    out: &Path,
    exports: &[String],
    links: &[String],
    lib_dirs: &[PathBuf],
) -> Result<(), String> {
    let (runtime, builtins) = library_runtime(t)?;
    let arch = match t.arch {
        Arch::X86_64 => "x86_64",
        _ => "arm64",
    };
    let name = out
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut args: Vec<String> = vec![
        "-arch".into(),
        arch.into(),
        "-platform_version".into(),
        "macos".into(),
        MACOS_MIN.into(),
        MACOS_SDK.into(),
        "-dylib".into(),
        "-install_name".into(),
        format!("@rpath/{name}"),
        "-dead_strip".into(),
        "-o".into(),
        out.display().to_string(),
    ];
    for e in exports {
        args.push("-exported_symbol".into());
        args.push(format!("_{e}"));
    }
    args.push(obj.display().to_string());
    args.push("--start-lib".into());
    args.extend(paths(&runtime));
    args.extend(paths(&builtins));
    args.push("--end-lib".into());
    args.push(
        pikoc_runtime::zig_libc_dir()
            .join("darwin/libSystem.tbd")
            .display()
            .to_string(),
    );
    let libsystem = ["c", "m", "pthread", "dl", "System", "rt", "util", "resolv"];
    let wanted: Vec<&String> = links
        .iter()
        .filter(|l| !libsystem.contains(&l.as_str()))
        .collect();
    if !wanted.is_empty() {
        args.extend(lib_dirs.iter().map(|d| format!("-L{}", d.display())));
        args.extend(wanted.iter().map(|l| format!("-l{l}")));
    }
    pikoc_lld::link_macho(&args).map_err(|e| format!("linking failed:\n{e}"))
}

/// A Windows DLL (#76) and its import library (`<name>.lib` beside it): MinGW's DLL entry,
/// only the exports exported.
fn link_dll(
    t: Target,
    obj: &Path,
    out: &Path,
    exports: &[String],
    links: &[String],
    lib_dirs: &[PathBuf],
) -> Result<(), String> {
    let cc = clang()?;
    let mingw = crate::mingw::libc(t, cc)?;
    let (runtime, builtins) = library_runtime(t)?;
    let libm = crate::musl::libm(t)?;
    let machine = match t.arch {
        Arch::X86_64 => "x64",
        _ => "arm64",
    };
    let mut args: Vec<String> = [
        "-lldmingw",
        "-errorlimit:0",
        "-nologo",
        "-dll",
        "-dynamicbase",
        "-nxcompat",
        "-alternatename:__image_base__=__ImageBase",
    ]
    .map(String::from)
    .into();
    args.push(format!("-machine:{machine}"));
    if t.arch == Arch::X86_64 {
        args.push("-highentropyva".into());
    }
    args.push(format!("-out:{}", out.display()));
    args.push(format!("-implib:{}", out.with_extension("lib").display()));
    for e in exports {
        args.push(format!("-export:{e}"));
    }
    args.push(mingw.dll_start.display().to_string());
    args.push(obj.display().to_string());
    for group in [&runtime, &libm, &mingw.lib, &builtins] {
        args.push("-start-lib".into());
        args.extend(paths(group));
        args.push("-end-lib".into());
    }
    args.extend(paths(&mingw.imports));
    args.extend(paths(&windows_libs(t, cc, links, lib_dirs)?));
    pikoc_lld::link_coff(&args).map_err(|e| format!("linking failed:\n{e}"))
}

/// Links `obj` with the runtime into the executable `exe` for a Linux target.
/// `links` are the program's `@link` libraries (spec §12.1).
pub fn link_linux(
    t: Target,
    obj: &Path,
    exe: &Path,
    debug: bool,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    match t.env {
        Env::Musl => link_musl(t, obj, exe, debug, links, lib_dirs, notices),
        _ => link_gnu(t, obj, exe, debug, links, lib_dirs, notices),
    }
}

/// Library directories from `pikoc build -L` (searched before `project.json`'s `c.libDirs`).
static CLI_LIB_DIRS: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

/// Sets the directories `-L` gave (spec §12.1).
pub fn set_cli_lib_dirs(dirs: Vec<PathBuf>) {
    *CLI_LIB_DIRS.lock().unwrap_or_else(|e| e.into_inner()) = dirs;
}

pub fn cli_lib_dirs() -> Vec<PathBuf> {
    CLI_LIB_DIRS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
}

/// The hint for a library the linker didn't find.
fn lib_dirs_hint(t: Target) -> String {
    format!(
        "give the directory with `pikoc build -L <dir>`, or in project.json's \
         `\"c\": {{ \"libDirs\": {{ \"{}\": [\"…\"] }} }}`",
        t.alias()
    )
}

/// `-l` arguments for `@link` libraries, with `lib_dirs` and the system's library
/// directories for the target (a library the generated glibc stubs already provide, like `m`,
/// is left out).
fn system_libs(
    t: Target,
    links: &[String],
    provided: &[PathBuf],
    lib_dirs: &[PathBuf],
) -> Vec<String> {
    let mut out = Vec::new();
    // (The C library's own parts: musl has them all in `libc.a`, glibc's are stubs.)
    let libc = ["c", "m", "pthread", "dl", "rt", "util"];
    let wanted: Vec<&String> = links
        .iter()
        .filter(|l| !libc.contains(&l.as_str()))
        .filter(|l| {
            !provided.iter().any(|p| {
                p.file_name()
                    .is_some_and(|n| n.to_string_lossy().starts_with(&format!("lib{l}.so")))
            })
        })
        .collect();
    if wanted.is_empty() {
        return out;
    }
    out.extend(lib_dirs.iter().map(|d| format!("-L{}", d.display())));
    let ma = t.multiarch();
    for d in [
        format!("/usr/lib/{ma}"),
        format!("/lib/{ma}"),
        "/usr/local/lib".to_string(),
        "/usr/lib".to_string(),
    ] {
        if Path::new(&d).is_dir() {
            out.push(format!("-L{d}"));
        }
    }
    out.extend(wanted.iter().map(|l| format!("-l{l}")));
    out
}

fn link_gnu(
    t: Target,
    obj: &Path,
    exe: &Path,
    debug: bool,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let runtime = runtime_objects(t, &gnu_libc(t, cc)?)?;
    let stubs = crate::glibc::stubs(t, cc)?;
    let loader = match t.arch {
        Arch::X86_64 => "/lib64/ld-linux-x86-64.so.2",
        _ => "/lib/ld-linux-aarch64.so.1",
    };
    let mut args = common_args(t);
    args.extend(["-pie", "-dynamic-linker", loader].map(String::from));
    args.push(build_id(obj));
    if debug {
        // Panic traces name frames through the dynamic symbol table.
        args.push("-export-dynamic".into());
    }
    let out_at = args.len() + 1;
    args.push("-o".into());
    args.push(exe.display().to_string());
    args.extend(paths(&runtime.start));
    args.push(obj.display().to_string());
    lazy(&mut args, &runtime.lazy);
    let builtins = crate::builtins::objects(t, cc)?;
    lazy(&mut args, &builtins);
    // Only the libraries something refers to become dependencies (libdl, libutil, …).
    args.push("--as-needed".into());
    args.extend(paths(&stubs));
    args.extend(system_libs(t, links, &stubs, lib_dirs));
    map_arg(&mut args, notices);
    link_split(args, out_at, exe, debug)?;
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
            (Part::CompilerRt, &builtins),
        ],
        &[],
    )
}

/// A build ID from the object's content (`--build-id=0x…`): both links of a release build
/// (the debug file and the stripped executable) get the same, which `pikoc symbolize` checks.
fn build_id(obj: &Path) -> String {
    use std::hash::{DefaultHasher, Hasher};
    let mut h = DefaultHasher::new();
    h.write(&std::fs::read(obj).unwrap_or_default());
    let a = h.finish();
    h.write_u8(1);
    format!("--build-id=0x{a:016x}{:016x}", h.finish())
}

/// Links (`args[out_at]` is the output path); a release build links twice: `exe.dbg` with the
/// debug info, then `exe` without it (same code and addresses, spec §7.1).
fn link_split(mut args: Vec<String>, out_at: usize, exe: &Path, debug: bool) -> Result<(), String> {
    if !debug {
        args[out_at] = debug_file(exe).display().to_string();
        pikoc_lld::link_elf(&args).map_err(|e| format!("linking failed:\n{e}"))?;
        args[out_at] = exe.display().to_string();
        args.push("--strip-debug".into());
    }
    pikoc_lld::link_elf(&args).map_err(|e| format!("linking failed:\n{e}"))
}

/// The separate debug file of a release executable: `app.dbg`.
pub fn debug_file(exe: &Path) -> PathBuf {
    let mut name = exe.file_name().unwrap_or_default().to_os_string();
    name.push(".dbg");
    exe.with_file_name(name)
}

/// musl targets are fully static (spec §15.1): musl's `libc.a` objects are linked in.
fn link_musl(
    t: Target,
    obj: &Path,
    exe: &Path,
    debug: bool,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let musl = crate::musl::libc(t, cc)?;
    let runtime = runtime_objects(t, &crate::musl::runtime_libc(t, cc, &musl))?;
    let mut args = common_args(t);
    args.push(build_id(obj));
    // (After `-static` and `-o`.)
    let out_at = args.len() + 2;
    args.extend(["-static", "-o"].map(String::from));
    args.push(exe.display().to_string());
    args.extend(paths(&musl.start));
    args.push(obj.display().to_string());
    lazy(&mut args, &runtime.lazy);
    lazy(&mut args, &musl.lib);
    let builtins = crate::builtins::objects(t, cc)?;
    lazy(&mut args, &builtins);
    // (Static libraries built for musl, if the system has them.)
    args.extend(system_libs(t, links, &[], lib_dirs));
    args.extend(paths(&musl.end));
    map_arg(&mut args, notices);
    link_split(args, out_at, exe, debug)?;
    // (musl's start files are always in.)
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
            (Part::CompilerRt, &builtins),
        ],
        &[Part::Musl],
    )
}

/// Windows (MinGW): lld's COFF linker in MinGW mode, MinGW's CRT and import libraries.
pub fn link_windows(
    t: Target,
    obj: &Path,
    exe: &Path,
    links: &[String],
    lib_dirs: &[PathBuf],
    notices: Option<&Path>,
) -> Result<(), String> {
    let cc = clang()?;
    let mingw = crate::mingw::libc(t, cc)?;
    let libc = Libc {
        name: "mingw".into(),
        args: crate::mingw::runtime_args(cc),
        start: Vec::new(),
    };
    let runtime = runtime_objects(t, &libc)?;
    let builtins = crate::builtins::objects(t, cc)?;
    let libm = crate::musl::libm(t)?;
    let machine = match t.arch {
        Arch::X86_64 => "x64",
        _ => "arm64",
    };
    let mut args: Vec<String> = [
        "-lldmingw",
        "-errorlimit:0",
        "-nologo",
        "-subsystem:console",
        "-dynamicbase",
        "-nxcompat",
        "-alternatename:__image_base__=__ImageBase",
    ]
    .map(String::from)
    .into();
    args.push(format!("-machine:{machine}"));
    if t.arch == Arch::X86_64 {
        args.push("-highentropyva".into());
    }
    args.push(format!("-out:{}", exe.display()));
    args.push(mingw.start.display().to_string());
    args.push(obj.display().to_string());
    // musl's math before MinGW's and the UCRT's (`crate::musl::libm`).
    for group in [&runtime.lazy, &libm, &mingw.lib, &builtins] {
        args.push("-start-lib".into());
        args.extend(paths(group));
        args.push("-end-lib".into());
    }
    args.extend(paths(&mingw.imports));
    args.extend(paths(&windows_libs(t, cc, links, lib_dirs)?));
    if let Some(n) = notices {
        args.push(format!("-lldmap:{}", notices::map_file(n).display()));
    }
    pikoc_lld::link_coff(&args).map_err(|e| format!("linking failed:\n{e}"))?;
    // (MinGW's start file is always in.)
    write_notices(
        notices,
        &[
            (Part::MbedTls, &prefixed(&runtime, "mbedtls_")),
            (Part::Miniz, &prefixed(&runtime, "miniz_")),
            (Part::Ed25519, &prefixed(&runtime, "ed25519_")),
            (Part::Musl, &libm),
            (Part::CompilerRt, &builtins),
        ],
        &[Part::Mingw],
    )
}

/// The libraries `@link` names for Windows (spec §12.1): `name.lib`, `libname.dll.a` or
/// `libname.a` in `lib_dirs`, else a system DLL's import library made from MinGW's `.def`
/// files (`user32`, `gdi32`, `ws2_32`, `opengl32`, …). The C library's parts (`m`,
/// `pthread`, …) are there already.
fn windows_libs(
    t: Target,
    cc: &Clang,
    links: &[String],
    lib_dirs: &[PathBuf],
) -> Result<Vec<PathBuf>, String> {
    let libc = ["c", "m", "pthread", "dl", "rt", "util"];
    let mut out = Vec::new();
    for l in links.iter().filter(|l| !libc.contains(&l.as_str())) {
        let names = [
            format!("{l}.lib"),
            format!("lib{l}.dll.a"),
            format!("lib{l}.a"),
        ];
        let found = lib_dirs
            .iter()
            .flat_map(|d| names.iter().map(move |n| d.join(n)))
            .find(|p| p.is_file());
        match found {
            Some(p) => out.push(p),
            None => match crate::mingw::system_import_lib(t, cc, l)? {
                Some(p) => out.push(p),
                None => {
                    return Err(format!(
                        "linking failed: can't find the library `{l}` for {} (`{l}.lib`, \
                         `lib{l}.dll.a` or `lib{l}.a`): {}",
                        t.alias(),
                        lib_dirs_hint(t)
                    ));
                }
            },
        }
    }
    Ok(out)
}

/// `@link` libraries as static archives, `libname.a` in `lib_dirs` (WASI, which has no
/// shared libraries); the C library's parts are in wasi-libc already.
fn static_libs(t: Target, links: &[String], lib_dirs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let libc = ["c", "m", "pthread", "dl", "rt", "util"];
    let mut out = Vec::new();
    for l in links.iter().filter(|l| !libc.contains(&l.as_str())) {
        match lib_dirs
            .iter()
            .map(|d| d.join(format!("lib{l}.a")))
            .find(|p| p.is_file())
        {
            Some(p) => out.push(p),
            None => {
                return Err(format!(
                    "linking failed: can't find the library `{l}` for {} (`lib{l}.a`): {}",
                    t.alias(),
                    lib_dirs_hint(t)
                ));
            }
        }
    }
    Ok(out)
}

fn common_args(t: Target) -> Vec<String> {
    [
        "--build-id",
        "--eh-frame-hdr",
        "-z",
        "relro",
        "-z",
        "now",
        "-z",
        "noexecstack",
        "-m",
        emulation(t.arch),
    ]
    .map(String::from)
    .into()
}

fn paths(ps: &[PathBuf]) -> impl Iterator<Item = String> + '_ {
    ps.iter().map(|p| p.display().to_string())
}

/// Objects that behave like an archive: only the ones the program needs are linked.
fn lazy(args: &mut Vec<String>, objs: &[PathBuf]) {
    args.push("--start-lib".into());
    args.extend(paths(objs));
    args.push("--end-lib".into());
}

/// How the runtime is compiled against a C library.
pub(crate) struct Libc {
    /// Name of the libc build in cache keys.
    pub name: String,
    /// Compiler arguments: header directories and defines.
    pub args: Vec<String>,
    /// Start files to compile with the runtime (glibc's are ours), with an extra flag.
    pub start: Vec<(PathBuf, Option<&'static str>)>,
}

/// The arguments that make clang read C headers as `t` sees them (#75: a `c:` import for a
/// cross target): its triple and the bundled libc headers the runtime is built with, instead
/// of the host's.
pub(crate) fn header_args(t: Target) -> Result<Vec<String>, String> {
    use crate::target::{Env, Os};
    let cc = clang()?;
    let libc = match (t.os, t.env) {
        (Os::Macos, _) => darwin_libc(cc).args,
        (Os::Linux, Env::Musl) => {
            let m = crate::musl::libc(t, cc)?;
            crate::musl::runtime_libc(t, cc, &m).args
        }
        (Os::Linux, _) => gnu_libc(t, cc)?.args,
        (Os::Windows, _) => crate::mingw::runtime_args(cc),
        (Os::Wasi, _) => crate::wasi::runtime_libc(cc).args,
        (Os::Browser, _) => crate::wasi::runtime_libc_for(cc, true).args,
    };
    let mut args = vec![
        format!("--target={}", t.clang_triple()),
        "-nostdinc".to_string(),
    ];
    args.extend(libc);
    Ok(args)
}

/// glibc: Zig's multi-version headers (see `third_party/zig-libc/README.md`) for the target's
/// version, and our start files.
fn gnu_libc(t: Target, cc: &Clang) -> Result<Libc, String> {
    let inc = pikoc_runtime::zig_libc_dir().join("include");
    let arch = match t.arch {
        Arch::X86_64 => "x86",
        _ => "aarch64",
    };
    let mut args = vec!["-isystem".into(), format!("{}/include", cc.resource_dir)];
    for d in [
        format!("{arch}-linux-gnu"),
        "generic-glibc".into(),
        format!("{arch}-linux-any"),
        "any-linux-any".into(),
    ] {
        args.push("-isystem".into());
        args.push(inc.join(d).display().to_string());
    }
    let (major, minor) = t.glibc.expect("a gnu target");
    if major != 2 {
        return Err(format!("glibc {major}.{minor} doesn't exist"));
    }
    // Zig's headers declare what this glibc version has.
    args.push(format!("-D__GLIBC_MINOR__={minor}"));
    let crt = pikoc_runtime::source_dir().join("../glibc");
    let start = match t.arch {
        Arch::X86_64 => "start_x86_64.S",
        _ => "start_aarch64.S",
    };
    Ok(Libc {
        name: format!("glibc{major}.{minor}"),
        args,
        start: vec![
            (crt.join(start), None),
            (crt.join("crt.c"), Some("-std=c11")),
        ],
    })
}

/// The clang pikoc compiles C with (decision 298): `PIKOC_CLANG`; else its own (`pikoc clang`,
/// when the `pikoc` executable has one and said so through [`use_own_clang`]); else the one of
/// the LLVM installation pikoc was built with, `clang-23` or `clang` on PATH. With its resource
/// directory (for `stddef.h` and friends) and version.
pub(crate) struct Clang {
    pub exe: PathBuf,
    /// Arguments before clang's own (`clang` for `pikoc clang`).
    pre: Vec<String>,
    pub resource_dir: String,
    version: String,
}

impl Clang {
    /// A command running this clang (its arguments still to add).
    pub fn command(&self) -> Command {
        let mut c = Command::new(&self.exe);
        c.args(&self.pre)
            .arg("-resource-dir")
            .arg(&self.resource_dir);
        c
    }
}

/// pikoc's own clang: `exe clang …`, with builtin headers in `resource_dir/include`.
static OWN_CLANG: OnceLock<(PathBuf, PathBuf)> = OnceLock::new();

/// Makes the driver compile C with `exe clang …` (the `pikoc` executable, built with
/// `pikoc-clang`) rather than an installed clang. Called by `pikoc` before anything else.
pub fn use_own_clang(exe: PathBuf, resource_dir: PathBuf) {
    let _ = OWN_CLANG.set((exe, resource_dir));
}

pub(crate) fn clang() -> Result<&'static Clang, String> {
    static CLANG: OnceLock<Result<Clang, String>> = OnceLock::new();
    CLANG
        .get_or_init(|| {
            let installed = std::env::var_os("PIKOC_CLANG")
                .filter(|c| !c.is_empty())
                .map(PathBuf::from);
            let (exe, pre, resource_dir) = match (installed, OWN_CLANG.get()) {
                (None, Some((exe, rd))) => (
                    exe.clone(),
                    vec!["clang".to_string()],
                    Some(rd.to_string_lossy().into_owned()),
                ),
                (installed, _) => {
                    let exe = installed
                        .or_else(|| {
                            option_env!("LLVM_SYS_231_PREFIX")
                                .map(|p| Path::new(p).join("bin/clang"))
                                .filter(|p| p.is_file())
                        })
                        .or_else(|| on_path("clang-23"))
                        .unwrap_or_else(|| "clang".into());
                    (exe, Vec::new(), None)
                }
            };
            let ask = |arg: &str| -> Result<String, String> {
                let out = Command::new(&exe)
                    .args(&pre)
                    .arg(arg)
                    .output()
                    .map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
                Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
            };
            let resource_dir = match resource_dir {
                Some(rd) => rd,
                None => ask("-print-resource-dir")?,
            };
            Ok(Clang {
                version: ask("--version")?,
                resource_dir,
                pre,
                exe,
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// `name` found on PATH.
fn on_path(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(name))
        .find(|p| p.is_file())
}

/// The runtime compiled for a target.
#[derive(Clone)]
struct RuntimeObjects {
    /// Linked as they are: the start files.
    start: Vec<PathBuf>,
    /// Linked as needed: the runtime and Mbed TLS.
    lazy: Vec<PathBuf>,
}

/// The runtime (and Mbed TLS) compiled for `t` against `libc`.
fn runtime_objects(t: Target, libc: &Libc) -> Result<RuntimeObjects, String> {
    // Threads of one process (the golden tests) wait for one build.
    static BUILT: Mutex<Vec<(Target, RuntimeObjects)>> = Mutex::new(Vec::new());
    let mut built = BUILT.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, objs)) = built.iter().find(|(b, _)| *b == t) {
        return Ok(objs.clone());
    }
    let jobs = runtime_jobs(t, libc)?;
    let name = format!("{}-{}", t.llvm_triple(), libc.name);
    // The runtime's headers too (Mbed TLS's are vendored and never change on their own).
    let mut headers: Vec<PathBuf> = std::fs::read_dir(pikoc_runtime::include_dir())
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .collect();
    let tz = pikoc_runtime::tzdata_dir();
    headers.extend([tz.join("tzdata.bin"), tz.join("windows_zones.inc")]);
    headers.push(pikoc_runtime::include_dir().join("../wasi/imports.h"));
    let dir = cached_build("runtime", &name, &jobs, &headers, |_| Ok(()))?;
    let pick = |start: bool| {
        jobs.iter()
            .filter(|j| j.start == start)
            .map(|j| dir.join(&j.obj))
            .collect()
    };
    let objects = RuntimeObjects {
        start: pick(true),
        lazy: pick(false),
    };
    built.push((t, objects.clone()));
    Ok(objects)
}

/// Compiles `jobs` into a cache directory `$TMPDIR/pikoc-cache/<kind>/<name>-<hash>`, keyed by
/// the compiler, the arguments, the sources and `inputs`, unless it exists. `prepare` fills
/// the directory first (generated headers). Processes race harmlessly: each builds in a
/// directory of its own and renames it into place.
pub(crate) fn cached_build(
    kind: &str,
    name: &str,
    jobs: &[Job],
    inputs: &[PathBuf],
    prepare: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<PathBuf, String> {
    let cc = clang()?;
    let dir = {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        RUNTIME_CACHE_FORMAT.hash(&mut h);
        cc.exe.hash(&mut h);
        cc.version.hash(&mut h);
        for j in jobs {
            j.args.hash(&mut h);
            j.obj.hash(&mut h);
            std::fs::read(&j.src)
                .map_err(|e| format!("cannot read {}: {e}", j.src.display()))?
                .hash(&mut h);
        }
        for p in inputs {
            std::fs::read(p).unwrap_or_default().hash(&mut h);
        }
        pikoc_runtime::cache_dir()
            .join(kind)
            .join(format!("{name}-{:016x}", h.finish()))
    };
    if dir.is_dir() {
        return Ok(dir);
    }
    let tmp = dir.with_extension(format!("tmp{}", crate::tmp_suffix()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;
    prepare(&tmp)?;
    compile_all(cc, kind, jobs, &tmp)?;
    if std::fs::rename(&tmp, &dir).is_err() {
        // Another process got there first.
        let _ = std::fs::remove_dir_all(&tmp);
        if !dir.is_dir() {
            return Err(format!("cannot create {}", dir.display()));
        }
    }
    Ok(dir)
}

pub(crate) struct Job {
    pub src: PathBuf,
    /// The object's file name in the build directory.
    pub obj: String,
    pub args: Vec<String>,
    /// A start file (always linked).
    pub start: bool,
}

fn runtime_jobs(t: Target, libc: &Libc) -> Result<Vec<Job>, String> {
    let mut common: Vec<String> =
        vec![format!("--target={}", t.clang_triple()), "-nostdinc".into()];
    common.extend(libc.args.iter().cloned());
    common.extend(
        [
            "-O2",
            "-g",
            "-fno-omit-frame-pointer",
            "-ffunction-sections",
            "-fdata-sections",
            "-w",
        ]
        .map(String::from),
    );
    if t.arch == Arch::Wasm32 {
        // setjmp/longjmp through Wasm exception handling, as generated code does.
        common.extend(
            [
                "-mexception-handling",
                "-mllvm",
                "-wasm-enable-sjlj",
                "-mllvm",
                "-wasm-use-legacy-eh=false",
            ]
            .map(String::from),
        );
    } else {
        // (PIC on wasm is the dynamic-linking ABI.)
        common.push("-fPIC".into());
    }
    if t.arch == Arch::Aarch64 {
        // Inline LL/SC atomics, not calls to the `__aarch64_*` helpers (compiler-rt's
        // assembly, which isn't vendored).
        common.push("-mno-outline-atomics".into());
    }
    let mbed = pikoc_runtime::mbedtls_dir();
    for d in [
        pikoc_runtime::include_dir(),
        mbed.join("include"),
        mbed.join("library"),
    ] {
        common.push(format!("-I{}", d.display()));
    }
    common.push("-DMBEDTLS_USER_CONFIG_FILE=\"pikoc_mbedtls_config.h\"".into());
    let miniz = pikoc_runtime::miniz_dir();
    common.push(format!("-I{}", miniz.display()));
    let ed25519 = pikoc_runtime::ed25519_dir();
    common.push(format!("-I{}", ed25519.display()));
    common.extend(pikoc_runtime::MINIZ_DEFINES.map(|d| format!("-D{d}")));
    // The bundled tz database (pikoc_tzdata.c embeds it on Windows).
    let tz = pikoc_runtime::canonical(&pikoc_runtime::tzdata_dir())
        .map_err(|e| format!("cannot find the bundled tz database: {e}"))?;
    common.push(format!("-I{}", clang_path(&tz)));
    common.push(format!(
        "-DPIKOC_TZDATA_BIN=\"{}\"",
        clang_path(&tz.join("tzdata.bin"))
    ));
    let mut jobs = Vec::new();
    let mut dirs = vec![
        (pikoc_runtime::source_dir(), "-std=c11", ""),
        (mbed.join("library"), "-std=c99", "mbedtls_"),
        (miniz, "-std=c99", "miniz_"),
        (ed25519, "-std=c99", "ed25519_"),
    ];
    if t.arch == Arch::Wasm32 {
        // The WASI bindings (`runtime/wasi`).
        dirs.push((
            pikoc_runtime::include_dir().join("../wasi"),
            "-std=c11",
            "wasi_",
        ));
    }
    for (dir, std, prefix) in dirs {
        let mut srcs: Vec<PathBuf> = std::fs::read_dir(&dir)
            .map_err(|e| format!("cannot read {}: {e}", dir.display()))?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "c"))
            .collect();
        srcs.sort();
        for src in srcs {
            let stem = src.file_stem().unwrap().to_string_lossy();
            let mut args = common.clone();
            args.push(std.into());
            jobs.push(Job {
                obj: format!("{prefix}{stem}.o"),
                src,
                args,
                start: false,
            });
        }
    }
    for (src, flag) in &libc.start {
        let mut args = common.clone();
        args.extend(flag.map(String::from));
        jobs.push(Job {
            obj: format!("start_{}.o", src.file_name().unwrap().to_string_lossy()),
            src: src.clone(),
            args,
            start: true,
        });
    }
    Ok(jobs)
}

/// Runs the jobs on as many threads as there are CPUs.
fn compile_all(clang: &Clang, what: &str, jobs: &[Job], out: &Path) -> Result<(), String> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let errors = Mutex::new(Vec::new());
    let n = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
    std::thread::scope(|s| {
        for _ in 0..n {
            s.spawn(|| {
                while let Some(j) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let mut cmd = clang.command();
                    cmd.args(&j.args);
                    // For scripts/prune-windows-headers.sh: which headers each object used.
                    if std::env::var_os("PIKOC_DEPFILES").is_some() {
                        cmd.arg("-MD")
                            .arg("-MF")
                            .arg(out.join(format!("{}.d", j.obj)));
                    }
                    let r = cmd
                        .arg("-c")
                        .arg(&j.src)
                        .arg("-o")
                        .arg(out.join(&j.obj))
                        .output();
                    let failed = match r {
                        Ok(o) if o.status.success() => continue,
                        Ok(o) => String::from_utf8_lossy(&o.stderr).into_owned(),
                        Err(e) => format!("cannot run {}: {e}", clang.exe.display()),
                    };
                    errors.lock().unwrap().push(format!(
                        "compiling the {what} ({}) failed:\n{failed}",
                        j.src.display()
                    ));
                }
            });
        }
    });
    let errors = errors.into_inner().unwrap();
    match errors.first() {
        None => Ok(()),
        Some(e) => Err(e.clone()),
    }
}

/// A path as clang takes it in flags and C string literals: on Windows without the verbatim
/// prefix `canonicalize` adds (`\\?\`), and with `/` (a `\` in a string literal escapes).
pub(crate) fn clang_path(p: &Path) -> String {
    let s = p.display().to_string();
    if cfg!(windows) {
        s.strip_prefix(r"\\?\").unwrap_or(&s).replace('\\', "/")
    } else {
        s
    }
}
