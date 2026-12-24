//! `c:` imports (spec §12.2, decision 262): a C header made into a pikoc module. Instead of an
//! embedded libclang, the compiler asks the clang it already uses for the header's AST as JSON
//! (`-Xclang -ast-dump=json`) and its macros (`-E -dM`), and generates:
//!
//! - `extern "C"` declarations for its functions, variadic ones too, and those taking or
//!   returning structs by value (through C shims, decision 330; #75),
//! - `@pod` structs for complete structs whose fields all map; bit-fields (#75) become byte or
//!   integer storage at clang's offsets for the target (its record layout), read and written
//!   through generated `name()` / `setName(v)` methods,
//! - constants for enumerators and for `#define`s that are plain number or string literals,
//!   and functions for function-like macros that are integer arithmetic over their parameters
//!   (#75).
//!
//! For a cross target the header is read as that target sees it (its triple and pikoc's bundled
//! libc headers, #75), and each generated module is cached by the contents of every file the
//! header includes, the flags and the target.
//!
//! C types map as §12.1 says: `char`/`short`/`int`/`long`/`long long` (signed or not) to
//! `i8`…`u64` (`long` pointer-sized), `float`/`double`, `_Bool`, pointers to `ptr<T>` (`void *`
//! to `ptr<void>`, unknown pointees too), `const char *` parameters to `string`, function
//! pointers to `extern "C" (…) => R`, enums to `c_int`. Typedefs are seen through.

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Where a header comes from and how to build against it.
#[derive(Clone, Debug, Default)]
pub struct CConfig {
    /// `-I` directories (`project.json`'s `c.include`, pkg-config's).
    pub include: Vec<String>,
    /// Other compiler flags (pkg-config's `--cflags` besides `-I`).
    pub cflags: Vec<String>,
    /// Libraries to link (`c.link`, pkg-config's `-l`).
    pub link: Vec<String>,
}

/// `project.json`'s `"c": { "include": […], "link": […], "pkgConfig": […] }`, found in `dir`
/// or above it, with each pkg-config package's flags added.
pub fn config(dir: &Path) -> Result<CConfig, String> {
    let mut cfg = CConfig::default();
    let mut d = Some(pikoc_runtime::canonical(dir).unwrap_or_else(|_| dir.to_path_buf()));
    let mut found = None;
    while let Some(cur) = d {
        let p = cur.join("project.json");
        if p.is_file() {
            found = Some((cur.clone(), p));
            break;
        }
        d = cur.parent().map(Path::to_path_buf);
    }
    let Some((root, path)) = found else {
        return Ok(cfg);
    };
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let json: Value = serde_json::from_str(&text)
        .map_err(|e| format!("{} isn't valid JSON: {e}", path.display()))?;
    let list = |k: &str| -> Vec<String> {
        json.get("c")
            .and_then(|c| c.get(k))
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default()
    };
    for inc in list("include") {
        let p = Path::new(&inc);
        let p = if p.is_absolute() {
            p.to_path_buf()
        } else {
            root.join(p)
        };
        cfg.include.push(p.display().to_string());
    }
    cfg.link = list("link");
    for pkg in list("pkgConfig") {
        let run = |flag: &str| -> Result<String, String> {
            let out = Command::new("pkg-config")
                .args([flag, &pkg])
                .output()
                .map_err(|e| format!("cannot run pkg-config for `{pkg}`: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "pkg-config doesn't know `{pkg}`: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
            Ok(String::from_utf8_lossy(&out.stdout).into_owned())
        };
        for f in run("--cflags")?.split_whitespace() {
            match f.strip_prefix("-I") {
                Some(d) => cfg.include.push(d.to_string()),
                None => cfg.cflags.push(f.to_string()),
            }
        }
        for f in run("--libs-only-l")?.split_whitespace() {
            if let Some(l) = f.strip_prefix("-l") {
                cfg.link.push(l.to_string());
            }
        }
    }
    Ok(cfg)
}

/// The library directories for `target` (spec §12.1): `-L`'s, then `project.json`'s
/// `"c": { "libDirs": […] }` (found in `dir` or above), a list for every target or a map from
/// target names (`windows-x64`, a triple, …) to lists. Relative paths are from the project.
pub fn lib_dirs(dir: &Path, target: crate::Target) -> Vec<PathBuf> {
    let mut out = crate::link::cli_lib_dirs();
    let Some((root, json)) = project_json(dir) else {
        return out;
    };
    let same = |name: &str| {
        crate::Target::parse(name)
            .is_ok_and(|t| (t.arch, t.os, t.env) == (target.arch, target.os, target.env))
    };
    let lists: Vec<&Value> = match json.get("c").and_then(|c| c.get("libDirs")) {
        Some(Value::Array(_)) => vec![&json["c"]["libDirs"]],
        Some(Value::Object(m)) => m.iter().filter(|(k, _)| same(k)).map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    for list in lists {
        for d in list
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
        {
            let p = Path::new(d);
            out.push(if p.is_absolute() {
                p.to_path_buf()
            } else {
                root.join(p)
            });
        }
    }
    out
}

/// The nearest `project.json` at `dir` or above: its directory and contents (`None` if
/// there's none or it isn't valid JSON).
fn project_json(dir: &Path) -> Option<(PathBuf, Value)> {
    let start = pikoc_runtime::canonical(dir).unwrap_or_else(|_| dir.to_path_buf());
    let root = start
        .ancestors()
        .find(|d| d.join("project.json").is_file())?
        .to_path_buf();
    let text = std::fs::read_to_string(root.join("project.json")).ok()?;
    Some((root, serde_json::from_str(&text).ok()?))
}

/// A temporary `.c` file's path, unique in this process too: `pikoc lint` checks files on
/// several threads, and two of them may read the same header at once (one would remove the
/// file under the other's clang, which then sees none of its macros).
fn temp_c_file(name: &str) -> std::path::PathBuf {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    pikoc_runtime::cache_dir().join(format!("cheader-{}-{n}-{name}.c", std::process::id()))
}

/// The pikoc module for `c:<header>` (a system header like `math.h`, or `./x.h` relative to
/// `dir`).
pub fn generate(
    header: &str,
    dir: &Path,
    cfg: &CConfig,
    target: crate::Target,
) -> Result<String, String> {
    let cc = crate::link::clang()?;
    // (A cross target reads the header with its own triple and libc headers, #75.)
    let cross = if target.is_host() {
        Vec::new()
    } else {
        crate::link::header_args(target)?
    };
    let include = if header.starts_with("./") || header.starts_with("../") {
        let p = dir.join(header);
        let p = pikoc_runtime::canonical(&p)
            .map_err(|e| format!("cannot find {}: {e}", p.display()))?;
        format!("#include \"{}\"\n", p.display())
    } else {
        format!("#include <{header}>\n")
    };
    let tmp = temp_c_file(&header.replace(['/', '.'], "_"));
    std::fs::write(&tmp, &include).map_err(|e| format!("cannot write {}: {e}", tmp.display()))?;
    let base = |c: &mut Command| {
        c.args(&cross);
        c.arg("-x").arg("c").arg("-std=gnu17");
        for i in &cfg.include {
            c.arg(format!("-I{i}"));
        }
        c.args(&cfg.cflags);
    };
    // The cache (#75): the module for these inputs, keyed by every file the header includes.
    let mut deps = cc.command();
    base(&mut deps);
    deps.args(["-M"]).arg(&tmp);
    let cache_file = deps.output().ok().filter(|o| o.status.success()).map(|o| {
        let text = String::from_utf8_lossy(&o.stdout).replace("\\\n", " ");
        let mut h = std::hash::DefaultHasher::new();
        use std::hash::{Hash, Hasher};
        (
            header,
            &cfg.include,
            &cfg.cflags,
            &cfg.link,
            target.to_string(),
            include_str!("cheader.rs"),
        )
            .hash(&mut h);
        let tmp_name = tmp.display().to_string();
        for dep in text.split_whitespace().skip(1) {
            if dep == tmp_name {
                continue;
            }
            dep.hash(&mut h);
            std::fs::read(dep).unwrap_or_default().hash(&mut h);
        }
        crate::fingerprint::cache_dir()
            .join("c-headers")
            .join(format!("{:016x}.pi", h.finish()))
    });
    if let Some(f) = &cache_file
        && let Ok(text) = std::fs::read_to_string(f)
    {
        let _ = std::fs::remove_file(&tmp);
        return Ok(text);
    }
    let mut ast = cc.command();
    base(&mut ast);
    ast.args(["-fsyntax-only", "-Xclang", "-ast-dump=json"])
        .arg(&tmp);
    let out = ast.output().map_err(|e| format!("cannot run clang: {e}"))?;
    if !out.status.success() {
        let _ = std::fs::remove_file(&tmp);
        return Err(format!(
            "clang can't read `{header}`:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let json: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("clang's AST of `{header}`: {e}"))?;
    // Record layouts for the target (bit-fields' offsets, #75).
    let mut lay = cc.command();
    base(&mut lay);
    lay.args(["-fsyntax-only", "-Xclang", "-fdump-record-layouts-complete"])
        .arg(&tmp);
    let layouts = lay
        .output()
        .map(|o| parse_layouts(&String::from_utf8_lossy(&o.stdout)))
        .unwrap_or_default();
    let mut macros = cc.command();
    base(&mut macros);
    macros.args(["-E", "-dM"]).arg(&tmp);
    let defs = macros
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default();
    // The compiler's own macros (`linux`, `__x86_64__`) aren't the header's.
    let empty = temp_c_file("empty");
    let _ = std::fs::write(&empty, "");
    let mut builtin = cc.command();
    base(&mut builtin);
    builtin.args(["-E", "-dM"]).arg(&empty);
    let predefined: BTreeSet<String> = builtin
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            l.strip_prefix("#define ")?
                .split(' ')
                .next()
                .map(String::from)
        })
        .collect();
    let _ = std::fs::remove_file(&empty);
    let defs: String = defs
        .lines()
        .filter(|l| {
            l.strip_prefix("#define ")
                .and_then(|r| r.split(' ').next())
                .is_some_and(|n| !predefined.contains(n))
        })
        .map(|l| format!("{l}\n"))
        .collect();
    let _ = std::fs::remove_file(&tmp);
    let text = Gen {
        layouts,
        ptr_size: if target.arch == crate::target::Arch::Wasm32 {
            4
        } else {
            8
        },
        ..Gen::default()
    }
    .module(header, &json, &defs, &cfg.link);
    if let Some(f) = &cache_file {
        if let Some(d) = f.parent() {
            let _ = std::fs::create_dir_all(d);
        }
        // (Written whole, then renamed: builds running at once never read half of one.)
        let part = f.with_extension(format!("{}.part", std::process::id()));
        if std::fs::write(&part, &text).is_ok() && std::fs::rename(&part, f).is_err() {
            let _ = std::fs::remove_file(&part);
        }
    }
    // (`PIKOC_DUMP_C=1` shows what a header became.)
    if std::env::var_os("PIKOC_DUMP_C").is_some() {
        eprintln!("──── c:{header}\n{text}");
    }
    Ok(text)
}

#[derive(Default)]
struct Gen {
    /// Complete structs whose fields map: name → fields (name, pikoc type).
    structs: BTreeMap<String, Vec<(String, String)>>,
    /// Every name the module declares (C's separate tag namespace can't clash here).
    used: BTreeSet<String>,
    /// Typedefs: name → the type it stands for.
    typedefs: BTreeMap<String, String>,
    /// Bit-field accessors of structs: name → methods (#75).
    methods: BTreeMap<String, String>,
    /// Record layouts for the target, by struct name (clang's `-fdump-record-layouts`).
    layouts: BTreeMap<String, RecLayout>,
    /// The target's pointer size in bytes.
    ptr_size: u64,
    /// Struct tags that aren't usable names, by the typedef naming the struct (`_div_t` →
    /// `div_t`).
    tag_alias: BTreeMap<String, String>,
}

/// A record's layout as clang dumps it: size, alignment, and each top-level field's byte offset
/// and, for a bit-field, its bit range (`None` for a zero-width one).
#[derive(Clone, Debug, Default)]
struct RecLayout {
    size: u64,
    align: u64,
    fields: Vec<LayField>,
}

#[derive(Clone, Debug)]
struct LayField {
    offset: u64,
    /// The bit range within the bytes from `offset`, for a bit-field (`None` for a zero-width
    /// one).
    bits: Option<(u64, u64)>,
    bitfield: bool,
}

/// clang's `-fdump-record-layouts-complete` output: each struct's layout by name.
fn parse_layouts(text: &str) -> BTreeMap<String, RecLayout> {
    let mut out = BTreeMap::new();
    let mut cur: Option<(String, RecLayout)> = None;
    for line in text.lines() {
        if line.starts_with("*** Dumping AST Record Layout") {
            cur = None;
            continue;
        }
        let Some((left, right)) = line.split_once('|') else {
            continue;
        };
        let left = left.trim();
        let depth = right.len() - right.trim_start().len();
        let body = right.trim();
        if left.is_empty() {
            // `[sizeof=24, align=8, …]`
            if let Some((name, mut l)) = cur.take()
                && let Some(inner) = body.strip_prefix('[')
            {
                for part in inner.trim_end_matches(']').split(',') {
                    let (k, v) = part.trim().split_once('=').unwrap_or(("", ""));
                    let n = v.trim().parse().unwrap_or(0);
                    match k {
                        "sizeof" => l.size = n,
                        "align" => l.align = n,
                        _ => {}
                    }
                }
                out.entry(name).or_insert(l);
            }
            continue;
        }
        if depth == 1 {
            // The record itself: `0 | struct Name`.
            if let Some(name) = body.strip_prefix("struct ") {
                cur = Some((name.trim().to_string(), RecLayout::default()));
            } else {
                cur = None;
            }
            continue;
        }
        if depth != 3 {
            continue;
        }
        let Some((_, l)) = cur.as_mut() else {
            continue;
        };
        let (offset, bits, bitfield) = match left.split_once(':') {
            Some((o, b)) => {
                let o: u64 = o.parse().unwrap_or(0);
                match b.split_once('-') {
                    Some((lo, hi)) if !hi.is_empty() => (
                        o,
                        Some((lo.parse().unwrap_or(0), hi.parse().unwrap_or(0))),
                        true,
                    ),
                    _ => (o, None, true),
                }
            }
            None => (left.parse().unwrap_or(0), None, false),
        };
        // (Fields pair with the AST's by position: names aren't needed here.)
        l.fields.push(LayField {
            offset,
            bits,
            bitfield,
        });
    }
    out
}

/// What a C type is in pikoc.
#[derive(Clone, Debug, PartialEq)]
enum CTy {
    /// A pikoc type spelled out.
    Ty(String),
    Void,
    /// A struct by value (not supported in signatures yet).
    Struct(String),
    /// A `const char *` (a `string` parameter).
    ConstStr,
}

impl Gen {
    fn module(mut self, header: &str, json: &Value, defs: &str, link: &[String]) -> String {
        let decls: Vec<&Value> = json
            .get("inner")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter(|d| !d["isImplicit"].as_bool().unwrap_or(false))
                    .collect()
            })
            .unwrap_or_default();
        // (Implicit ones too: clang's own `__size_t`.)
        for d in json
            .get("inner")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if d["kind"] == "TypedefDecl"
                && let Some(name) = d["name"].as_str()
            {
                self.typedefs.insert(name.to_string(), c_type(d));
            }
        }
        // `typedef struct { … } div_t;`: the anonymous struct takes the typedef's name (#75).
        // (So does one whose tag isn't a usable name: mingw's `typedef struct _div_t {…} div_t`.)
        let mut typedef_of: BTreeMap<String, String> = BTreeMap::new();
        for d in &decls {
            if d["kind"] == "TypedefDecl"
                && let Some(name) = d["name"].as_str()
                && ok_name(name)
                && let Some(id) = d["inner"][0]["decl"]["id"].as_str()
            {
                let tag = d["inner"][0]["decl"]["name"].as_str().unwrap_or("");
                if tag.is_empty() || !ok_name(tag) {
                    typedef_of.insert(id.to_string(), name.to_string());
                    if !tag.is_empty() {
                        self.tag_alias.insert(tag.to_string(), name.to_string());
                    }
                }
            }
        }
        // Structs first: their names make pointers to them typed.
        let mut pending: Vec<(String, &Value)> = Vec::new();
        for d in &decls {
            if d["kind"] == "RecordDecl"
                && d["tagUsed"] == "struct"
                && d["completeDefinition"].as_bool().unwrap_or(false)
            {
                let typedef = d["id"].as_str().and_then(|id| typedef_of.get(id).cloned());
                let name = match d["name"].as_str().filter(|n| !n.is_empty() && ok_name(n)) {
                    Some(n) => Some(n.to_string()),
                    None => typedef,
                };
                if let Some(name) = name
                    && ok_name(&name)
                {
                    pending.push((name, d));
                }
            }
        }
        // (A struct whose fields name structs that don't map doesn't map either: iterate.)
        let names: BTreeSet<String> = pending.iter().map(|(n, _)| n.clone()).collect();
        let mut known: BTreeSet<String> = names.clone();
        loop {
            let mut changed = false;
            self.structs.clear();
            for (name, d) in &pending {
                if !known.contains(name) {
                    continue;
                }
                match self.fields(d, &known) {
                    Some(fs) => {
                        self.structs.insert(name.clone(), fs);
                    }
                    None => {
                        known.remove(name);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut out =
            format!("// Generated by pikoc from the C header `{header}` (decision 262).\n\n");
        let mut fns = String::new();
        let mut consts = String::new();
        let mut seen_fns: BTreeSet<String> = BTreeSet::new();
        for d in &decls {
            match d["kind"].as_str() {
                Some("FunctionDecl") => {
                    let Some(name) = d["name"].as_str() else {
                        continue;
                    };
                    if !ok_name(name) || !seen_fns.insert(name.to_string()) {
                        continue;
                    }
                    if let Some(sig) = self.function(d) {
                        let _ = writeln!(fns, "  function {name}{sig}");
                        self.used.insert(name.to_string());
                    }
                }
                Some("EnumDecl") => self.enumerators(d, &mut consts),
                _ => {}
            }
        }
        for (name, fields) in &self.structs {
            if self.used.contains(name) {
                continue;
            }
            let fs: Vec<String> = fields.iter().map(|(n, t)| format!("  {n}: {t}")).collect();
            let methods = self.methods.get(name).cloned().unwrap_or_default();
            let _ = writeln!(
                out,
                "@pod export struct {name} {{\n{}\n{methods}}}\n",
                fs.join("\n")
            );
        }
        for l in link {
            let _ = writeln!(out, "@link({l:?})");
        }
        let _ = writeln!(out, "export extern \"C\" {{\n{fns}}}\n");
        out.push_str(&consts);
        let macro_consts = self.macros(defs);
        out.push_str(&macro_consts);
        out
    }

    /// A struct's fields, if all of them map (a struct with bit-fields through its layout).
    fn fields(&mut self, d: &Value, known: &BTreeSet<String>) -> Option<Vec<(String, String)>> {
        let decls: Vec<&Value> = d["inner"]
            .as_array()?
            .iter()
            .filter(|f| f["kind"] == "FieldDecl")
            .collect();
        if decls
            .iter()
            .any(|f| f["isBitfield"].as_bool().unwrap_or(false))
        {
            let name = d["name"].as_str().filter(|n| !n.is_empty())?;
            return self.bit_fields(name, &decls, known);
        }
        let mut out = Vec::new();
        for f in d["inner"].as_array()? {
            if f["kind"] != "FieldDecl" {
                continue;
            }
            let name = f["name"].as_str()?;
            let t = c_type(f);
            let ty = self.field_type(&t, known)?;
            out.push((pikoc_field(name), ty));
        }
        (!out.is_empty() && self.same_layout(d, &out)).then_some(out)
    }

    /// Whether pikoc lays `fields` out as C does the struct `d` (not a packed or an over-aligned
    /// one).
    fn same_layout(&self, d: &Value, fields: &[(String, String)]) -> bool {
        let attrs = |d: &Value| {
            d["inner"].as_array().is_some_and(|i| {
                i.iter().any(|a| {
                    matches!(
                        a["kind"].as_str(),
                        Some("PackedAttr" | "AlignedAttr" | "MaxFieldAlignmentAttr")
                    )
                })
            })
        };
        let plain = !attrs(d) && !d["inner"].as_array().into_iter().flatten().any(attrs);
        // (An unnamed struct's layout isn't found, nor the size of one in it.)
        let Some(lay) = d["name"].as_str().and_then(|n| self.layouts.get(n)) else {
            return plain;
        };
        let (mut pos, mut align) = (0u64, 1u64);
        for (i, (_, ty)) in fields.iter().enumerate() {
            let Some((size, al)) = self.size_align(ty) else {
                return plain;
            };
            pos = pos.next_multiple_of(al);
            if lay.fields.get(i).is_none_or(|f| f.offset != pos) {
                return false;
            }
            pos += size;
            align = align.max(al);
        }
        lay.fields.len() == fields.len()
            && lay.align == align
            && lay.size == pos.next_multiple_of(align)
    }

    fn field_type(&self, t: &str, known: &BTreeSet<String>) -> Option<String> {
        let t = clean(t);
        // A fixed array.
        if t.ends_with(']') {
            let (n, elem) = peel_array(&t)?;
            let elem = self.field_type(&elem, known)?;
            return Some(format!("[{elem}; {n}]"));
        }
        match self.map(&t, false, known) {
            CTy::Ty(s) => Some(s),
            CTy::Struct(s) if known.contains(&s) => Some(s),
            CTy::ConstStr => Some("ptr<u8>".into()),
            _ => None,
        }
    }

    /// The size and alignment of a field type (as the target lays it out), if known.
    fn size_align(&self, ty: &str) -> Option<(u64, u64)> {
        let p = self.ptr_size;
        let prim = match ty {
            "i8" | "u8" | "bool" => Some(1),
            "i16" | "u16" => Some(2),
            "i32" | "u32" | "f32" | "c_int" => Some(4),
            "i64" | "u64" | "f64" => Some(8),
            "isize" | "usize" => Some(p),
            _ => None,
        };
        if let Some(n) = prim {
            return Some((n, n));
        }
        if ty.starts_with("ptr<") || ty.starts_with("extern") {
            return Some((p, p));
        }
        if let Some(inner) = ty.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
            let (elem, n) = inner.rsplit_once(';')?;
            let n: u64 = n.trim().parse().ok()?;
            let (es, ea) = self.size_align(elem.trim())?;
            return Some((es * n, ea));
        }
        self.layouts.get(ty).map(|l| (l.size, l.align))
    }

    /// A struct with bit-fields (#75): its fields at clang's offsets for the target, each run of
    /// bit-fields as storage (`__bitsN`, bytes or the declared unit's integers), and accessors;
    /// `None` unless the result has exactly clang's size and alignment.
    fn bit_fields(
        &mut self,
        name: &str,
        decls: &[&Value],
        known: &BTreeSet<String>,
    ) -> Option<Vec<(String, String)>> {
        let lay = self.layouts.get(name)?.clone();
        if lay.fields.len() != decls.len() {
            return None;
        }
        let mut out: Vec<(String, String)> = Vec::new();
        let mut methods = String::new();
        let mut pos: u64 = 0;
        let mut align: u64 = 1;
        let mut pads = 0;
        let mut runs = 0;
        let align_up = |x: u64, a: u64| x.div_ceil(a) * a;
        let mut i = 0;
        while i < lay.fields.len() {
            let f = &lay.fields[i];
            if !f.bitfield {
                let ty = self.field_type(&c_type(decls[i]), known)?;
                let (sz, al) = self.size_align(&ty)?;
                if f.offset % al != 0 || f.offset < pos {
                    return None;
                }
                if align_up(pos, al) != f.offset {
                    out.push((format!("__pad{pads}"), format!("[u8; {}]", f.offset - pos)));
                    pads += 1;
                }
                out.push((pikoc_field(decls[i]["name"].as_str()?), ty));
                pos = f.offset + sz;
                align = align.max(al);
                i += 1;
                continue;
            }
            // A run of bit-fields whose bytes touch.
            let start = f.offset;
            let mut end = start;
            let mut members: Vec<usize> = Vec::new();
            let mut j = i;
            while j < lay.fields.len() && lay.fields[j].bitfield {
                let g = &lay.fields[j];
                let Some((_, hi)) = g.bits else {
                    // (A zero-width bit-field ends the run.)
                    j += 1;
                    break;
                };
                if !members.is_empty() && g.offset > end {
                    break;
                }
                end = end.max(g.offset + hi / 8 + 1);
                members.push(j);
                j += 1;
            }
            if members.is_empty() {
                i = j;
                continue;
            }
            if start < pos {
                return None;
            }
            // The storage: the declared unit's integers when they fit before the next field.
            let unit = {
                let t = clean(&c_type(decls[members[0]]));
                let mapped = self.field_type(&t, known).unwrap_or_else(|| "u8".into());
                self.size_align(&mapped).map(|(s, _)| s).unwrap_or(1)
            };
            let next = lay.fields.get(j).map(|g| g.offset).unwrap_or(lay.size);
            let widened = align_up(end, unit);
            let (elem, count, esize) = if start % unit == 0 && widened <= next && unit > 1 {
                (format!("u{}", unit * 8), (widened - start) / unit, unit)
            } else {
                ("u8".to_string(), end - start, 1)
            };
            let span_end = start + count * esize;
            if align_up(pos, esize) != start {
                out.push((format!("__pad{pads}"), format!("[u8; {}]", start - pos)));
                pads += 1;
            }
            let storage = format!("__bits{runs}");
            runs += 1;
            out.push((storage.clone(), format!("[{elem}; {count}]")));
            for &m in &members {
                let g = &lay.fields[m];
                let Some(fname) = decls[m]["name"].as_str().filter(|n| !n.is_empty()) else {
                    continue;
                };
                let (lo, hi) = g.bits?;
                let bit = (g.offset - start) * 8 + lo;
                let width = hi - lo + 1;
                // (Wider ones don't fit pikoc's `int` arithmetic here.)
                if width >= 63 || bit + width > 62 + esize * 8 {
                    return None;
                }
                let signed = {
                    let t = clean(&c_type(decls[m]));
                    !t.contains("unsigned") && !t.contains("_Bool") && t != "bool"
                };
                let _ = write!(
                    methods,
                    "{}",
                    bit_accessors(
                        &pikoc_field(fname),
                        &storage,
                        esize,
                        count,
                        bit,
                        width,
                        signed
                    )
                );
            }
            pos = span_end;
            align = align.max(esize);
            i = j;
        }
        if align_up(pos, align) != lay.size && pos <= lay.size {
            out.push((format!("__pad{pads}"), format!("[u8; {}]", lay.size - pos)));
            pos = lay.size;
        }
        if align != lay.align || align_up(pos, align) != lay.size {
            return None;
        }
        self.methods.insert(name.to_string(), methods);
        Some(out)
    }

    /// `(params): R` for a function, if its signature maps.
    fn function(&self, d: &Value) -> Option<String> {
        let ft = d["type"]["qualType"].as_str()?;
        // A C variadic function ends with `...` (spec §12.1); a variadic function pointer
        // among the parameters doesn't map.
        let variadic = d["variadic"] == true;
        if !variadic && ft.contains("...") {
            return None;
        }
        let known: BTreeSet<String> = self.structs.keys().cloned().collect();
        let ret_c = ft.split('(').next()?.trim().to_string();
        let ret = match self.map(&ret_c, false, &known) {
            CTy::Void => "void".to_string(),
            CTy::Ty(s) => s,
            CTy::ConstStr => "ptr<u8>".into(),
            // (By value through a C shim, decision 330; #75.)
            CTy::Struct(s) if known.contains(&s) => s,
            CTy::Struct(_) => return None,
        };
        let mut params = Vec::new();
        let empty = Vec::new();
        for (i, p) in d["inner"]
            .as_array()
            .unwrap_or(&empty)
            .iter()
            .filter(|p| p["kind"] == "ParmVarDecl")
            .enumerate()
        {
            let t = c_type(p);
            let ty = match self.map(&t, true, &known) {
                CTy::Ty(s) => s,
                CTy::ConstStr => "string".into(),
                CTy::Struct(s) if known.contains(&s) => s,
                _ => return None,
            };
            let name = p["name"]
                .as_str()
                .map(pikoc_field)
                .unwrap_or_else(|| format!("a{i}"));
            params.push(format!("{name}: {ty}"));
        }
        if variadic {
            params.push("...".into());
        }
        Some(format!("({}): {ret}", params.join(", ")))
    }

    /// A C type (as clang spells it, typedefs seen through) in pikoc.
    fn map(&self, t: &str, param: bool, known: &BTreeSet<String>) -> CTy {
        let raw = t.trim();
        let fp = strip_quals(raw);
        // Function pointers: `R (*)(A, B)`.
        if let Some(at) = fp.find("(*)") {
            let t = fp.clone();
            let ret = t[..at].trim();
            let rest = t[at + 3..].trim();
            let inner = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')'));
            let Some(inner) = inner else {
                return CTy::Ty("ptr<void>".into());
            };
            if inner.contains("...") {
                return CTy::Ty("ptr<void>".into());
            }
            let mut ps = Vec::new();
            if inner.trim() != "void" && !inner.trim().is_empty() {
                for (i, p) in split_top(inner).iter().enumerate() {
                    match self.map(p, false, known) {
                        CTy::Ty(s) => ps.push(format!("a{i}: {s}")),
                        CTy::ConstStr => ps.push(format!("a{i}: ptr<u8>")),
                        _ => return CTy::Ty("ptr<void>".into()),
                    }
                }
            }
            let r = match self.map(ret, false, known) {
                CTy::Void => "void".to_string(),
                CTy::Ty(s) => s,
                CTy::ConstStr => "ptr<u8>".into(),
                CTy::Struct(_) => return CTy::Ty("ptr<void>".into()),
            };
            return CTy::Ty(format!("extern \"C\" ({}) => {r}", ps.join(", ")));
        }
        let t = clean(raw);
        if t == "void" {
            return CTy::Void;
        }
        // Arrays as parameters are pointers.
        if t.ends_with(']') {
            let elem = t
                .find('[')
                .zip(t.find(']'))
                .and_then(|(o, c)| self.field_type(&format!("{}{}", &t[..o], &t[c + 1..]), known));
            return CTy::Ty(format!("ptr<{}>", elem.as_deref().unwrap_or("void")));
        }
        if let Some(inner) = t.strip_suffix('*') {
            // (Qualifiers after the last `*` belong to the pointer: `const char *restrict`.)
            let inner_raw = raw.rfind('*').map_or(raw, |i| &raw[..i]);
            let inner = inner.trim();
            if param && inner == "char" && inner_raw.contains("const") && !inner_raw.contains('*') {
                return CTy::ConstStr;
            }
            // C strings are bytes (`string.fromC` takes `ptr<u8>`).
            if inner == "char" {
                return CTy::Ty("ptr<u8>".into());
            }
            return match self.map(inner, false, known) {
                CTy::Ty(s) if !s.starts_with("extern") => CTy::Ty(format!("ptr<{s}>")),
                CTy::Struct(s) if known.contains(&s) => CTy::Ty(format!("ptr<{s}>")),
                CTy::ConstStr => CTy::Ty("ptr<ptr<u8>>".into()),
                _ => CTy::Ty("ptr<void>".into()),
            };
        }
        if let Some(s) = t.strip_prefix("struct ") {
            let tag = s.trim();
            return CTy::Struct(
                self.tag_alias
                    .get(tag)
                    .cloned()
                    .unwrap_or_else(|| tag.to_string()),
            );
        }
        if t.starts_with("enum ") {
            return CTy::Ty("c_int".into());
        }
        if t.starts_with("union ") {
            return CTy::Struct(String::new());
        }
        let prim = match t.as_str() {
            "char" | "signed char" => "i8",
            "unsigned char" => "u8",
            "short" | "short int" | "signed short" => "i16",
            "unsigned short" | "unsigned short int" => "u16",
            "int" | "signed" | "signed int" => "i32",
            "unsigned int" | "unsigned" => "u32",
            "long" | "long int" | "signed long" => "isize",
            "unsigned long" | "unsigned long int" => "usize",
            "long long" | "long long int" | "signed long long" => "i64",
            // (clang's own typedefs for `size_t`'s and `ptrdiff_t`'s types.)
            "__size_t" => "usize",
            "__ptrdiff_t" => "isize",
            "unsigned long long" | "unsigned long long int" => "u64",
            "float" => "f32",
            "double" => "f64",
            "_Bool" | "bool" => "bool",
            _ => {
                // A typedef clang didn't see through (in function types).
                if let Some(under) = self.typedefs.get(&t)
                    && under != &t
                {
                    return self.map(&under.clone(), param, known);
                }
                if known.contains(&t) {
                    return CTy::Struct(t);
                }
                return CTy::Struct(String::new());
            }
        };
        CTy::Ty(prim.into())
    }

    /// `export const` per enumerator (`c_int`; values count on from the previous one).
    fn enumerators(&mut self, d: &Value, out: &mut String) {
        let mut next: i64 = 0;
        for e in d["inner"].as_array().into_iter().flatten() {
            if e["kind"] != "EnumConstantDecl" {
                continue;
            }
            let Some(name) = e["name"].as_str() else {
                continue;
            };
            let value = e["inner"]
                .as_array()
                .and_then(|i| i.iter().find_map(|c| c["value"].as_str()))
                .and_then(|v| v.parse::<i64>().ok())
                .unwrap_or(next);
            next = value.wrapping_add(1);
            if !ok_name(name) || !self.used.insert(name.to_string()) {
                continue;
            }
            let _ = writeln!(out, "export const {name}: c_int = {value}");
        }
    }

    /// Constants for object-like macros whose value is a number or string literal.
    fn macros(&mut self, defs: &str) -> String {
        let mut out = String::new();
        for line in defs.lines() {
            let Some(rest) = line.strip_prefix("#define ") else {
                continue;
            };
            let (name, value) = match rest.split_once(' ') {
                Some((n, v)) => (n, v.trim()),
                None => continue,
            };
            if let Some(open) = name.find('(') {
                // `MAX(a, b)`: the parameters run to the first `)` (#75).
                let whole = rest;
                let Some(close) = whole.find(')') else {
                    continue;
                };
                let fname = &whole[..open];
                let params = &whole[open + 1..close];
                let body = whole[close + 1..].trim();
                if !ok_name(fname) || self.used.contains(fname) {
                    continue;
                }
                if let Some(f) = macro_function(fname, params, body) {
                    self.used.insert(fname.to_string());
                    out.push_str(&f);
                }
                continue;
            }
            if !ok_name(name) || self.used.contains(name) {
                continue;
            }
            let Some((ty, lit)) = literal(value) else {
                continue;
            };
            self.used.insert(name.to_string());
            let _ = writeln!(out, "export const {name}: {ty} = {lit}");
        }
        out
    }
}

/// `int[2][3]`: the length, 2, and the type of its elements, `int[3]` (`None` for pointers to
/// arrays and such, and without a length).
fn peel_array(t: &str) -> Option<(u64, String)> {
    let (open, close) = (t.find('[')?, t.find(']')?);
    if t.contains('(') {
        return None;
    }
    let n = t.get(open + 1..close)?.trim().parse().ok()?;
    Some((n, format!("{}{}", t[..open].trim_end(), &t[close + 1..])))
}

/// A clang type with qualifiers dropped (`const`, `volatile`, `restrict`, nullability) and
/// whitespace collapsed.
fn strip_quals(t: &str) -> String {
    const QUALS: &[&str] = &[
        "const",
        "volatile",
        "restrict",
        "__restrict",
        "_Nonnull",
        "_Nullable",
        "_Null_unspecified",
    ];
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if !word.is_empty() && !QUALS.contains(&word.as_str()) {
            out.push_str(word);
        }
        word.clear();
    };
    for c in t.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// [`strip_quals`], with pointer stars spaced uniformly (`char **` → `char * *`).
fn clean(t: &str) -> String {
    let mut out = String::new();
    let mut prev_alnum = false;
    for c in strip_quals(t).chars() {
        if c == '*' {
            out.push_str(" *");
            prev_alnum = false;
        } else if c == ' ' {
            if prev_alnum {
                out.push(' ');
            }
            prev_alnum = false;
        } else {
            out.push(c);
            prev_alnum = c.is_ascii_alphanumeric() || c == '_';
        }
    }
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A declaration's type as clang desugars it (typedefs seen through).
fn c_type(d: &Value) -> String {
    let t = &d["type"];
    t["desugaredQualType"]
        .as_str()
        .or_else(|| t["qualType"].as_str())
        .unwrap_or("void")
        .to_string()
}

/// Comma-separated parts at the top level (not inside parentheses).
fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// Methods reading and writing a bit-field (#75): `width` bits from bit `bit` of `storage`
/// (`count` little-endian integers of `esize` bytes), sign-extended when `signed`.
fn bit_accessors(
    name: &str,
    storage: &str,
    esize: u64,
    count: u64,
    bit: u64,
    width: u64,
    signed: bool,
) -> String {
    let ebits = esize * 8;
    // The elements the field touches.
    let first = bit / ebits;
    let last = (bit + width - 1) / ebits;
    let mask: u128 = (1u128 << width) - 1;
    let mut get = String::from("    let v = 0\n");
    for e in first..=last.min(count - 1) {
        let shift = e * ebits;
        let _ = writeln!(get, "    v = v | ((this.{storage}[{e}] as int) << {shift})");
    }
    let _ = writeln!(get, "    v = (v >> {bit}) & {mask}");
    if signed {
        let _ = writeln!(
            get,
            "    if (v >= {}) v -= {}",
            1u128 << (width - 1),
            1u128 << width
        );
    }
    let setter = {
        let mut cap = name.to_string();
        if let Some(c) = cap.get(0..1) {
            cap.replace_range(0..1, &c.to_ascii_uppercase());
        }
        format!("set{cap}")
    };
    let mut set = String::new();
    let _ = writeln!(set, "    const bits = (value & {mask}) << {bit}");
    let _ = writeln!(set, "    const keep = ~({mask} << {bit})");
    for e in first..=last.min(count - 1) {
        let shift = e * ebits;
        let emask: u128 = (1u128 << ebits) - 1;
        let _ = writeln!(
            set,
            "    this.{storage}[{e}] = ((((this.{storage}[{e}] as int) << {shift}) & keep | bits) >> {shift} & {emask}) as u{ebits}"
        );
    }
    format!(
        "\n  /// The `{name}` bit-field ({width} bits).\n  {name}(): int {{\n{get}    return v\n  }}\n\n  /// Sets the `{name}` bit-field (its low {width} bits).\n  {setter}(value: int): void {{\n{set}  }}\n"
    )
}

/// A function for a function-like macro whose body is integer arithmetic over its parameters
/// and literals (#75): `+ - * / % << >> & | ^ ~` and parentheses. Anything else (calls, casts,
/// comparisons, `?:`, strings, other names) and it's left out.
fn macro_function(name: &str, params: &str, body: &str) -> Option<String> {
    let ps: Vec<String> = params
        .split(',')
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    if ps.iter().any(|p| !ok_name(p) || p == "...") || body.is_empty() {
        return None;
    }
    let mut out = String::new();
    let b = body.as_bytes();
    let mut i = 0;
    let mut any_param = false;
    while i < b.len() {
        let c = b[i] as char;
        if c.is_ascii_whitespace() {
            out.push(' ');
            i += 1;
        } else if c.is_ascii_alphabetic() || c == '_' {
            let st = i;
            while i < b.len() && ((b[i] as char).is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let w = &body[st..i];
            if !ps.iter().any(|p| p == w) {
                return None;
            }
            any_param = true;
            out.push_str(&pikoc_field(w));
        } else if c.is_ascii_digit() {
            let st = i;
            while i < b.len() && ((b[i] as char).is_ascii_alphanumeric()) {
                i += 1;
            }
            let (ty, lit) = literal(&body[st..i])?;
            if ty.starts_with('f') {
                return None;
            }
            out.push_str(&lit);
        } else if "+-*/%&|^~()".contains(c) {
            out.push(c);
            i += 1;
        } else if (c == '<' || c == '>') && i + 1 < b.len() && b[i + 1] as char == c {
            out.push(c);
            out.push(c);
            i += 2;
        } else {
            return None;
        }
    }
    if !any_param {
        return None;
    }
    let sig: Vec<String> = ps
        .iter()
        .map(|p| format!("{}: int", pikoc_field(p)))
        .collect();
    Some(format!(
        "/// The C macro `{name}({})`.\nexport function {name}({}): int {{\n  return {}\n}}\n",
        ps.join(", "),
        sig.join(", "),
        out.split_whitespace().collect::<Vec<_>>().join(" ")
    ))
}

/// The text of a C string literal (`None` for several of them, `"a" "b"`, and for bytes that
/// aren't ASCII).
fn unescape(body: &str) -> Option<String> {
    let mut out = String::new();
    let mut it = body.chars().peekable();
    while let Some(c) = it.next() {
        if c == '"' {
            return None;
        }
        if c != '\\' {
            out.push(c);
            continue;
        }
        let code = match it.next()? {
            'n' => 10,
            't' => 9,
            'r' => 13,
            'a' => 7,
            'b' => 8,
            'f' => 12,
            'v' => 11,
            'e' => 27,
            c @ ('\\' | '"' | '\'' | '?') => c as u32,
            c @ '0'..='7' => {
                let mut n = c.to_digit(8)?;
                for _ in 0..2 {
                    let Some(d) = it.peek().and_then(|c| c.to_digit(8)) else {
                        break;
                    };
                    n = n * 8 + d;
                    it.next();
                }
                n
            }
            'x' => {
                let mut n = it.next()?.to_digit(16)?;
                while let Some(d) = it.peek().and_then(|c| c.to_digit(16)) {
                    n = n.checked_mul(16)? + d;
                    it.next();
                }
                n
            }
            _ => return None,
        };
        out.push(char::from_u32(code).filter(char::is_ascii)?);
    }
    Some(out)
}

/// `text` as a pikoc string literal.
fn string_literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out.push_str("\\n"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A macro's value as a pikoc literal and its type.
fn literal(v: &str) -> Option<(String, String)> {
    let mut v = v.trim();
    while let Some(inner) = v.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
        v = inner.trim();
    }
    if let Some(body) = v.strip_prefix('"').and_then(|b| b.strip_suffix('"')) {
        return Some(("string".into(), string_literal(&unescape(body)?)));
    }
    let (neg, digits) = match v.strip_prefix('-') {
        Some(d) => (true, d.trim()),
        None => (false, v),
    };
    if digits.is_empty() || !digits.as_bytes()[0].is_ascii_digit() {
        return None;
    }
    let lower = digits.to_ascii_lowercase();
    let is_hex = lower.starts_with("0x");
    let is_float = !is_hex && (lower.contains('.') || lower.contains('e'));
    if is_float {
        let body = lower.trim_end_matches(['f', 'l']);
        let x: f64 = body.parse().ok()?;
        let ty = if lower.ends_with('f') { "f32" } else { "f64" };
        let x = if neg { -x } else { x };
        let mut s = format!("{x:?}");
        if !s.contains('.') && !s.contains('e') && !s.contains("inf") && !s.contains("NaN") {
            s.push_str(".0");
        }
        return Some((ty.into(), s));
    }
    let unsigned = lower.contains('u');
    let body = lower.trim_end_matches(['u', 'l']);
    let n: u64 = if let Some(h) = body.strip_prefix("0x") {
        u64::from_str_radix(h, 16).ok()?
    } else if body.len() > 1 && body.starts_with('0') {
        u64::from_str_radix(&body[1..], 8).ok()?
    } else {
        body.parse().ok()?
    };
    let ty = if neg {
        if n <= i32::MAX as u64 + 1 {
            "i32"
        } else {
            "i64"
        }
    } else if unsigned {
        if n <= u32::MAX as u64 { "u32" } else { "u64" }
    } else if n <= i32::MAX as u64 {
        "i32"
    } else if n <= u32::MAX as u64 && is_hex {
        "u32"
    } else if n <= i64::MAX as u64 {
        "i64"
    } else {
        "u64"
    };
    let lit = if neg { format!("-{n}") } else { n.to_string() };
    Some((ty.into(), lit))
}

const PIKOC_KEYWORDS: &[&str] = &[
    "abstract",
    "as",
    "async",
    "await",
    "break",
    "case",
    "catch",
    "class",
    "comptime",
    "const",
    "continue",
    "decorator",
    "default",
    "distinct",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "extern",
    "false",
    "final",
    "finally",
    "for",
    "function",
    "get",
    "if",
    "immutable",
    "implements",
    "import",
    "in",
    "instanceof",
    "interface",
    "is",
    "let",
    "loop",
    "match",
    "new",
    "null",
    "operator",
    "override",
    "private",
    "protected",
    "public",
    "readonly",
    "return",
    "set",
    "static",
    "struct",
    "super",
    "switch",
    "tailcall",
    "this",
    "throw",
    "throws",
    "true",
    "try",
    "typeof",
    "unsafe",
    "using",
    "virtual",
    "where",
    "while",
    "yield",
    "isize",
    "usize",
    "ptr",
    "string",
    "int",
    "number",
    "bool",
    "char",
    "void",
    "never",
    "type",
    "of",
];

/// A name the module can declare as it is (C's reserved `_X`/`__x` names and pikoc's keywords
/// are left out).
fn ok_name(n: &str) -> bool {
    !n.is_empty()
        && !n.starts_with('_')
        && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !PIKOC_KEYWORDS.contains(&n)
}

/// A field or parameter name (keywords get a `_`).
fn pikoc_field(n: &str) -> String {
    if PIKOC_KEYWORDS.contains(&n) || n.starts_with("__") {
        format!("{n}_")
    } else {
        n.to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literals() {
        assert_eq!(literal("0x00000020u"), Some(("u32".into(), "32".into())));
        assert_eq!(literal("(-1)"), Some(("i32".into(), "-1".into())));
        assert_eq!(
            literal("3.14159265358979323846"),
            Some(("f64".into(), "3.141592653589793".into()))
        );
        assert_eq!(literal("1.5f"), Some(("f32".into(), "1.5".into())));
        assert_eq!(literal("010"), Some(("i32".into(), "8".into())));
        assert_eq!(
            literal("\"1.3.1\""),
            Some(("string".into(), "\"1.3.1\"".into()))
        );
        // C's escapes, which aren't all pikoc's.
        let s = |v: &str| literal(v).map(|(_, l)| l);
        assert_eq!(
            s(r#""a\n\033[0m\x41\"\\\?\0""#).as_deref(),
            Some(r#""a\n\u{1b}[0mA\"\\?\u{0}""#)
        );
        assert_eq!(s(r#""a" "b""#), None);
        assert_eq!(s(r#""\xff""#), None);
        assert_eq!(literal("FOO"), None);
        assert_eq!(literal("(1 << 3)"), None);
    }

    #[test]
    fn types() {
        let g = Gen::default();
        let k = BTreeSet::from(["Rect".to_string()]);
        let m = |t: &str, p: bool| g.map(t, p, &k);
        assert_eq!(m("const char *", true), CTy::ConstStr);
        assert_eq!(m("char *", true), CTy::Ty("ptr<u8>".into()));
        assert_eq!(m("const char *", false), CTy::Ty("ptr<u8>".into()));
        assert_eq!(m("const char *restrict", true), CTy::ConstStr);
        assert_eq!(m("char *const", true), CTy::Ty("ptr<u8>".into()));
        assert_eq!(m("unsigned long", false), CTy::Ty("usize".into()));
        assert_eq!(m("struct Rect *", false), CTy::Ty("ptr<Rect>".into()));
        assert_eq!(m("struct Opaque *", false), CTy::Ty("ptr<void>".into()));
        assert_eq!(m("const void *", false), CTy::Ty("ptr<void>".into()));
        assert_eq!(
            m("int (*)(const void *, const void *)", false),
            CTy::Ty("extern \"C\" (a0: ptr<void>, a1: ptr<void>) => i32".into())
        );
        assert_eq!(m("struct Rect", false), CTy::Struct("Rect".into()));
    }
}
