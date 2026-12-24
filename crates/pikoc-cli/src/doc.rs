//! `pikoc doc` (spec §14.1, PLAN P10.9b): HTML API docs from doc comments (`/** … */`, `///`).
//!
//! A page per module: its exported declarations (for the core library, its public globals),
//! each with its signature as written (the source up to its body) and its doc comment rendered
//! from Markdown, then the public members of types. The core library's methods of built-in
//! types (`__Array_map(xs, f)`) are pages of their own (`Array`, with `map(f)`). Type names in
//! signatures link to their declarations. `pikoc doc --std` documents the standard and core
//! libraries; `pikoc doc` the current project's package (its `index.pi`). A doc comment's
//! `@example`s (decision 348) are shown after its description; `--json` writes the whole
//! reference as data instead (the website's reference page is made from it).

use pikoc_diag::FileId;
use pikoc_syntax::ast::{self, DeclKind, MemberKind, StmtKind, Visibility};
use pikoc_syntax::docs::{Example, doc_comment, split_examples};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// One documented declaration (or member).
#[derive(Clone)]
struct Item {
    /// What it's called on the page (its anchor too).
    name: String,
    kind: &'static str,
    signature: String,
    docs: String,
    members: Vec<Item>,
    /// Where it's declared: the file (relative to the standard library, for it) and the line
    /// (1-based; `0` for what the compiler implements).
    file: String,
    line: u32,
}

/// A page: a module (`std/path`), the core library, or a built-in type's methods.
struct Page {
    title: String,
    file: String,
    /// The module's header comment (the `//` lines it starts with), as Markdown.
    about: String,
    items: Vec<Item>,
}

pub fn run(std: bool, out: Option<&Path>, json: Option<&Path>) -> ExitCode {
    let pages = if std {
        std_pages()
    } else {
        match project_pages() {
            Ok(p) => p,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    };
    if let Some(file) = json {
        let n: usize = pages.iter().map(|p| p.items.len()).sum();
        let text = serde_json::to_string_pretty(&reference_json(&pages)).unwrap_or_default();
        return match std::fs::write(file, text + "\n") {
            Ok(()) => {
                println!(
                    "documented {n} declarations in {} pages: {}",
                    pages.len(),
                    file.display()
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("error: cannot write {}: {e}", file.display());
                ExitCode::FAILURE
            }
        };
    }
    let out = out
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("target/doc"));
    match write_site(
        &out,
        &pages,
        if std {
            "The pikoc standard library"
        } else {
            "API"
        },
    ) {
        Ok(()) => {
            let n: usize = pages.iter().map(|p| p.items.len()).sum();
            println!(
                "documented {n} declarations in {} pages: {}",
                pages.len(),
                out.join("index.html").display()
            );
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: cannot write {}: {e}", out.display());
            ExitCode::FAILURE
        }
    }
}

/// The standard library's modules (`std/…`, their exports) and the core library (its public
/// globals, and the built-in types' methods).
fn std_pages() -> Vec<Page> {
    let dir = pikoc_driver::stdlib_dir();
    // The core library first: std modules re-export its internal declarations under public
    // names (`export { __ClassDecl as ClassDecl }`).
    let mut core_files: Vec<PathBuf> = std::fs::read_dir(dir.join("core"))
        .map(|r| r.filter_map(|e| Some(e.ok()?.path())).collect())
        .unwrap_or_default();
    core_files.retain(|p| p.extension().is_some_and(|e| e == "pi"));
    core_files.sort();
    let core_items: Vec<Item> = core_files
        .iter()
        .flat_map(|f| module_items(f, Exports::Core, &BTreeMap::new(), &mut BTreeMap::new()))
        .collect();
    let core_by_name: BTreeMap<String, Item> = core_items
        .iter()
        .map(|i| (i.name.clone(), i.clone()))
        .collect();
    let mut renames = BTreeMap::new();
    let mut pages = Vec::new();
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .map(|r| r.filter_map(|e| Some(e.ok()?.path())).collect())
        .unwrap_or_default();
    files.retain(|p| p.extension().is_some_and(|e| e == "pi"));
    files.sort();
    for f in files {
        let stem = f
            .file_stem()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string();
        let mut items = module_items(&f, Exports::Exported, &core_by_name, &mut renames);
        // (`__` names a module exports are for generated code: `std/js`'s `__jsCallback`.)
        items.retain(|i| !i.name.starts_with("__"));
        // (`std/greeting` is there for the toolchain's own tests.)
        if !items.is_empty() && stem != "greeting" {
            pages.push(Page {
                title: format!("std/{stem}"),
                file: format!("std-{stem}.html"),
                about: module_header(&f),
                items,
            });
        }
    }
    // The core library: its globals, and the methods of built-in types.
    let mut core = Vec::new();
    let mut methods: BTreeMap<String, Vec<Item>> = BTreeMap::new();
    for item in core_items {
        match builtin_method(&item) {
            Some((ty, m)) => methods.entry(ty).or_default().push(m),
            None if !item.name.starts_with("__") => core.push(item),
            None => {}
        }
    }
    // The members of `Array` and `String` the compiler implements (`push`, `length`, …).
    for (on, name, sig, docs) in pikoc_sema::hir::BUILTIN_MEMBER_DOCS {
        let Some(page) = methods.get_mut(*on) else {
            continue;
        };
        // (`(method) Array.push(…)` → `push(…)`, `(property) length: i64` → `length: i64`.)
        let (kind, sig) = match sig.strip_prefix("(property) ") {
            Some(s) => ("property", s.to_string()),
            None => {
                let s = sig.strip_prefix("(method) ").unwrap_or(sig);
                (
                    "method",
                    s.split_once('.').map_or(s, |(_, m)| m).to_string(),
                )
            }
        };
        page.push(Item {
            name: name.to_string(),
            kind,
            signature: sig,
            docs: docs.to_string(),
            members: Vec::new(),
            file: String::new(),
            line: 0,
        });
    }
    // The functions the compiler implements (`println`, …).
    for (name, sig, docs) in pikoc_sema::hir::BUILTIN_DOCS {
        core.push(Item {
            name: name.to_string(),
            kind: "function",
            signature: sig.to_string(),
            docs: docs.to_string(),
            members: Vec::new(),
            file: String::new(),
            line: 0,
        });
    }
    core.sort_by(|a, b| a.name.cmp(&b.name));
    pages.insert(
        0,
        Page {
            title: "core".into(),
            file: "core.html".into(),
            about: "The core library: what every module has without an import.".into(),
            items: core,
        },
    );
    for (ty, mut items) in methods {
        items.sort_by(|a, b| a.name.cmp(&b.name));
        pages.insert(
            1,
            Page {
                title: ty.clone(),
                file: format!("type-{ty}.html"),
                about: format!("The methods and properties of the built-in `{ty}` type."),
                items,
            },
        );
    }
    // Internal names in signatures as their modules export them (`__ClassDecl` → `ClassDecl`).
    for p in &mut pages {
        for i in &mut p.items {
            rename_in(i, &renames);
        }
    }
    pages
}

fn rename_in(item: &mut Item, renames: &BTreeMap<String, String>) {
    item.signature = rename_words(&item.signature, renames);
    for m in &mut item.members {
        rename_in(m, renames);
    }
}

/// `s` with each whole word that `renames` names replaced.
fn rename_words(s: &str, renames: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in s.chars().chain(std::iter::once('\0')) {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        out.push_str(renames.get(&word).unwrap_or(&word));
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

/// The current project's package: its `index.pi`.
fn project_pages() -> Result<Vec<Page>, String> {
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let m =
        match pikoc_driver::packages::package_of(&cwd) {
            Some(Ok(m)) => m,
            Some(Err(e)) => return Err(format!("project.json is invalid: {}", e.join("; "))),
            None => return Err(
                "no project.json here or above (`pikoc doc --std` documents the standard library)"
                    .into(),
            ),
        };
    let index = m.dir.join("index.pi");
    if !index.is_file() {
        return Err(format!(
            "{} has no index.pi: a package's API is its index.pi",
            m.dir.display()
        ));
    }
    Ok(vec![Page {
        title: m.label(),
        file: "index-api.html".into(),
        about: module_header(&index),
        items: module_items(
            &index,
            Exports::Exported,
            &BTreeMap::new(),
            &mut BTreeMap::new(),
        ),
    }])
}

#[derive(Clone, Copy, PartialEq)]
enum Exports {
    /// A module's `export`ed declarations.
    Exported,
    /// The core library's top-level declarations (its globals; `__` names are internal).
    Core,
}

/// The documented declarations of a file: its `export`ed ones, those an export list names
/// (`export { a, __b as b }`: declared in the file or, for std modules, in the core library
/// `core`; each renaming is added to `renames`), and what it re-exports from its own modules
/// (`export { a } from "./x"`, `export * from "./x"`, followed recursively, #107).
fn module_items(
    path: &Path,
    which: Exports,
    core: &BTreeMap<String, Item>,
    renames: &mut BTreeMap<String, String>,
) -> Vec<Item> {
    module_items_seen(path, which, core, renames, &mut HashMap::new())
}

/// The module a relative re-export names (`./x` is `x.pi` or `x/index.pi` next to `from`);
/// None for a package or std import.
fn reexported_module(from: &Path, spec: &str) -> Option<PathBuf> {
    if !(spec.starts_with("./") || spec.starts_with("../")) {
        return None;
    }
    let base = from.parent()?.join(spec);
    let file = base.with_extension("pi");
    if file.is_file() {
        return Some(file);
    }
    let index = base.join("index.pi");
    index.is_file().then_some(index)
}

/// `module_items`, with each module's items remembered (`None` while it's being read, which
/// breaks re-export cycles).
fn module_items_seen(
    path: &Path,
    which: Exports,
    core: &BTreeMap<String, Item>,
    renames: &mut BTreeMap<String, String>,
    seen: &mut HashMap<PathBuf, Option<Vec<Item>>>,
) -> Vec<Item> {
    let key = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    match seen.get(&key) {
        Some(Some(items)) => return items.clone(),
        Some(None) => return Vec::new(),
        None => {}
    }
    seen.insert(key.clone(), None);
    let items = read_module_items(path, which, core, renames, seen);
    seen.insert(key, Some(items.clone()));
    items
}

fn read_module_items(
    path: &Path,
    which: Exports,
    core: &BTreeMap<String, Item>,
    renames: &mut BTreeMap<String, String>,
    seen: &mut HashMap<PathBuf, Option<Vec<Item>>>,
) -> Vec<Item> {
    let Ok(text) = std::fs::read_to_string(path) else {
        return Vec::new();
    };
    let (module, _) = pikoc_syntax::parse_module(FileId(0), &text);
    let mut out = Vec::new();
    let mut local = BTreeMap::new();
    let mut lists = Vec::new();
    for s in &module.stmts {
        let StmtKind::Decl(d) = &s.kind else {
            continue;
        };
        if let DeclKind::ExportList { names, from: None } = &d.kind {
            lists.extend(names.iter().cloned());
            continue;
        }
        if let DeclKind::ExportList {
            names,
            from: Some(spec),
        } = &d.kind
        {
            if let Some(module) = reexported_module(path, spec) {
                let theirs = module_items_seen(&module, Exports::Exported, core, renames, seen);
                for n in names {
                    if let Some(mut item) = theirs.iter().find(|i| i.name == n.name.name).cloned() {
                        if let Some(alias) = &n.alias {
                            item.name = alias.name.clone();
                        }
                        out.push(item);
                    }
                }
            }
            continue;
        }
        if let DeclKind::ExportAll { from: spec } = &d.kind {
            if let Some(module) = reexported_module(path, spec) {
                out.extend(module_items_seen(
                    &module,
                    Exports::Exported,
                    core,
                    renames,
                    seen,
                ));
            }
            continue;
        }
        let Some(mut item) = decl_item(&text, d) else {
            continue;
        };
        set_file(&mut item, &source_name(path));
        if which == Exports::Core || d.exported {
            out.push(item);
        } else {
            local.insert(item.name.clone(), item);
        }
    }
    for n in lists {
        let Some(mut item) = local
            .get(&n.name.name)
            .or_else(|| core.get(&n.name.name))
            .cloned()
        else {
            continue;
        };
        if let Some(alias) = &n.alias {
            renames.insert(item.name.clone(), alias.name.clone());
            item.name = alias.name.clone();
        }
        out.push(item);
    }
    out
}

/// The 1-based line of byte `offset`.
fn line_at(text: &str, offset: u32) -> u32 {
    pikoc_syntax::docs::line_of(text, offset) as u32 + 1
}

/// How a source file is named in the reference: relative to the standard library (`core/map.pi`),
/// else its file name.
fn source_name(path: &Path) -> String {
    let std = pikoc_driver::stdlib_dir();
    let std = std.canonicalize().unwrap_or(std);
    let p = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    match p.strip_prefix(&std) {
        Ok(rel) => rel.to_string_lossy().replace('\\', "/"),
        Err(_) => p
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default(),
    }
}

fn set_file(item: &mut Item, file: &str) {
    item.file = file.to_string();
    for m in &mut item.members {
        set_file(m, file);
    }
}

fn slice(text: &str, start: u32, end: u32) -> &str {
    text.get(start as usize..end as usize).unwrap_or("")
}

/// A signature from the source: up to where the body starts, `export` dropped, one line.
fn signature(text: &str, start: u32, body: Option<u32>, end: u32) -> String {
    let s = slice(text, start, body.unwrap_or(end));
    let s = s.trim().trim_end_matches('{').trim();
    let s = s.strip_prefix("export ").unwrap_or(s);
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn fn_body_start(f: &ast::FnDecl) -> Option<u32> {
    match &f.body {
        Some(ast::FnBody::Block(b)) => Some(b.span.start),
        Some(ast::FnBody::Expr(e)) => Some(e.span.start),
        None => None,
    }
}

fn decl_item(text: &str, d: &ast::Decl) -> Option<Item> {
    let docs = doc_comment(text, d.span.start);
    let (name, kind, sig, members, vis) = match &d.kind {
        DeclKind::Function(f) => {
            let name = f.name.as_ref()?.name.clone();
            let sig = signature(text, d.span.start, fn_body_start(f), d.span.end);
            (name, "function", sig, &[][..], Vis::All)
        }
        DeclKind::Class(c) => (
            c.name.name.clone(),
            "class",
            header(text, d),
            &c.members[..],
            Vis::Public,
        ),
        DeclKind::Struct(s) => (
            s.name.name.clone(),
            "struct",
            header(text, d),
            &s.members[..],
            Vis::UnlessPrivate,
        ),
        DeclKind::Interface(i) => (
            i.name.name.clone(),
            "interface",
            header(text, d),
            &i.members[..],
            Vis::All,
        ),
        DeclKind::Enum(e) => (
            e.name.name.clone(),
            "enum",
            slice(text, d.span.start, d.span.end)
                .trim()
                .trim_start_matches("export ")
                .to_string(),
            &e.members[..],
            Vis::UnlessPrivate,
        ),
        DeclKind::TypeAlias { name, .. } => (
            name.name.clone(),
            "type",
            signature(text, d.span.start, None, d.span.end),
            &[][..],
            Vis::All,
        ),
        DeclKind::Binding(b) => {
            let StmtKind::Let { pat, init, .. } = &b.kind else {
                return None;
            };
            let ast::PatternKind::Ident(n) = &pat.kind else {
                return None;
            };
            // (The binding without its initializer: `const delimiter: string`.)
            let end = init.as_ref().map_or(d.span.end, |i| i.span.start);
            let sig = signature(text, d.span.start, Some(end), d.span.end);
            let sig = sig.trim_end_matches('=').trim().to_string();
            (n.name.clone(), "constant", sig, &[][..], Vis::All)
        }
        _ => return None,
    };
    let members = members
        .iter()
        .flat_map(|m| {
            let mut items = parameter_properties(text, m, vis);
            items.extend(member_item(text, m, vis));
            items
        })
        .collect();
    Some(Item {
        name,
        kind,
        signature: sig,
        docs,
        members,
        file: String::new(),
        line: line_at(text, d.span.start),
    })
}

#[derive(Clone, Copy)]
enum Vis {
    All,
    UnlessPrivate,
    Public,
}

/// A type's header: `class Map<K extends Hashable<K>, V>` (up to its body's brace).
fn header(text: &str, d: &ast::Decl) -> String {
    let s = slice(text, d.span.start, d.span.end);
    let head = s.split('{').next().unwrap_or(s);
    let head = head.trim().strip_prefix("export ").unwrap_or(head.trim());
    head.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A constructor's parameter properties (`constructor(public name: string)`): fields, shown
/// with the same visibility rules (`public` in a class), each with its own doc comment.
fn parameter_properties(text: &str, m: &ast::Member, vis: Vis) -> Vec<Item> {
    let MemberKind::Constructor(f) = &m.kind else {
        return Vec::new();
    };
    f.params
        .iter()
        .filter(|p| match (vis, p.mods.visibility) {
            (_, None) if p.mods.is_empty() => false,
            (Vis::Public, v) => v == Some(Visibility::Public),
            (_, v) => v != Some(Visibility::Private),
        })
        .filter_map(|p| {
            let ast::PatternKind::Ident(n) = &p.pat.kind else {
                return None;
            };
            let end = p.default.as_ref().map_or(p.span.end, |d| d.span.start);
            let sig = signature(text, p.span.start, Some(end), p.span.end);
            Some(Item {
                name: n.name.clone(),
                kind: "field",
                signature: sig.trim_end_matches('=').trim().to_string(),
                docs: doc_comment(text, p.span.start),
                members: Vec::new(),
                file: String::new(),
                line: line_at(text, p.span.start),
            })
        })
        .collect()
}

fn member_item(text: &str, m: &ast::Member, vis: Vis) -> Option<Item> {
    // (A class's constructors are callable unless `private`; its other members only when
    // `public`.)
    let ctor = matches!(m.kind, MemberKind::Constructor(_));
    let public = match (vis, m.mods.visibility) {
        (Vis::All, _) => true,
        (Vis::UnlessPrivate, v) => v != Some(Visibility::Private),
        (Vis::Public, v) if ctor => v != Some(Visibility::Private),
        (Vis::Public, v) => v == Some(Visibility::Public),
    };
    if !public {
        return None;
    }
    let (name, kind, sig) = match &m.kind {
        MemberKind::Field { name, .. } => (
            name.name.clone(),
            "field",
            signature(text, m.span.start, None, m.span.end),
        ),
        MemberKind::Method(f) | MemberKind::Getter(f) | MemberKind::Setter(f) => {
            let name = f.name.as_ref()?.name.clone();
            let kind = match &m.kind {
                MemberKind::Method(_) => "method",
                _ => "property",
            };
            (
                name,
                kind,
                signature(text, m.span.start, fn_body_start(f), m.span.end),
            )
        }
        MemberKind::Constructor(f) => (
            "constructor".into(),
            "constructor",
            signature(text, m.span.start, fn_body_start(f), m.span.end),
        ),
        _ => return None,
    };
    if name.starts_with("__") {
        return None;
    }
    Some(Item {
        name,
        kind,
        signature: sig,
        docs: doc_comment(text, m.span.start),
        members: Vec::new(),
        file: String::new(),
        line: line_at(text, m.span.start),
    })
}

/// A core library function that is a built-in type's method: `__Array_map(xs: T[], f)` is
/// `Array`'s `map(f)`.
fn builtin_method(item: &Item) -> Option<(String, Item)> {
    let rest = item.name.strip_prefix("__")?;
    let (ty, method) = rest.split_once('_')?;
    if !matches!(ty, "Array" | "String") || item.kind != "function" {
        return None;
    }
    // `function __Array_map<T>(xs: T[], f: …): U[]` → `map<T>(f: …): U[]`.
    let sig = item
        .signature
        .strip_prefix("function ")
        .unwrap_or(&item.signature);
    let sig = sig.replacen(&item.name, method, 1);
    let sig = match (sig.find('('), first_param_end(&sig)) {
        (Some(open), Some(end)) => format!(
            "{}{}",
            &sig[..=open],
            sig[end..].trim_start_matches(',').trim_start()
        ),
        _ => sig,
    };
    Some((
        ty.to_string(),
        Item {
            name: method.to_string(),
            kind: "method",
            signature: sig,
            docs: item.docs.clone(),
            members: Vec::new(),
            file: item.file.clone(),
            line: item.line,
        },
    ))
}

/// Where the first parameter ends (the `,` or `)` after it, at depth 0).
fn first_param_end(sig: &str) -> Option<usize> {
    let open = sig.find('(')?;
    let mut depth = 0;
    for (i, c) in sig[open + 1..].char_indices() {
        match c {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' if depth == 0 => return Some(open + 1 + i),
            ')' | ']' | '>' | '}' => depth -= 1,
            ',' if depth == 0 => return Some(open + 1 + i),
            _ => {}
        }
    }
    None
}

/// The comment a module starts with (its `//` lines before anything else), as Markdown.
fn module_header(path: &Path) -> String {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let lines: Vec<&str> = text
        .lines()
        .map(str::trim_start)
        .take_while(|l| l.starts_with("//") && !l.starts_with("///"))
        .map(|l| {
            let l = l.trim_start_matches("//");
            l.strip_prefix(' ').unwrap_or(l)
        })
        .collect();
    lines.join("\n").trim().to_string()
}

// ---------------------------------------------------------------- JSON

/// The reference as data: each page (`name`, `id`, `about` as HTML), its items (`name`,
/// `kind`, `signature`, `doc` as HTML, `examples`, `source` as `file:line`, `members`), and where each type is
/// documented (`types`: name → `id#name`), for linking signatures.
fn reference_json(pages: &[Page]) -> Value {
    let id = |p: &Page| p.file.trim_end_matches(".html").to_string();
    let mut types = serde_json::Map::new();
    for p in pages {
        for i in &p.items {
            if matches!(i.kind, "class" | "struct" | "interface" | "enum" | "type") {
                types
                    .entry(i.name.clone())
                    .or_insert(json!(format!("{}#{}", id(p), i.name)));
            }
        }
        if p.file.starts_with("type-") {
            types.entry(p.title.clone()).or_insert(json!(id(p)));
        }
    }
    let modules: Vec<Value> = pages
        .iter()
        .map(|p| {
            json!({
                "name": p.title,
                "id": id(p),
                "about": markdown(&p.about),
                "items": p.items.iter().map(item_json).collect::<Vec<_>>(),
            })
        })
        .collect();
    json!({ "version": env!("CARGO_PKG_VERSION"), "types": types, "modules": modules })
}

fn item_json(i: &Item) -> Value {
    let (docs, examples) = split_examples(&i.docs);
    let examples: Vec<Value> = examples
        .iter()
        .map(|Example { caption, code }| json!({ "caption": caption, "code": code }))
        .collect();
    json!({
        "name": i.name,
        "kind": i.kind,
        "signature": i.signature,
        "doc": markdown(&docs),
        "examples": examples,
        "source": if i.line == 0 { Value::Null } else { json!(format!("{}:{}", i.file, i.line)) },
        "members": i.members.iter().map(item_json).collect::<Vec<_>>(),
    })
}

// ---------------------------------------------------------------- HTML

fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// A doc comment as HTML. HTML in it is shown as text (a package's comments mustn't run scripts
/// on the page, and `Map<K, V>` isn't a tag), and links go to web pages, addresses and other
/// places of the site only.
fn markdown(md: &str) -> String {
    use pulldown_cmark::{Event, Tag};
    let events = pulldown_cmark::Parser::new(md).map(|e| match e {
        Event::Html(t) | Event::InlineHtml(t) => Event::Text(t),
        Event::Start(Tag::Link {
            link_type,
            dest_url,
            title,
            id,
        }) if !safe_url(&dest_url) => Event::Start(Tag::Link {
            link_type,
            dest_url: "".into(),
            title,
            id,
        }),
        Event::Start(Tag::Image {
            link_type,
            dest_url,
            title,
            id,
        }) if !safe_url(&dest_url) => Event::Start(Tag::Image {
            link_type,
            dest_url: "".into(),
            title,
            id,
        }),
        e => e,
    });
    let mut html = String::new();
    pulldown_cmark::html::push_html(&mut html, events);
    html
}

/// Whether `url` is relative or of a scheme that only opens a page or a mail.
fn safe_url(url: &str) -> bool {
    // (Browsers skip these in front of a scheme and inside it.)
    let url: String = url
        .chars()
        .filter(|c| !c.is_control() && !c.is_whitespace())
        .collect();
    match url.find([':', '/', '?', '#']) {
        Some(i) if url[i..].starts_with(':') => {
            ["http", "https", "mailto"].contains(&url[..i].to_ascii_lowercase().as_str())
        }
        _ => true,
    }
}

/// A signature as HTML, its type names linked to their pages (`links`: name → URL).
fn linked(sig: &str, links: &BTreeMap<String, String>, own: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if !word.is_empty() {
            match links.get(word.as_str()) {
                Some(url) if word != own => {
                    let _ = write!(out, "<a href=\"{url}\">{}</a>", esc(word));
                }
                _ => out.push_str(&esc(word)),
            }
            word.clear();
        }
    };
    for c in sig.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push_str(&esc(&c.to_string()));
        }
    }
    flush(&mut word, &mut out);
    out
}

const CSS: &str = r#"
:root { --bg: #fff; --fg: #1d1d1f; --muted: #6b6b70; --line: #e4e4e7; --code: #f4f4f5; --link: #2457c5; }
@media (prefers-color-scheme: dark) {
  :root { --bg: #17171a; --fg: #e6e6e9; --muted: #9a9aa2; --line: #2c2c31; --code: #222227; --link: #8ab0ff; }
}
body { margin: 0; background: var(--bg); color: var(--fg); font: 16px/1.55 system-ui, sans-serif; }
main { max-width: 860px; margin: 0 auto; padding: 24px 16px 64px; }
nav { font-size: 14px; color: var(--muted); margin-bottom: 8px; }
a { color: var(--link); text-decoration: none; } a:hover { text-decoration: underline; }
h1 { font-size: 28px; margin: 8px 0 20px; } h2 { font-size: 18px; margin: 32px 0 8px; }
pre, code { font: 14px/1.5 ui-monospace, SFMono-Regular, Menlo, monospace; }
pre.sig { background: var(--code); padding: 10px 12px; border-radius: 6px; overflow-x: auto; margin: 0 0 8px; white-space: pre-wrap; }
p code, li code { background: var(--code); padding: 1px 4px; border-radius: 4px; }
.kind { color: var(--muted); font-size: 13px; font-weight: normal; margin-left: 6px; }
.members { margin-left: 18px; padding-left: 14px; border-left: 2px solid var(--line); }
.members h3 { font-size: 15px; margin: 18px 0 6px; }
ul.toc { columns: 2; padding-left: 18px; } .none { color: var(--muted); }
p.example { font-size: 13px; color: var(--muted); margin: 12px 0 4px; }
pre.example { background: var(--code); padding: 10px 12px; border-radius: 6px; overflow-x: auto; margin: 0 0 8px; }
"#;

fn page_html(title: &str, back: bool, body: &str) -> String {
    let nav = if back {
        "<nav><a href=\"index.html\">← all modules</a></nav>"
    } else {
        ""
    };
    format!(
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>{t}</title><style>{CSS}</style></head><body><main>{nav}<h1>{t}</h1>\n{body}</main></body></html>\n",
        t = esc(title)
    )
}

fn write_site(out: &Path, pages: &[Page], title: &str) -> std::io::Result<()> {
    std::fs::create_dir_all(out)?;
    // Where each type is documented (for links in signatures).
    let mut links = BTreeMap::new();
    for p in pages {
        for i in &p.items {
            if matches!(i.kind, "class" | "struct" | "interface" | "enum" | "type") {
                links
                    .entry(i.name.clone())
                    .or_insert(format!("{}#{}", p.file, i.name));
            }
        }
        if p.file.starts_with("type-") {
            links.entry(p.title.clone()).or_insert(p.file.clone());
        }
    }
    let mut index = String::from("<ul>\n");
    for p in pages {
        let _ = writeln!(
            index,
            "<li><a href=\"{}\">{}</a> <span class=\"kind\">{} declarations</span></li>",
            p.file,
            esc(&p.title),
            p.items.len()
        );
        let mut body = String::from("<ul class=\"toc\">\n");
        for i in &p.items {
            let _ = writeln!(body, "<li><a href=\"#{n}\">{n}</a></li>", n = esc(&i.name));
        }
        body.push_str("</ul>\n");
        for i in &p.items {
            item_html(&mut body, i, &links, "h2");
        }
        std::fs::write(out.join(&p.file), page_html(&p.title, true, &body))?;
    }
    index.push_str("</ul>\n");
    std::fs::write(out.join("index.html"), page_html(title, false, &index))
}

fn item_html(out: &mut String, i: &Item, links: &BTreeMap<String, String>, h: &str) {
    let _ = writeln!(
        out,
        "<{h} id=\"{n}\">{n}<span class=\"kind\">{k}</span></{h}>\n<pre class=\"sig\">{s}</pre>",
        n = esc(&i.name),
        k = i.kind,
        s = linked(&i.signature, links, &i.name)
    );
    let (docs, examples) = split_examples(&i.docs);
    if docs.is_empty() {
        out.push_str("<p class=\"none\">No description.</p>\n");
    } else {
        out.push_str(&markdown(&docs));
    }
    for e in &examples {
        let caption = if e.caption.is_empty() {
            String::new()
        } else {
            format!(": {}", esc(&e.caption))
        };
        let _ = writeln!(
            out,
            "<p class=\"example\">Example{caption}</p>\n<pre class=\"example\">{}</pre>",
            esc(&e.code)
        );
    }
    if !i.members.is_empty() {
        out.push_str("<div class=\"members\">\n");
        for m in &i.members {
            item_html(out, m, links, "h3");
        }
        out.push_str("</div>\n");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn doc_comments_cant_bring_html_or_scripts() {
        assert_eq!(
            markdown("Adds <img src=x onerror=alert(1)> to Map<K, V>: `a<b`, *b*"),
            "<p>Adds &lt;img src=x onerror=alert(1)&gt; to Map&lt;K, V&gt;: <code>a&lt;b</code>, <em>b</em></p>\n"
        );
        assert!(!markdown("<script>\nalert(1)\n</script>").contains("<script"));
        for bad in [
            "javascript:alert(2)",
            "JavaScript:x",
            "data:text/html,x",
            "java&#10;script:x",
        ] {
            let html = markdown(&format!("[c]({bad}) ![i]({bad})"));
            assert!(
                !html.contains("script:") && !html.contains("data:"),
                "{html}"
            );
        }
        for good in [
            "https://a.b/c?d=e:f",
            "mailto:a@b.c",
            "io.html#read",
            "#x:y",
            "/a:b",
        ] {
            let html = markdown(&format!("[c]({good})"));
            assert!(html.contains(&format!("href=\"{good}\"")), "{html}");
        }
    }
}
