//! Project-wide requests: rename (PLAN P10.6d2), every use of a declaration in the project's
//! modules, and implementations, the types and methods below a type or method.
//!
//! The project is the nearest directory up from the document with a `project.json` (else the
//! document's directory). Each of its `.pi` files is checked as an entry (open documents with
//! their unsaved text) and indexed; the uses whose declaration is the renamed one are edited.
//! Methods are renamed with their family (overrides, implementations and the interface
//! method). Shorthand struct literal fields (`S { x }`) are expanded (`S { y: x }`).

use crate::index::Index;
use crate::{check, path_to_uri, range, uri_to_path};
use pikoc_diag::Span;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A declaration, independent of the check that found it: its file and name's offset.
type Decl = (PathBuf, u32);

/// The renameable name at `offset` of the document's index: its span and declaration.
pub fn target(idx: &Index, offset: u32) -> Result<(Span, Decl), String> {
    let r = idx.at(offset).ok_or("nothing to rename here")?;
    if r.builtin {
        return Err(format!("`{}` is built in and can't be renamed", r.name));
    }
    if r.name == "this" {
        return Err("`this` is a keyword and can't be renamed".into());
    }
    let at = Span::new(idx.file, r.start, r.end);
    Ok((at, decl_of(idx, r.def)?))
}

/// Where a declaration of `idx`'s program is, if it can be renamed (it's in the project, not
/// in the core or standard library).
fn decl_of(idx: &Index, def: Span) -> Result<Decl, String> {
    let name = &idx.sm.file(def.file).name;
    let path = Path::new(name);
    if !path.is_absolute() {
        return Err("declarations of the core library can't be renamed".into());
    }
    let path = canonical(path);
    if path.starts_with(canonical(&pikoc_driver::stdlib_dir())) {
        return Err("declarations of the standard library can't be renamed".into());
    }
    Ok((path, def.start))
}

fn canonical(p: &Path) -> PathBuf {
    p.canonicalize().unwrap_or_else(|_| p.to_path_buf())
}

/// The workspace edit renaming the declaration at `offset` of document `uri` to `new_name`.
/// `docs` are the open documents (by URI) and `idx` is `uri`'s index.
pub fn rename(
    docs: &HashMap<String, String>,
    uri: &str,
    idx: &Index,
    offset: u32,
    new_name: &str,
) -> Result<Value, String> {
    if !is_identifier(new_name) {
        return Err(format!("`{new_name}` isn't a name"));
    }
    if pikoc_syntax::token::Kw::parse(new_name).is_some() {
        return Err(format!("`{new_name}` is a keyword"));
    }
    let (here, target) = target(idx, offset)?;
    let def = idx.at(offset).ok_or("nothing to rename here")?.def;
    // What's renamed is the name as it's written: the declaration's own, or another one an
    // import or an export gives it (`import { f as g }`), which is this file's only.
    let old = idx.sm.snippet(here).to_string();
    let alias = old != idx.sm.snippet(def);
    let (files, indexes) = checked_project(docs, uri)?;
    // The declarations renamed together: the target, and its method family.
    let mut targets: HashSet<Decl> = HashSet::from([target.clone()]);
    for (_, i) in &indexes {
        for (span, family) in &i.families {
            if decl_of(i, *span).is_ok_and(|d| d == target) {
                for s in family {
                    let d = decl_of(i, *s).map_err(|_| {
                        "the method overrides or implements one of the core or standard library's"
                            .to_string()
                    })?;
                    targets.insert(d);
                }
            }
        }
    }
    let mut changes: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    let mut edits: HashMap<&str, Vec<(Span, String)>> = HashMap::new();
    let mut done: HashSet<(String, u32)> = HashSet::new();
    for (u, i) in &indexes {
        if alias && u != uri {
            continue;
        }
        for &(at, def) in &i.links {
            if at.file != i.file
                || i.sm.snippet(at) != old
                || !decl_of(i, def).is_ok_and(|d| targets.contains(&d))
            {
                continue;
            }
            if !done.insert((u.clone(), at.start)) {
                continue;
            }
            let text = if i.shorthand.contains(&at) {
                // `S { x }`: the field is renamed (`S { y: x }`) or the variable (`S { x: y }`).
                if field_decl(i, def) {
                    format!("{new_name}: {old}")
                } else {
                    format!("{old}: {new_name}")
                }
            } else {
                new_name.to_string()
            };
            edits.entry(u).or_default().push((at, text.clone()));
            changes
                .entry(u.clone())
                .or_default()
                .push(json!({ "range": range(&i.sm, at), "newText": text }));
        }
    }
    if changes.is_empty() {
        return Err("no uses of this name were found".into());
    }
    // Not every use is known here (a named argument, `f(b: 1)`, a variant in a pattern), and the
    // new name may be taken: the project is checked with it before anything is changed.
    let after: Vec<(&File, String)> = files
        .iter()
        .map(|f| {
            let mut es = edits.remove(f.uri.as_str()).unwrap_or_default();
            es.sort_by_key(|(at, _)| std::cmp::Reverse(at.start));
            let mut text = f.text.clone();
            for (at, new) in es {
                text.replace_range(at.start as usize..at.end as usize, &new);
            }
            (f, text)
        })
        .collect();
    let overlay = after
        .iter()
        .filter_map(|(f, t)| Some((uri_to_path(&f.uri)?, t.clone())))
        .collect();
    pikoc_driver::with_overlay(overlay, || {
        for (f, text) in &after {
            let new = errors(&check(&f.uri, text).0);
            if new.len() > f.errors.len() {
                let why = new
                    .iter()
                    .find(|e| !f.errors.contains(e))
                    .unwrap_or(&new[0]);
                let file = f.uri.rsplit('/').next().unwrap_or(&f.uri);
                return Err(format!(
                    "renaming `{old}` to `{new_name}` would break {file}: {why}"
                ));
            }
        }
        Ok(json!({ "changes": changes }))
    })
}

/// A file of the project as it was checked.
struct File {
    uri: String,
    text: String,
    errors: Vec<String>,
}

/// The errors among a check's diagnostics.
fn errors(diags: &BTreeMap<String, Vec<Value>>) -> Vec<String> {
    diags
        .values()
        .flatten()
        .filter(|d| d["severity"] == 1)
        .map(|d| d["message"].as_str().unwrap_or_default().to_string())
        .collect()
}

/// Every file of the project around document `uri` checked as an entry and indexed (open
/// documents with their unsaved text), by URI.
pub fn project_indexes(
    docs: &HashMap<String, String>,
    uri: &str,
) -> Result<Vec<(String, Index)>, String> {
    Ok(checked_project(docs, uri)?.1)
}

type Checked = (Vec<File>, Vec<(String, Index)>);

fn checked_project(docs: &HashMap<String, String>, uri: &str) -> Result<Checked, String> {
    let doc_path = uri_to_path(uri).ok_or("the document isn't a file")?;
    // Open documents by path, for their unsaved text and their URIs.
    let open: HashMap<PathBuf, (&String, &String)> = docs
        .iter()
        .filter_map(|(u, t)| Some((canonical(&uri_to_path(u)?), (u, t))))
        .collect();
    let mut files = pikoc_driver::project_files(&pikoc_driver::project_root(&doc_path));
    let doc_canon = canonical(&doc_path);
    if !files.iter().any(|f| canonical(f) == doc_canon) {
        files.push(doc_path.clone());
    }
    // (Imports read the open documents' text as well.)
    let overlay = docs
        .iter()
        .filter_map(|(u, t)| Some((uri_to_path(u)?, t.clone())))
        .collect();
    let mut out: Checked = (Vec::new(), Vec::new());
    pikoc_driver::with_overlay(overlay, || {
        for f in &files {
            let c = canonical(f);
            let (uri, text) = match open.get(&c) {
                Some((u, t)) => ((*u).clone(), (*t).clone()),
                None => match std::fs::read_to_string(f) {
                    Ok(t) => (path_to_uri(f), t),
                    Err(_) => continue,
                },
            };
            let (diags, index) = check(&uri, &text);
            if let Some(i) = index {
                out.1.push((uri.clone(), i));
            }
            out.0.push(File {
                uri,
                text,
                errors: errors(&diags),
            });
        }
    });
    Ok(out)
}

/// A declaration of any file (the core library's too), independent of the check: its file
/// (canonical path, or name for embedded files) and offset.
fn identity(i: &Index, def: Span) -> (String, u32) {
    let name = &i.sm.file(def.file).name;
    let p = Path::new(name);
    let file = if p.is_absolute() {
        canonical(p).display().to_string()
    } else {
        name.clone()
    };
    (file, def.start)
}

/// The implementations of the type or method named at `offset` of document `uri`: the types
/// below it, or the methods that implement or override it, in the whole project (`null` when
/// there are none).
pub fn implementations(
    docs: &HashMap<String, String>,
    uri: &str,
    idx: &Index,
    offset: u32,
) -> Result<Value, String> {
    let r = idx.at(offset).ok_or("nothing here")?;
    let target = identity(idx, r.def);
    // (The document's own index first: most answers are there.)
    let mut all = vec![(uri.to_string(), None)];
    all.extend(
        project_indexes(docs, uri)?
            .into_iter()
            .map(|(u, i)| (u, Some(i))),
    );
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (_, i) in &all {
        let i = i.as_ref().unwrap_or(idx);
        for (decl, impls) in &i.implementations {
            if identity(i, *decl) != target {
                continue;
            }
            for s in impls {
                if seen.insert(identity(i, *s))
                    && let Some(u) = crate::file_uri(&i.sm, s.file)
                {
                    out.push(json!({ "uri": u, "range": range(&i.sm, *s) }));
                }
            }
        }
    }
    Ok(if out.is_empty() {
        Value::Null
    } else {
        json!(out)
    })
}

/// Whether `def` (in `i`'s program) declares a field (its hover says so).
fn field_decl(i: &Index, def: Span) -> bool {
    i.decls.get(&def).is_some_and(|h| h.contains("(field)"))
}

fn is_identifier(s: &str) -> bool {
    let mut cs = s.chars();
    cs.next()
        .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '$')
        && cs.all(|c| c.is_alphanumeric() || c == '_' || c == '$')
}
