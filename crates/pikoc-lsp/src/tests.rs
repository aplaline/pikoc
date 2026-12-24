//! Protocol tests: scripted sessions through `serve`.

use super::*;
use std::sync::mpsc;

/// Runs a session: `msgs` in order, then waits for checks to finish and ends the input.
fn session(msgs: Vec<Value>) -> Vec<Value> {
    let (tx, rx) = mpsc::channel();
    for m in msgs {
        tx.send(m).unwrap();
    }
    drop(tx);
    let mut out = Vec::new();
    serve(rx, |m| out.push(m));
    out
}

fn init() -> Value {
    json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "capabilities": {} } })
}

fn open(uri: &str, text: &str) -> Value {
    json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        "textDocument": { "uri": uri, "languageId": "pikoc", "version": 1, "text": text } } })
}

fn diags_for<'a>(out: &'a [Value], uri: &str) -> Vec<&'a Value> {
    out.iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri)
        .collect()
}

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("pikoc-lsp-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn initialize_and_shutdown() {
    let out = session(vec![
        init(),
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/references", "params": {} }),
        json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown" }),
        json!({ "jsonrpc": "2.0", "method": "exit" }),
    ]);
    assert_eq!(out.len(), 3, "{out:#?}");
    assert_eq!(out[0]["id"], 1);
    let caps = &out[0]["result"]["capabilities"];
    assert_eq!(caps["textDocumentSync"]["change"], 2);
    assert_eq!(caps["documentFormattingProvider"], true);
    assert_eq!(caps["hoverProvider"], true);
    assert_eq!(caps["definitionProvider"], true);
    assert_eq!(out[1]["error"]["code"], -32601);
    assert_eq!(out[2]["id"], 3);
    assert!(out[2]["result"].is_null());
}

#[test]
fn diagnostics_on_open_and_change() {
    let dir = tmp("diag");
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, "const x: int = \"no\"\nprintln(x)\n"),
    ]);
    let d = diags_for(&out, &uri);
    assert_eq!(d.len(), 1, "{out:#?}");
    let list = d[0]["params"]["diagnostics"].as_array().unwrap();
    assert_eq!(list.len(), 1, "{list:#?}");
    assert_eq!(list[0]["severity"], 1);
    assert!(list[0]["code"].as_str().unwrap().starts_with('E'));
    assert_eq!(list[0]["range"]["start"]["line"], 0);

    // Fixed by a change: the diagnostics are cleared (one check for both messages).
    let out = session(vec![
        init(),
        open(&uri, "const x: int = \"no\"\n"),
        json!({ "jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": "const x: int = 1\nprintln(x)\n" }] } }),
    ]);
    let d = diags_for(&out, &uri);
    assert_eq!(d.len(), 1, "{out:#?}");
    assert_eq!(d[0]["params"]["diagnostics"], json!([]));
}

#[test]
fn utf16_positions() {
    let dir = tmp("utf16");
    let uri = path_to_uri(&dir.join("main.pi"));
    // (`🙂` is two UTF-16 code units, four bytes.)
    let out = session(vec![
        init(),
        open(&uri, "const s = \"🙂\"; const y: int = s\n"),
    ]);
    let d = diags_for(&out, &uri);
    // (The errors; `y` is also reported as unused.)
    let list: Vec<&Value> = d[0]["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect();
    assert_eq!(list.len(), 1, "{list:#?}");
    let col = list[0]["range"]["start"]["character"].as_u64().unwrap();
    let text = "const s = \"🙂\"; const y: int = s";
    let byte = text.rfind('s').unwrap();
    let want: usize = text[..byte].chars().map(char::len_utf16).sum();
    assert!(col as usize <= want, "{col} vs {want}: {list:#?}");
}

#[test]
fn diagnostics_in_imported_modules() {
    let dir = tmp("import");
    std::fs::write(dir.join("lib.pi"), "export function f(): int { \"x\" }\n").unwrap();
    let uri = path_to_uri(&dir.join("main.pi"));
    let lib = path_to_uri(&dir.join("lib.pi"));
    let out = session(vec![
        init(),
        open(&uri, "import { f } from \"./lib\"\nprintln(f())\n"),
    ]);
    let d = diags_for(&out, &lib);
    assert_eq!(d.len(), 1, "{out:#?}");
    assert!(!d[0]["params"]["diagnostics"].as_array().unwrap().is_empty());
}

#[test]
fn formatting() {
    let dir = tmp("fmt");
    let uri = path_to_uri(&dir.join("main.pi"));
    let fmt = |id: i64| {
        json!({ "jsonrpc": "2.0", "id": id, "method": "textDocument/formatting", "params": {
            "textDocument": { "uri": uri }, "options": { "tabSize": 2, "insertSpaces": true } } })
    };
    let out = session(vec![
        init(),
        open(&uri, "function f( ) {\nreturn 1\n}\n"),
        fmt(2),
    ]);
    let r = out.iter().find(|m| m["id"] == 2).unwrap();
    let edits = r["result"].as_array().unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["newText"], "function f() {\n  return 1\n}\n");
    assert_eq!(edits[0]["range"]["end"]["line"], 3);
    // Syntax errors: nothing.
    let out = session(vec![init(), open(&uri, "function f( {\n"), fmt(3)]);
    let r = out.iter().find(|m| m["id"] == 3).unwrap();
    assert!(r["result"].is_null());
}

#[test]
fn close_clears() {
    let dir = tmp("close");
    let uri = path_to_uri(&dir.join("main.pi"));
    let (tx, rx) = mpsc::channel();
    let t = std::thread::spawn(move || {
        let mut out = Vec::new();
        serve(rx, |m| out.push(m));
        out
    });
    tx.send(init()).unwrap();
    tx.send(open(&uri, "const x: int = \"no\"\n")).unwrap();
    std::thread::sleep(DEBOUNCE * 3);
    tx.send(
        json!({ "jsonrpc": "2.0", "method": "textDocument/didClose", "params": {
        "textDocument": { "uri": uri } } }),
    )
    .unwrap();
    drop(tx);
    let out = t.join().unwrap();
    let d = diags_for(&out, &uri);
    assert_eq!(d.len(), 2, "{out:#?}");
    assert_eq!(d[1]["params"]["diagnostics"], json!([]));
}

#[test]
fn framing() {
    let msg = json!({ "jsonrpc": "2.0", "id": 1, "method": "x", "params": { "s": "é" } });
    let mut buf = Vec::new();
    write_message(&mut buf, &msg).unwrap();
    write_message(&mut buf, &msg).unwrap();
    let mut r = std::io::BufReader::new(&buf[..]);
    assert_eq!(read_message(&mut r).unwrap(), Some(msg.clone()));
    assert_eq!(read_message(&mut r).unwrap(), Some(msg));
    assert_eq!(read_message(&mut r).unwrap(), None);
}

#[test]
fn uris() {
    let p = Path::new("/tmp/a b/ü.pi");
    let u = path_to_uri(p);
    assert_eq!(u, "file:///tmp/a%20b/%C3%BC.pi");
    assert_eq!(uri_to_path(&u).unwrap(), p);
    assert_eq!(
        uri_to_path("file:///c%3A/x/y.pi").unwrap(),
        PathBuf::from("c:/x/y.pi")
    );
}

/// A hover or definition request at the `n`th (0-based) occurrence of `needle` in `text`
/// (plus `skip` characters into it; ASCII lines).
fn at(id: u64, method: &str, uri: &str, text: &str, needle: &str, n: usize, skip: usize) -> Value {
    let offset = text
        .match_indices(needle)
        .nth(n)
        .unwrap_or_else(|| panic!("no {needle} #{n}"))
        .0
        + skip;
    let line = text[..offset].matches('\n').count();
    let character = offset - text[..offset].rfind('\n').map_or(0, |i| i + 1);
    json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": {
        "textDocument": { "uri": uri }, "position": { "line": line, "character": character } } })
}

fn response(out: &[Value], id: u64) -> &Value {
    let m = out
        .iter()
        .find(|m| m["id"] == id && m.get("method").is_none())
        .unwrap_or_else(|| panic!("no response {id}: {out:#?}"));
    &m["result"]
}

fn hover_text(out: &[Value], id: u64) -> String {
    let r = response(out, id);
    assert_eq!(r["contents"]["kind"], "markdown", "{r:#?}");
    r["contents"]["value"].as_str().unwrap().to_string()
}

fn def_line(out: &[Value], id: u64) -> (String, u64, u64) {
    let r = response(out, id);
    (
        r["uri"]
            .as_str()
            .unwrap_or_else(|| panic!("{r:#?}"))
            .to_string(),
        r["range"]["start"]["line"].as_u64().unwrap(),
        r["range"]["start"]["character"].as_u64().unwrap(),
    )
}

const SAMPLE: &str = r#"/** A point on the grid. */
struct Point {
  x: i32
  /// The vertical position.
  y: i32
}

class Counter {
  count = 0
  public bump(by: i64): i64 {
    count += by
    count
  }
}

type Meters = f64

/**
 * Adds two numbers.
 */
function add(a: i32, b: i32): i32 { a + b }

const p: Point = Point { x: 1, y: 2 }
let total = add(p.x, p.y)
const c = new Counter()
c.bump(2)
const m: Meters = 2.0
println(`${total} ${m}`)
"#;

#[test]
fn hover() {
    let dir = tmp("hover");
    let uri = path_to_uri(&dir.join("main.pi"));
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, SAMPLE, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, SAMPLE),
        h(2, "Point", 1, 0),   // the annotation
        h(3, "add", 1, 0),     // the call
        h(4, "p.y", 0, 0),     // `p`
        h(5, "p.y", 0, 2),     // the field
        h(6, "bump", 1, 0),    // the method call
        h(7, "by", 1, 1),      // the parameter's use (inside the name)
        h(8, "Counter", 1, 0), // `new Counter`
        h(9, "Meters", 1, 0),
        h(10, "total", 0, 0),
        h(11, "count", 1, 0), // an implicit `this.count`
        h(12, "\n\n", 0, 1),  // nothing
    ]);
    let t = |id| hover_text(&out, id);
    assert_eq!(t(2), "```pikoc\nstruct Point\n```\n\nA point on the grid.");
    assert_eq!(
        t(3),
        "```pikoc\nfunction add(a: i32, b: i32): i32\n```\n\nAdds two numbers."
    );
    assert_eq!(t(4), "```pikoc\nconst p: Point\n```");
    assert_eq!(
        t(5),
        "```pikoc\n(field) Point.y: i32\n```\n\nThe vertical position."
    );
    assert_eq!(t(6), "```pikoc\n(method) Counter.bump(by: i64): i64\n```");
    assert_eq!(t(7), "```pikoc\n(parameter) by: i64\n```");
    assert_eq!(t(8), "```pikoc\nclass Counter\n```");
    assert_eq!(t(9), "```pikoc\ntype Meters = f64\n```");
    assert_eq!(t(10), "```pikoc\nlet total: i32\n```");
    assert_eq!(t(11), "```pikoc\n(field) Counter.count: i64\n```");
    assert!(response(&out, 12).is_null());
    // The range is the name's.
    let r = &response(&out, 3)["range"];
    assert_eq!(r["start"], json!({ "line": 23, "character": 12 }));
    assert_eq!(r["end"], json!({ "line": 23, "character": 15 }));
}

#[test]
fn definition() {
    let dir = tmp("def");
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, SAMPLE, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, SAMPLE),
        d(2, "Point", 2, 0), // the literal's type
        d(3, "add", 1, 0),
        d(4, "p.x", 0, 2), // the field
        d(5, "bump", 1, 0),
        d(6, "Counter", 1, 0),
        d(7, "a + b", 0, 0),
        d(8, "Meters", 1, 0),
        d(9, "Point { x", 0, 8), // a literal's field
    ]);
    let l = |id| {
        let (u, line, ch) = def_line(&out, id);
        assert_eq!(u, uri);
        (line, ch)
    };
    assert_eq!(l(2), (1, 7));
    assert_eq!(l(3), (20, 9));
    assert_eq!(l(4), (2, 2));
    assert_eq!(l(5), (9, 9));
    assert_eq!(l(6), (7, 6));
    assert_eq!(l(7), (20, 13));
    assert_eq!(l(8), (15, 5));
    assert_eq!(l(9), (2, 2));
}

#[test]
fn definition_across_modules_and_into_the_prelude() {
    let dir = tmp("modules");
    let geo = "export struct Vec2 {\n  x: i32\n  y: i32\n}\n/// The dot product.\nexport function dot(a: Vec2, b: Vec2): i32 { a.x * b.x + a.y * b.y }\n";
    std::fs::write(dir.join("geo.pi"), geo).unwrap();
    let geo_uri = path_to_uri(&dir.join("geo.pi").canonicalize().unwrap());
    let main = "import { Vec2, dot } from \"./geo\"\nconst v = Vec2 { x: 1, y: 2 }\nconst e = new Error(\"x\")\nprintln(`${dot(v, v)} ${e.message} ${[1].map((n) => n).length}`)\n";
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, main, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, main),
        d(2, "dot", 1, 0),  // a call of an imported function
        d(3, "dot", 0, 0),  // the import
        d(4, "Vec2", 1, 0), // an imported struct
        d(6, "Error", 0, 0),
        d(7, "message", 0, 0),
        d(8, "map", 0, 0),
        at(9, "textDocument/hover", &uri, main, "dot", 1, 0),
    ]);
    let canon = |u: String| path_to_uri(&uri_to_path(&u).unwrap().canonicalize().unwrap());
    let (u, line, ch) = def_line(&out, 2);
    assert_eq!((canon(u), line, ch), (geo_uri.clone(), 5, 16));
    let (u, line, _) = def_line(&out, 3);
    assert_eq!((canon(u), line), (geo_uri.clone(), 5));
    let (u, line, ch) = def_line(&out, 4);
    assert_eq!((canon(u), line, ch), (geo_uri.clone(), 0, 14));
    // The core library: the bundled stdlib's file, or a copy of it.
    for (id, file, decl) in [
        (6, "error.pi", "class Error"),
        (7, "error.pi", "message"),
        (8, "array.pi", "__Array_map"),
    ] {
        let (u, line, _) = def_line(&out, id);
        assert!(u.ends_with(&format!("/{file}")), "{u}");
        let text = std::fs::read_to_string(uri_to_path(&u).unwrap()).unwrap();
        let l = text.lines().nth(line as usize).unwrap();
        assert!(l.contains(decl), "{l}");
    }
    assert_eq!(
        hover_text(&out, 9),
        "```pikoc\nfunction dot(a: Vec2, b: Vec2): i32\n```\n\nThe dot product."
    );
}

#[test]
fn a_changed_document_with_errors_is_indexed_again() {
    let dir = tmp("stale");
    let uri = path_to_uri(&dir.join("main.pi"));
    let good = "const answer = 42\nprintln(answer)\n";
    let bad = "const answer = 42\nprintln(answer)\nconst broken: i32 = \nconst more = answer + 1\n";
    let out = session(vec![
        init(),
        open(&uri, good),
        // (A request checks the document first: this builds the index of `good`.)
        at(10, "textDocument/hover", &uri, good, "answer", 1, 0),
        json!({ "jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": bad }] } }),
        at(2, "textDocument/hover", &uri, bad, "answer", 1, 0),
        at(3, "textDocument/definition", &uri, bad, "answer", 1, 0),
        // (Only in the new text: the recovering pass indexed it.)
        at(4, "textDocument/hover", &uri, bad, "answer", 2, 0),
    ]);
    // The hover was answered after the change was checked (its diagnostics came first).
    let pos = |pred: &dyn Fn(&Value) -> bool| out.iter().position(pred).unwrap();
    let diag = pos(&|m| {
        m["method"] == "textDocument/publishDiagnostics"
            && !m["params"]["diagnostics"].as_array().unwrap().is_empty()
    });
    assert!(diag < pos(&|m| m["id"] == 2), "{out:#?}");
    assert_eq!(hover_text(&out, 2), "```pikoc\nconst answer: i64\n```");
    assert_eq!(def_line(&out, 3), (uri.clone(), 0, 6));
    assert_eq!(hover_text(&out, 4), "```pikoc\nconst answer: i64\n```");
}

#[test]
fn hover_positions_count_utf16() {
    let dir = tmp("utf16");
    let uri = path_to_uri(&dir.join("main.pi"));
    // `𝄞` is two UTF-16 code units, `ż` one; `n` starts at character 15.
    let text = "const n = 1\nprintln(\"𝄞ż\", n)\n";
    let req = |id, character| {
        json!({ "jsonrpc": "2.0", "id": id, "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 1, "character": character } } })
    };
    let out = session(vec![init(), open(&uri, text), req(2, 15), req(3, 13)]);
    assert_eq!(hover_text(&out, 2), "```pikoc\nconst n: i64\n```");
    let r = &response(&out, 2)["range"];
    assert_eq!(r["start"]["character"], 15);
    assert_eq!(r["end"]["character"], 16);
    assert!(response(&out, 3).is_null());
}

#[test]
fn embedded_files_get_a_read_only_copy() {
    let name = format!("<js:lsp-test-{}>", std::process::id());
    for text in ["export function a() {}\n", "export function b() {}\n"] {
        let mut sm = SourceMap::new();
        let f = sm.add(name.clone(), text);
        let path = uri_to_path(&file_uri(&sm, f).unwrap()).unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text);
        assert!(std::fs::metadata(&path).unwrap().permissions().readonly());
    }
}

/// Opens `text` and asks for a hover at the `n`th `needle` (`skip` characters in) and the
/// definition of the `m`th `def_needle`: the diagnostics, the hover and the definition's line.
fn ask(
    name: &str,
    text: &str,
    hover: (&str, usize, usize),
    def: (&str, usize),
) -> (usize, String, u64) {
    let dir = tmp(name);
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, text),
        at(
            2,
            "textDocument/hover",
            &uri,
            text,
            hover.0,
            hover.1,
            hover.2,
        ),
        at(3, "textDocument/definition", &uri, text, def.0, def.1, 0),
    ]);
    let d = diags_for(&out, &uri);
    // (`explicitReturn`, on by default, isn't what these fixtures are about.)
    let n = d.last().unwrap()["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|v| v["code"] != "W0006")
        .count();
    (n, hover_text(&out, 2), def_line(&out, 3).1)
}

#[test]
fn answers_in_code_with_syntax_errors() {
    // A half-written method (no return type yet): the rest of the class is still there.
    let text = "class Box {\n  constructor(public v: i32) {}\n  public half():\n  public get(): i32 { v }\n}\nconst b = new Box(1)\nprintln(b.get())\n";
    let (n, h, line) = ask("syntax1", text, ("b.get", 0, 2), ("get", 1));
    assert_eq!(n, 1, "only the parser's error is shown");
    assert_eq!(h, "```pikoc\n(method) Box.get(): i32\n```");
    assert_eq!(line, 3);
    // A half-written expression, and member access right after it.
    let text = "struct Point {\n  x: i32\n  y: i32\n}\nconst p = Point { x: 1, y: 2 }\nfunction f(n: i32): i32 {\n  const k = n *\n  const j = k + p.y\n  j\n}\n";
    let (n, h, line) = ask("syntax2", text, ("p.y", 0, 2), ("k + ", 0));
    assert_eq!(n, 1);
    assert_eq!(h, "```pikoc\n(field) Point.y: i32\n```");
    assert_eq!(line, 6);
    // A field without a type.
    let text = "struct P {\n  x: i32\n  y:\n}\nconst p = P { x: 1 }\nprintln(p.x)\n";
    let (_, h, _) = ask("syntax3", text, ("y:", 0, 0), ("p.x", 0));
    assert_eq!(h, "```pikoc\n(field) P.y: unknown\n```");
}

#[test]
fn answers_in_code_with_name_and_type_errors() {
    let text = "function add(a: i32, b: i32): i32 { a + b }\nconst r = add(1, missing)\nconst s = add(r, 2)\nprintln(s)\n";
    let (n, h, line) = ask("names", text, ("s)", 0, 0), ("add", 2));
    assert_eq!(n, 1, "no follow-up errors");
    assert_eq!(h, "```pikoc\nconst s: i32\n```");
    assert_eq!(line, 0);
    let text = "function g(x: Missing, y: i32): i32 { y * 2 }\nconst k = g(1, 2)\n";
    let (n, h, _) = ask("types", text, ("g(1", 0, 0), ("g(1", 0));
    assert_eq!(n, 1);
    assert_eq!(h, "```pikoc\nfunction g(x: unknown, y: i32): i32\n```");
}

#[test]
fn an_unfinished_member_access_before_a_statement() {
    // `p.` at a line end, `function` next: the error is at the dot (not at `f`, as when
    // `p.function` was read as a member), and the rest is still indexed.
    let text = "struct Point { x: int; y: int }\nconst p = Point { x: 1, y: 2 }\nconst q = p.\nfunction f(a: int): int {\n  a + p.x\n}\n";
    let dir = tmp("dangling_dot");
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, text),
        at(2, "textDocument/hover", &uri, text, "p.x", 0, 0),
    ]);
    let d = diags_for(&out, &uri);
    let list = d.last().unwrap()["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .clone();
    assert_eq!(list.len(), 1, "{list:#?}");
    assert_eq!(
        list[0]["range"]["start"],
        json!({ "line": 2, "character": 11 })
    );
    assert_eq!(hover_text(&out, 2), "```pikoc\nconst p: Point\n```");
    let (l, _) = complete_at(
        "dangling_dot_complete",
        "struct Point { x: int; y: int }\nconst p = Point { x: 1, y: 2 }\nconst q = p.‸\nfunction f(a: int): int {\n  a\n}\n",
        &[],
    );
    assert_eq!(l, ["x", "y"]);
}

#[test]
fn constructors_this_is_not_a_name() {
    let text = "class Box {\n  constructor(public v: i32) {}\n}\nprintln(new Box(1).v)\n";
    let dir = tmp("this");
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, text),
        at(2, "textDocument/hover", &uri, text, "constructor", 0, 3),
    ]);
    assert!(response(&out, 2).is_null(), "{out:#?}");
}

/// The recovering front end on fixtures with pieces cut out: no panics, always types.
#[test]
fn recovery_never_panics() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    for f in [
        "classes.pi",
        "generics.pi",
        "enums.pi",
        "closures.pi",
        "destructuring.pi",
    ] {
        let path = root.join(f);
        let text = std::fs::read_to_string(&path).unwrap();
        let dir = path.parent().unwrap().to_path_buf();
        let mut cut = 0;
        while cut < text.len() {
            let end = (cut + 7).min(text.len());
            if text.is_char_boundary(cut) && text.is_char_boundary(end) {
                let t = format!("{}{}", &text[..cut], &text[end..]);
                let c = pikoc_driver::check_source_recovering(
                    path.display().to_string(),
                    t,
                    &dir,
                    pikoc_driver::BuildOptions::default(),
                );
                assert!(c.types.is_some(), "{f} without {cut}..{end}");
            }
            cut += 151;
        }
    }
}

/// Completion at `‸` in `text` (the marker is removed): the items' labels, and the items.
fn complete_at(name: &str, text: &str, files: &[(&str, &str)]) -> (Vec<String>, Vec<Value>) {
    complete_with(name, text, files, json!({}))
}

/// As [`complete_at`], with the request's `context` (what triggered it).
fn complete_with(
    name: &str,
    text: &str,
    files: &[(&str, &str)],
    context: Value,
) -> (Vec<String>, Vec<Value>) {
    complete_from(name, text, files, context, init())
}

/// As [`complete_with`], after the client's `initialize` request `initialize`.
fn complete_from(
    name: &str,
    text: &str,
    files: &[(&str, &str)],
    context: Value,
    initialize: Value,
) -> (Vec<String>, Vec<Value>) {
    let dir = tmp(name);
    for (f, t) in files {
        let path = dir.join(f);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, t).unwrap();
    }
    let at = text.find('‸').expect("a cursor");
    let text = text.replace('‸', "");
    let line = text[..at].matches('\n').count();
    let character: usize = text[text[..at].rfind('\n').map_or(0, |i| i + 1)..at]
        .chars()
        .map(char::len_utf16)
        .sum();
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        initialize,
        open(&uri, &text),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/completion", "params": {
            "textDocument": { "uri": uri }, "position": { "line": line, "character": character },
            "context": context } }),
    ]);
    let r = response(&out, 2);
    assert_eq!(r["isIncomplete"], false);
    let items = r["items"].as_array().unwrap().clone();
    let labels = items
        .iter()
        .map(|i| i["label"].as_str().unwrap().to_string())
        .collect();
    (labels, items)
}

fn item<'a>(items: &'a [Value], label: &str) -> &'a Value {
    items
        .iter()
        .find(|i| i["label"] == label)
        .unwrap_or_else(|| panic!("no {label}: {items:#?}"))
}

const CLASSES: &str = "struct Point {\n  x: i32\n  /// The vertical position.\n  y: i32\n}\n\nclass Counter {\n  private secret = 1\n  public static zero(): Counter { new Counter() }\n  public get double(): i64 { secret * 2 }\n  public bump(by: i64): i64 {\n    secret += by\n    secret\n  }\n}\n\nenum Color { Red, Green }\n\nconst p = Point { x: 1, y: 2 }\nconst c = new Counter()\nconst xs = [1, 2]\nconst s = \"hi\"\n";

#[test]
fn completes_members() {
    let (l, items) = complete_at("members1", &format!("{CLASSES}p.‸\nprintln(1)\n"), &[]);
    assert_eq!(l, ["x", "y"]);
    let y = item(&items, "y");
    assert_eq!(y["kind"], 5);
    assert_eq!(y["detail"], "(field) Point.y: i32");
    assert_eq!(y["documentation"]["value"], "The vertical position.");

    // A partly typed name: the client filters, the server lists them all.
    let (l, items) = complete_at("members2", &format!("{CLASSES}println(c.bu‸)\n"), &[]);
    assert_eq!(
        l,
        ["double", "bump"],
        "private members aren't offered outside the class"
    );
    assert_eq!(item(&items, "bump")["kind"], 2);
    assert_eq!(
        item(&items, "bump")["detail"],
        "(method) Counter.bump(by: i64): i64"
    );
    assert_eq!(item(&items, "double")["kind"], 10);

    let inside = CLASSES.replace("    secret += by\n", "    this.‸\n    secret += by\n");
    let (l, _) = complete_at("members3", &inside, &[]);
    assert!(l.contains(&"secret".to_string()), "{l:?}");

    let (l, items) = complete_at("members4", &format!("{CLASSES}xs.‸\n"), &[]);
    for m in ["length", "push", "pop", "map", "filter"] {
        assert!(l.contains(&m.to_string()), "{m}: {l:?}");
    }
    assert!(
        item(&items, "map")["detail"]
            .as_str()
            .unwrap()
            .starts_with("(method) Array.map")
    );
    let (l, _) = complete_at("members5", &format!("{CLASSES}s.‸\n"), &[]);
    for m in ["length", "slice", "includes", "toString"] {
        assert!(l.contains(&m.to_string()), "{m}: {l:?}");
    }
}

#[test]
fn completes_statics_and_variants() {
    let (l, _) = complete_at("statics", &format!("{CLASSES}Counter.‸\n"), &[]);
    assert_eq!(l, ["zero"]);
    let (l, items) = complete_at("variants", &format!("{CLASSES}const k = Color.‸\n"), &[]);
    assert_eq!(l, ["Red", "Green"]);
    assert_eq!(item(&items, "Red")["kind"], 20);
}

#[test]
fn completes_names_in_scope() {
    let geo = "export struct Vec2 {\n  x: i32\n  y: i32\n}\n/// The dot product.\nexport function dot(a: Vec2, b: Vec2): i32 { a.x * b.x + a.y * b.y }\n";
    let text = "import { dot } from \"./geo\"\nimport * as geo from \"./geo\"\n\n/** Doubles. */\nfunction twice(n: i32): i32 { n * 2 }\n\nfunction f(n: i32): i32 {\n  const before = n\n  if (n > 0) {\n    const inner = 1\n  }\n  ‸\n  const after = 2\n  before\n}\nconst top = 1\n";
    let (l, items) = complete_at("scope", text, &[("geo.pi", geo)]);
    let has = |n: &str| l.iter().any(|x| x == n);
    for n in [
        "n", "before", "twice", "f", "top", "dot", "geo", "Error", "println", "i32", "const",
        "return",
    ] {
        assert!(has(n), "{n}: {l:?}");
    }
    for n in ["inner", "after", "__pikoc_cursor"] {
        assert!(!has(n), "{n} isn't in scope: {l:?}");
    }
    assert!(!l.iter().any(|x| x.starts_with("__")), "{l:?}");
    // Nearest first: the locals come before the file's declarations.
    let pos = |n: &str| l.iter().position(|x| x == n).unwrap();
    assert!(pos("before") < pos("twice") && pos("twice") < pos("Error"));
    assert_eq!(item(&items, "before")["kind"], 21);
    assert_eq!(item(&items, "n")["kind"], 6);
    assert_eq!(
        item(&items, "twice")["detail"],
        "function twice(n: i32): i32"
    );
    assert_eq!(item(&items, "twice")["documentation"]["value"], "Doubles.");
    assert_eq!(
        item(&items, "dot")["documentation"]["value"],
        "The dot product."
    );
    assert_eq!(item(&items, "geo")["kind"], 9);
    assert_eq!(
        item(&items, "println")["detail"],
        "function println(value?): void"
    );
    assert_eq!(item(&items, "Error")["kind"], 7);
}

#[test]
fn completes_imported_names() {
    let geo = "export struct Vec2 {\n  x: i32\n  y: i32\n}\nexport function dot(a: Vec2, b: Vec2): i32 { a.x * b.x }\nfunction helper(): i32 { 1 }\nexport const ORIGIN = 0\n";
    let (l, items) = complete_at(
        "imports",
        "import { d‸ } from \"./geo\"\n",
        &[("geo.pi", geo)],
    );
    assert_eq!(l, ["Vec2", "dot", "ORIGIN"]);
    assert_eq!(
        item(&items, "dot")["detail"],
        "function dot(a: Vec2, b: Vec2): i32 { a.x * b.x }"
    );
    assert_eq!(item(&items, "Vec2")["kind"], 22);
    let person = "export class Person {\n  constructor(public name: string) {}\n}\n";
    let (l, items) = complete_at(
        "imports_single",
        "import { ‸ } from './person'\n",
        &[("person.pi", person)],
    );
    assert_eq!(l, ["Person"]);
    assert_eq!(item(&items, "Person")["kind"], 7);
    let (l, _) = complete_at("imports_std", "import { ‸ } from \"std/path\"\n", &[]);
    assert!(l.iter().any(|x| x == "join"), "{l:?}");
}

#[test]
fn completes_module_paths() {
    // The standard library's modules, with their header comments.
    let (l, items) = complete_at("paths_std", "import { join } from \"std/p‸\"\n", &[]);
    for m in ["std/fs", "std/path", "std/process", "std/text"] {
        assert!(l.iter().any(|x| x == m), "no {m}: {l:?}");
    }
    for m in ["std/core", "std/tests", "std/greeting"] {
        assert!(!l.iter().any(|x| x == m), "{m}: {l:?}");
    }
    let fs = item(&items, "std/fs");
    assert_eq!(fs["kind"], 9);
    assert_eq!(fs["detail"], "standard library");
    let docs = fs["documentation"]["value"].as_str().unwrap();
    assert!(docs.starts_with("`std/fs`: the file system"), "{docs}");
    // The whole path between the quotes is replaced.
    let edit = &item(&items, "std/path")["textEdit"];
    assert_eq!(edit["newText"], "std/path");
    assert_eq!(
        edit["range"]["start"],
        json!({ "line": 0, "character": 22 })
    );
    assert_eq!(edit["range"]["end"], json!({ "line": 0, "character": 27 }));

    // The dependencies in project.json, also in a re-export and with single quotes.
    let manifest = r#"{
  "name": "acme/app",
  "workspace": ["libs/*"],
  "dependencies": {
    "acme/util": "^0.1.0",
    "padcom/router": { "git": "https://github.com/padcom/router", "tag": "v1.2.0" }
  },
  "devDependencies": { "acme/testkit": { "git": "https://example.com/testkit.git" } }
}"#;
    let util = r#"{ "name": "acme/util", "version": "0.1.0" }"#;
    let files = [
        ("project.json", manifest),
        ("libs/util/project.json", util),
        (
            "libs/util/index.pi",
            "// Small helpers.\n\nexport function id(n: int): int { n }\n",
        ),
    ];
    let (l, items) = complete_at("paths_deps", "export { id } from '‸'\n", &files);
    for m in ["acme/util", "padcom/router", "acme/testkit", "std/fs"] {
        assert!(l.iter().any(|x| x == m), "no {m}: {l:?}");
    }
    assert_eq!(item(&items, "acme/util")["detail"], "dependency: ^0.1.0");
    assert_eq!(
        item(&items, "padcom/router")["detail"],
        "dependency: https://github.com/padcom/router (tag v1.2.0)"
    );
    assert_eq!(
        item(&items, "acme/testkit")["detail"],
        "dev dependency: https://example.com/testkit.git"
    );
    assert_eq!(
        item(&items, "acme/util")["documentation"]["value"],
        "Small helpers."
    );

    // Elsewhere a quote or `/` doesn't complete anything; `.` still does.
    let slash = json!({ "triggerKind": 2, "triggerCharacter": "/" });
    let (l, _) = complete_with("paths_slash", "const x = 4 /‸\n", &[], slash);
    assert!(l.is_empty(), "{l:?}");
    let quote = json!({ "triggerKind": 2, "triggerCharacter": "\"" });
    let (l, _) = complete_with("paths_quote", "println(\"‸\")\n", &[], quote);
    assert!(l.is_empty(), "{l:?}");
    let (l, _) = complete_at("paths_word", "const from = 1\nconst s = \"‸\"\n", &[]);
    assert!(!l.iter().any(|x| x == "std/fs"), "{l:?}");
}

#[test]
fn completes_relative_module_paths() {
    let files = [
        ("geo.pi", "// Vectors.\nexport struct Vec2 { x: i32 }\n"),
        ("geo.test.pi", ""),
        ("notes.txt", ""),
        ("lib/index.pi", "// The library.\n"),
        ("lib/util.pi", ""),
        (".git/config.pi", ""),
    ];
    // After `./`: the modules and directories here (not this file, tests, or hidden ones).
    let (l, items) = complete_at("rel", "import { Vec2 } from \"./‸\"\n", &files);
    assert_eq!(l, ["./geo", "./lib", "./lib/"]);
    assert_eq!(item(&items, "./geo")["kind"], 9);
    assert_eq!(item(&items, "./geo")["documentation"]["value"], "Vectors.");
    assert_eq!(
        item(&items, "./lib")["documentation"]["value"],
        "The library."
    );
    let folder = item(&items, "./lib/");
    assert_eq!(folder["kind"], 19);
    assert_eq!(folder["command"]["command"], "editor.action.triggerSuggest");
    // Inside a directory, and the whole path is replaced.
    let (l, items) = complete_at("rel_sub", "import { f } from \"./lib/u‸\"\n", &files);
    assert_eq!(l, ["./lib/index", "./lib/util"]);
    let edit = &item(&items, "./lib/util")["textEdit"];
    assert_eq!(edit["range"]["start"]["character"], 19);
    assert_eq!(edit["range"]["end"]["character"], 26);
    // `.` offers the two directories to start from, `../` the parent's entries.
    let (l, _) = complete_at("rel_dot", "import { f } from '.‸'\n", &files);
    assert_eq!(l[..2], ["./", "../"]);
    let (l, _) = complete_at("rel_up", "import { f } from \"../‸\"\n", &files);
    // (The test's own directory, seen from its parent.)
    let own = format!("../pikoc-lsp-{}-rel_up/", std::process::id());
    assert!(l.contains(&own), "{l:?}");
    // An empty path also offers the modules next to this one, after std and packages.
    let (l, _) = complete_at("rel_empty", "import { f } from \"‸\"\n", &files);
    assert!(l.iter().any(|x| x == "std/fs"), "{l:?}");
    assert!(l.iter().any(|x| x == "./geo"), "{l:?}");
    assert!(!l.iter().any(|x| x == "./lib/"), "{l:?}");
}

#[test]
fn completes_members_before_an_existing_name() {
    // An interface-typed value, with the cursor between `.` and a name already there.
    let base = "interface Speakable { speak(s: string): string }\nclass Person implements Speakable {\n  public speak(s: string): string { s }\n}\nconst x: Speakable = new Person()\n";
    for tail in ["x.‸speak('...')\n", "println(x.sp‸eak(\"...\"))\n", "x.‸\n"] {
        let (l, items) = complete_at("before_name", &format!("{base}{tail}"), &[]);
        assert_eq!(l, ["speak"], "{tail}");
        assert_eq!(
            item(&items, "speak")["detail"],
            "(method) Speakable.speak(s: string): string"
        );
    }
}

fn pos_of(text: &str, needle: &str, n: usize, skip: usize) -> Value {
    let offset = text
        .match_indices(needle)
        .nth(n)
        .unwrap_or_else(|| panic!("no {needle}"))
        .0
        + skip;
    let line = text[..offset].matches('\n').count();
    let character = offset - text[..offset].rfind('\n').map_or(0, |i| i + 1);
    json!({ "line": line, "character": character })
}

/// Applies one file's text edits.
fn apply(text: &str, edits: &Value) -> String {
    let mut es: Vec<(usize, usize, String)> = edits
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            let o = |p: &Value| {
                offset_of(
                    text,
                    p["line"].as_u64().unwrap() as usize,
                    p["character"].as_u64().unwrap() as usize,
                )
                .unwrap() as usize
            };
            (
                o(&e["range"]["start"]),
                o(&e["range"]["end"]),
                e["newText"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    es.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut out = text.to_string();
    for (s, e, t) in es {
        out.replace_range(s..e, &t);
    }
    out
}

/// Renames at the `n`th `needle` (+`skip`) of `main.pi` (open, the other `files` on disk):
/// the edit by file name, or the error message.
fn rename_at(
    name: &str,
    main: &str,
    files: &[(&str, &str)],
    needle: (&str, usize, usize),
    new_name: &str,
) -> Result<BTreeMap<String, String>, String> {
    let dir = tmp(name);
    for (f, t) in files {
        let p = dir.join(f);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, t).unwrap();
    }
    std::fs::write(dir.join("main.pi"), main).unwrap();
    let uri = path_to_uri(&dir.join("main.pi"));
    let pos = pos_of(main, needle.0, needle.1, needle.2);
    let out = session(vec![
        init(),
        open(&uri, main),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {
            "textDocument": { "uri": uri }, "position": pos, "newName": new_name } }),
    ]);
    let m = out.iter().find(|m| m["id"] == 2).unwrap();
    if let Some(e) = m.get("error") {
        return Err(e["message"].as_str().unwrap().to_string());
    }
    let canon = dir.canonicalize().unwrap();
    let mut texts = BTreeMap::new();
    for (u, edits) in m["result"]["changes"].as_object().unwrap() {
        let p = uri_to_path(u).unwrap().canonicalize().unwrap();
        let rel = p.strip_prefix(&canon).unwrap().display().to_string();
        let before = if rel == "main.pi" {
            main.to_string()
        } else {
            std::fs::read_to_string(&p).unwrap()
        };
        texts.insert(rel, apply(&before, edits));
    }
    Ok(texts)
}

#[test]
fn renames_locals_and_parameters() {
    let main = "function f(n: i32): i32 {\n  let total = n\n  total += n\n  total\n}\nconst total = 1\nprintln(f(total))\n";
    let r = rename_at("rename_local", main, &[], ("total", 1, 0), "sum").unwrap();
    assert_eq!(
        r["main.pi"],
        "function f(n: i32): i32 {\n  let sum = n\n  sum += n\n  sum\n}\nconst total = 1\nprintln(f(total))\n"
    );
    let r = rename_at("rename_param", main, &[], ("n: i32", 0, 0), "k").unwrap();
    assert_eq!(
        r["main.pi"],
        "function f(k: i32): i32 {\n  let total = k\n  total += k\n  total\n}\nconst total = 1\nprintln(f(total))\n"
    );
}

#[test]
fn renames_across_the_projects_modules() {
    let geo = "export struct Vec2 {\n  x: i32\n  y: i32\n}\nexport function dot(a: Vec2, b: Vec2): i32 { a.x * b.x + a.y * b.y }\n";
    // (`lib/other.pi` imports `geo` too, but isn't imported by `main.pi`.)
    let other =
        "import { dot, Vec2 } from \"../geo\"\nconst v = Vec2 { x: 1, y: 1 }\nprintln(dot(v, v))\n";
    let main = "import { dot, Vec2 } from \"./geo\"\nconst v = Vec2 { x: 2, y: 3 }\nprintln(dot(v, v) + v.x)\n";
    let files = [
        ("geo.pi", geo),
        ("lib/other.pi", other),
        ("project.json", "{}"),
    ];
    let r = rename_at("rename_modules", main, &files, ("dot(v", 0, 0), "inner").unwrap();
    assert_eq!(r.len(), 3, "{r:#?}");
    assert!(
        r["geo.pi"].contains("export function inner(a: Vec2"),
        "{}",
        r["geo.pi"]
    );
    assert_eq!(r["main.pi"], main.replace("dot", "inner"));
    assert_eq!(r["lib/other.pi"], other.replace("dot", "inner"));
    // A field: its declaration, literals and member access, in every module.
    let r = rename_at("rename_field", main, &files, ("v.x", 0, 2), "first").unwrap();
    assert_eq!(
        r["geo.pi"],
        geo.replace("  x: i32", "  first: i32")
            .replace("a.x * b.x", "a.first * b.first")
    );
    assert_eq!(
        r["main.pi"],
        main.replace("{ x: 2", "{ first: 2")
            .replace("v.x", "v.first")
    );
    assert_eq!(r["lib/other.pi"], other.replace("{ x: 1", "{ first: 1"));
}

#[test]
fn renames_methods_with_their_family() {
    let main = "interface Speakable { speak(s: string): string }\nclass Person implements Speakable {\n  public speak(s: string): string { s }\n}\nclass Loud extends Person {\n  public override speak(s: string): string { s }\n}\nclass Other {\n  public speak(): string { \"\" }\n}\nconst x: Speakable = new Person()\nprintln(x.speak(\"a\") + new Loud().speak(\"b\") + new Other().speak())\n";
    let r = rename_at("rename_method", main, &[], ("speak", 1, 0), "say").unwrap();
    assert_eq!(
        r["main.pi"],
        main.replacen("speak", "say", 3)
            .replace("x.speak", "x.say")
            .replace("Loud().speak", "Loud().say"),
        "`Other.speak` isn't related"
    );
}

#[test]
fn renames_shorthand_fields() {
    let main = "struct P {\n  x: i32\n}\nconst x = 1\nconst p = P { x }\nprintln(p.x + x)\n";
    let r = rename_at("rename_short1", main, &[], ("p.x", 0, 2), "px").unwrap();
    assert_eq!(
        r["main.pi"],
        "struct P {\n  px: i32\n}\nconst x = 1\nconst p = P { px: x }\nprintln(p.px + x)\n"
    );
    let r = rename_at("rename_short2", main, &[], ("+ x", 0, 2), "v").unwrap();
    assert_eq!(
        r["main.pi"],
        "struct P {\n  x: i32\n}\nconst v = 1\nconst p = P { x: v }\nprintln(p.x + v)\n"
    );
}

#[test]
fn refuses_what_cant_be_renamed() {
    let main = "const e = new Error(\"x\")\nprintln(e.message)\nconst n = 1\n";
    let err = |needle, new| rename_at("rename_refuse", main, &[], needle, new).unwrap_err();
    assert!(err(("Error", 0, 0), "Oops").contains("core library"));
    assert!(err(("message", 0, 0), "msg").contains("core library"));
    assert!(err(("println", 0, 0), "p").contains("built in"));
    assert!(err(("n = 1", 0, 0), "while").contains("keyword"));
    assert!(err(("n = 1", 0, 0), "1x").contains("isn't a name"));
    // `prepareRename`: the name's range and text.
    let dir = tmp("prepare");
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, main),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/prepareRename", "params": {
            "textDocument": { "uri": uri }, "position": pos_of(main, "e.message", 0, 0) } }),
    ]);
    let r = response(&out, 2);
    assert_eq!(r["placeholder"], "e");
    assert_eq!(r["range"]["start"], json!({ "line": 1, "character": 8 }));
}

#[test]
fn renames_imported_names_but_not_their_aliases() {
    let lib = "export function foo(a: int): int { return a }\nexport default function dflt(): int { return 1 }\n";
    let main = "import { foo as q } from \"./lib\"\nimport d from \"./lib\"\nprintln(q(5) + d())\n";
    let files = [("lib.pi", lib), ("project.json", "{}")];
    let r = rename_at("rename_alias", main, &files, ("foo", 0, 0), "bar").unwrap();
    assert_eq!(r["lib.pi"], lib.replace("foo", "bar"));
    assert_eq!(r["main.pi"], main.replace("foo", "bar"));
}

#[test]
fn renames_a_getter_with_its_setter() {
    let main = "class A {\n  private v: int = 1\n  public get p(): int { return v }\n  public set p(x: int) { v = x }\n}\nconst a = new A()\na.p = 4\na.p += 1\nprintln(a.p)\n";
    let r = rename_at("rename_getter", main, &[], ("p()", 0, 0), "size").unwrap();
    assert_eq!(
        r["main.pi"],
        main.replace(" p(", " size(").replace("a.p", "a.size")
    );
}

/// Uses the index doesn't have, and names that are taken: refused, not half renamed.
#[test]
fn refuses_renames_that_break_the_project() {
    let main = "function f(a: int, b: int): int { return a - b }\nenum E { Aa(r: int), Bb }\nconst e = E.Aa(r: 1)\nprintln(match (e) { Aa { r } => r, Bb => 0 } + f(5, b: 1))\n";
    let err = |needle, new| rename_at("rename_breaks", main, &[], needle, new).unwrap_err();
    assert!(err(("b: int", 0, 0), "c").contains("would break main.pi"));
    assert!(err(("Aa(r: int", 0, 0), "Cc").contains("would break main.pi"));
    assert!(err(("f(a", 0, 0), "e").contains("would break main.pi"));
}

/// A module's own diagnostics stay when a document that imports it is checked after it.
#[test]
fn importers_leave_a_modules_warnings() {
    let dir = tmp("importer_warnings");
    let lib = "const unused = 1\nexport function f(): int { return 1 }\n";
    let main = "import { f } from \"./lib\"\nprintln(f())\n";
    std::fs::write(dir.join("lib.pi"), lib).unwrap();
    let (l, m) = (
        path_to_uri(&dir.join("lib.pi")),
        path_to_uri(&dir.join("main.pi")),
    );
    let change = |text: &str| {
        json!({ "jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": { "uri": l, "version": 2 }, "contentChanges": [{ "text": text }] } })
    };
    let hover = |id: i32| {
        json!({ "jsonrpc": "2.0", "id": id, "method": "textDocument/hover", "params": {
            "textDocument": { "uri": m }, "position": { "line": 1, "character": 8 } } })
    };
    let out = session(vec![
        init(),
        open(&l, lib),
        open(&m, main),
        hover(2),
        change(&lib.replace("return 1", "return \"\"")),
        hover(3),
        change(lib),
        hover(4),
    ]);
    let last = |uri: &str| {
        out.iter()
            .rfind(|m| m["params"]["uri"] == uri)
            .map(|m| m["params"]["diagnostics"].clone())
            .unwrap()
    };
    let lib = last(&l);
    assert_eq!(lib.as_array().unwrap().len(), 1, "{lib}");
    assert!(lib[0]["message"].as_str().unwrap().contains("never used"));
    assert_eq!(last(&m), json!([]));
}

#[test]
fn formats_as_pikoc_fmt_does() {
    let dir = tmp("format_blank");
    std::fs::write(
        dir.join("project.json"),
        r#"{ "lint": { "blankLines": true } }"#,
    )
    .unwrap();
    let text = "function f(x: int): int {\n  const y = x\n  if (y > 2) {\n    return 1\n  }\n  return y\n}\n";
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, text),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/formatting", "params": {
            "textDocument": { "uri": uri } } }),
    ]);
    assert_eq!(
        response(&out, 2)[0]["newText"],
        "function f(x: int): int {\n  const y = x\n\n  if (y > 2) {\n    return 1\n  }\n\n  return y\n}\n"
    );
}

#[test]
fn document_symbols() {
    let text = "struct Point {\n  x: i32\n  y: i32\n}\nclass Counter {\n  count = 0\n  constructor() {}\n  public get double(): i64 { count * 2 }\n  public bump() { count++ }\n}\nenum Color { Red, Green }\ntype Meters = f64\nfunction f(): i32 { 1 }\nconst [a, b] = [1, 2]\nlet broken = \n";
    let dir = tmp("symbols");
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&uri, text),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/documentSymbol", "params": {
            "textDocument": { "uri": uri } } }),
    ]);
    let r = response(&out, 2).as_array().unwrap().clone();
    let names: Vec<(&str, u64)> = r
        .iter()
        .map(|s| (s["name"].as_str().unwrap(), s["kind"].as_u64().unwrap()))
        .collect();
    assert_eq!(
        names,
        [
            ("Point", 23),
            ("Counter", 5),
            ("Color", 10),
            ("Meters", 26),
            ("f", 12),
            ("a", 14),
            ("b", 14),
            ("broken", 13)
        ]
    );
    let kids = |i: usize| -> Vec<(String, u64)> {
        r[i]["children"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| {
                (
                    s["name"].as_str().unwrap().to_string(),
                    s["kind"].as_u64().unwrap(),
                )
            })
            .collect()
    };
    assert_eq!(kids(0), [("x".into(), 8), ("y".into(), 8)]);
    assert_eq!(
        kids(1),
        [
            ("count".into(), 8),
            ("constructor".into(), 9),
            ("double".into(), 7),
            ("bump".into(), 6)
        ]
    );
    assert_eq!(kids(2), [("Red".into(), 22), ("Green".into(), 22)]);
    // Ranges: the declaration; the selection: its name.
    assert_eq!(
        r[4]["selectionRange"]["start"],
        json!({ "line": 12, "character": 9 })
    );
    assert_eq!(
        r[4]["range"]["start"],
        json!({ "line": 12, "character": 0 })
    );
}

#[test]
fn methods_inherit_doc_comments() {
    let text = "interface Speakable {\n  /** Says something. */\n  speak(s: string): string\n  /** Waves. */\n  wave(): void\n}\nclass Person implements Speakable {\n  public speak(s: string): string { s }\n  /// Waves twice.\n  public wave() {}\n}\nclass Loud extends Person {\n  public override speak(s: string): string { s }\n}\nconst p = new Person()\nconst l = new Loud()\nprintln(p.speak(\"a\") + l.speak(\"b\"))\np.wave()\n";
    let dir = tmp("inherit_docs");
    let uri = path_to_uri(&dir.join("main.pi"));
    let h = |id, needle, n| at(id, "textDocument/hover", &uri, text, needle, n, 0);
    let out = session(vec![
        init(),
        open(&uri, text),
        h(2, "speak", 3),
        h(3, "speak", 4),
        h(4, "wave", 2),
    ]);
    // An implementation and an override (through its base class) show the interface's docs.
    assert_eq!(
        hover_text(&out, 2),
        "```pikoc\n(method) Person.speak(s: string): string\n```\n\nSays something."
    );
    assert_eq!(
        hover_text(&out, 3),
        "```pikoc\n(method) Loud.speak(s: string): string\n```\n\nSays something."
    );
    // Its own docs win.
    assert_eq!(
        hover_text(&out, 4),
        "```pikoc\n(method) Person.wave(): void\n```\n\nWaves twice."
    );
    // Completion shows them too.
    let (_, items) = complete_at("inherit_docs_c", &format!("{text}p.‸\n"), &[]);
    assert_eq!(
        item(&items, "speak")["documentation"]["value"],
        "Says something."
    );
}

#[test]
fn lint_warnings() {
    let dir = tmp("lint");
    std::fs::write(
        dir.join("project.json"),
        r#"{ "lint": { "blankLines": true, "speed": 1 } }"#,
    )
    .unwrap();
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "const my_value = 1\nconst other = 2\nif (other > 1) { println(other) }\n";
    let out = session(vec![init(), open(&uri, text)]);
    let d = diags_for(&out, &uri);
    let list = d.last().unwrap()["params"]["diagnostics"]
        .as_array()
        .unwrap();
    let got: Vec<(String, u64, u64)> = list
        .iter()
        .map(|d| {
            (
                d["code"].as_str().unwrap_or("").to_string(),
                d["severity"].as_u64().unwrap(),
                d["range"]["start"]["line"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        got,
        [
            ("".to_string(), 2, 0), // the configuration's unknown rule
            ("W0001".to_string(), 2, 0),
            ("W0002".to_string(), 2, 0),
            ("W0004".to_string(), 2, 2),
        ],
        "{list:#?}"
    );
    assert!(
        list[0]["message"]
            .as_str()
            .unwrap()
            .contains("unknown rule `speed`")
    );
}

#[test]
fn definition_of_an_implementation_goes_to_the_interface() {
    let text = "interface Speakable {\n  speak(): string\n}\ninterface Named {\n  speak(): string\n}\nclass Person implements Speakable, Named {\n  public speak(): string { \"hi\" }\n}\nclass Loud extends Person {\n  public override speak(): string { \"HI\" }\n}\nclass Plain {\n  public speak(): string { \"\" }\n}\nconst p = new Person()\nprintln(p.speak() + new Plain().speak())\n";
    let dir = tmp("def_super");
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, n| at(id, "textDocument/definition", &uri, text, "speak", n, 0);
    let out = session(vec![
        init(),
        open(&uri, text),
        d(2, 2),
        d(3, 3),
        d(4, 4),
        d(5, 5),
    ]);
    // `Person.speak` implements both interfaces' `speak`.
    let r = response(&out, 2)
        .as_array()
        .unwrap_or_else(|| panic!("{out:#?}"))
        .clone();
    let lines: Vec<u64> = r
        .iter()
        .map(|l| l["range"]["start"]["line"].as_u64().unwrap())
        .collect();
    assert_eq!(lines, [1, 4]);
    // An override: what it overrides.
    assert_eq!(def_line(&out, 3).1, 7);
    // A method that implements nothing: itself.
    assert_eq!(def_line(&out, 4).1, 13);
    // A call: the implementation that runs.
    assert_eq!(def_line(&out, 5).1, 7);
}

#[test]
fn implementations_across_the_project() {
    let dir = tmp("impls");
    let shapes = "/** A shape. */\nexport interface Shape {\n  area(): f64\n}\n";
    let circle = "import { Shape } from \"./shapes\"\nexport class Circle implements Shape {\n  constructor(public r: f64) {}\n  public area(): f64 { 3.14 * r * r }\n}\n";
    let square = "import { Shape } from \"./shapes\"\nexport class Square implements Shape {\n  constructor(public s: f64) {}\n  public area(): f64 { s * s }\n}\nexport class Tile extends Square {\n  public override area(): f64 { 1.0 }\n}\n";
    for (f, t) in [
        ("shapes.pi", shapes),
        ("circle.pi", circle),
        ("square.pi", square),
        ("project.json", "{}"),
    ] {
        std::fs::write(dir.join(f), t).unwrap();
    }
    // (`main.pi` imports neither implementation.)
    let main = "import { Shape } from \"./shapes\"\nclass Res implements Disposable {\n  public dispose() {}\n}\nfunction total(s: Shape): f64 { s.area() }\nusing r = new Res()\n";
    let uri = path_to_uri(&dir.join("main.pi"));
    let i = |id, needle, n| at(id, "textDocument/implementation", &uri, main, needle, n, 0);
    let out = session(vec![
        init(),
        open(&uri, main),
        i(2, "Shape", 1),      // the interface
        i(3, "area", 0),       // a method through an interface value
        i(4, "Disposable", 0), // a core library interface
        i(5, "total", 0),      // a function: nothing
    ]);
    let found = |id| -> Vec<(String, u64)> {
        let mut v: Vec<(String, u64)> = response(&out, id)
            .as_array()
            .unwrap_or_else(|| panic!("{id}: {out:#?}"))
            .iter()
            .map(|l| {
                let p = uri_to_path(l["uri"].as_str().unwrap()).unwrap();
                (
                    p.file_name().unwrap().to_string_lossy().to_string(),
                    l["range"]["start"]["line"].as_u64().unwrap(),
                )
            })
            .collect();
        v.sort();
        v
    };
    assert_eq!(
        found(2),
        [
            ("circle.pi".into(), 1),
            ("square.pi".into(), 1),
            ("square.pi".into(), 5)
        ]
    );
    assert_eq!(
        found(3),
        [
            ("circle.pi".into(), 3),
            ("square.pi".into(), 3),
            ("square.pi".into(), 6)
        ]
    );
    // (The core library's own implementations are listed too: `WatchHandle`, `EffectScope`.)
    let disposables = found(4);
    assert!(
        disposables.contains(&("main.pi".into(), 1)),
        "{disposables:?}"
    );
    assert!(
        disposables
            .iter()
            .all(|(f, _)| f == "main.pi" || f == "reactive.pi"),
        "{disposables:?}"
    );
    assert!(response(&out, 5).is_null());
}

/// Names a module exports under another name (`std/meta`'s `export { __ClassDecl as
/// ClassDecl }`) have hovers, under the public names; so do static members (`ast.string`),
/// `reflect.typeOf`, and the code of decorator functions.
#[test]
fn hover_exported_aliases_and_decorators() {
    let dir = tmp("meta-hover");
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "import { ClassDecl, ast } from \"std/meta\"\nimport { reflect } from \"std/reflect\"\nfunction f(c: ClassDecl): string { c.addMethod(ast.string(c.name)); c.name }\ndecorator function mark(c: ClassDecl) { c.addField(\"x = 1\") }\n@mark\nclass A {}\nprintln(reflect.typeOf(new A()).name)\nconst t = reflect.typeOf(new A())\nprintln(t.fields.length)\n";
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, text, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, text),
        h(2, "ClassDecl", 0, 0),
        h(3, "ClassDecl", 1, 0),
        h(4, "addMethod", 0, 0),
        h(5, "ast", 1, 0),
        h(6, "ast.string", 0, 4),
        h(7, "typeOf", 0, 0),
        h(8, "fields", 0, 0),
        h(9, "addField", 0, 0),
        h(10, "ClassDecl", 2, 0),
    ]);
    let t = |id| hover_text(&out, id);
    assert!(
        t(2).starts_with("```pikoc\nclass ClassDecl\n```\n\nA decorated class"),
        "{}",
        t(2)
    );
    assert_eq!(t(3), t(2));
    assert!(
        t(4).starts_with(
            "```pikoc\n(method) ClassDecl.addMethod(code: string): void\n```\n\nAdds a method"
        ),
        "{}",
        t(4)
    );
    assert!(
        t(5).starts_with("```pikoc\nclass ast\n```\n\nThe AST builder"),
        "{}",
        t(5)
    );
    assert!(
        t(6).starts_with("```pikoc\n(method) ast.string(s: string): string\n```"),
        "{}",
        t(6)
    );
    assert!(
        t(7).starts_with("```pikoc\nclass reflect\n```\n\n`reflect.typeOf(value)`"),
        "{}",
        t(7)
    );
    assert!(
        t(8).starts_with("```pikoc\n(field) TypeInfo.fields: Field<T>[]\n```"),
        "{}",
        t(8)
    );
    // Inside a decorator function.
    assert!(
        t(9).starts_with("```pikoc\n(method) ClassDecl.addField("),
        "{}",
        t(9)
    );
    assert_eq!(t(10), t(2));
    // Kept for the index, the decorator isn't reported twice or as unused.
    let diags: Vec<&Value> = out
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .flat_map(|m| m["params"]["diagnostics"].as_array().unwrap())
        .filter(|v| v["code"] != "W0006")
        .collect();
    assert!(diags.is_empty(), "{diags:#?}");
}

/// Built-in functions (`println`, …) have hovers with their documentation, and no declaration.
#[test]
fn builtin_functions_have_docs() {
    let dir = tmp("builtins");
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "print(1)\nprintln(\"a\")\nassert(true, \"x\")\nfunction f(): never { panic(\"no\") }\nconst xs = [1]\nxs.push(2)\nprintln(xs.length)\nprintln(\"ab\".length)\n";
    let h = |id, needle| at(id, "textDocument/hover", &uri, text, needle, 0, 0);
    let out = session(vec![
        init(),
        open(&uri, text),
        h(2, "print("),
        h(3, "println"),
        h(4, "assert"),
        h(5, "panic"),
        at(6, "textDocument/definition", &uri, text, "println", 0, 0),
        h(7, "push"),
        h(8, "length"),
        at(9, "textDocument/hover", &uri, text, "length", 1, 0),
    ]);
    let t = |id| hover_text(&out, id);
    assert!(
        t(2).starts_with(
            "```pikoc\nfunction print(value): void\n```\n\nWrites `value`'s string form"
        ),
        "{}",
        t(2)
    );
    assert!(
        t(3).starts_with("```pikoc\nfunction println(value?): void\n```\n\nWrites"),
        "{}",
        t(3)
    );
    assert!(t(4).contains("Panics when `cond` is false"), "{}", t(4));
    assert!(
        t(5).starts_with("```pikoc\nfunction panic(message: string): never\n```"),
        "{}",
        t(5)
    );
    assert_eq!(response(&out, 6), &Value::Null);
    // Members of built-in types the type checker implements.
    assert!(
        t(7).starts_with("```pikoc\n(method) Array.push(...values: T): void\n```\n\nAppends"),
        "{}",
        t(7)
    );
    assert!(t(8).contains("How many elements"), "{}", t(8));
    assert!(t(9).contains("How many code points"), "{}", t(9));
}

/// Spec §16: reactive bindings say so, with their cell type; their uses show the same.
#[test]
fn hover_on_reactive_bindings() {
    let dir = tmp("reactive");
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "reactive count = 0\nconst doubled = computed(() => count * 2)\nclass Box {\n  public reactive size = 1\n  constructor() {}\n}\nfunction f(c: Reactive<int>) {\n  c += 1\n}\ncount = 2\n";
    let h = |id, needle, n| at(id, "textDocument/hover", &uri, text, needle, n, 0);
    let out = session(vec![
        init(),
        open(&uri, text),
        h(2, "count", 0),
        h(3, "doubled", 0),
        h(4, "size", 0),
        at(5, "textDocument/hover", &uri, text, "(c:", 0, 1),
        h(6, "count", 2),
    ]);
    assert_eq!(
        hover_text(&out, 2),
        "```pikoc\nreactive count: Reactive<i64>\n```"
    );
    assert_eq!(
        hover_text(&out, 3),
        "```pikoc\nreactive doubled: Reactive<i64>\n```"
    );
    assert_eq!(
        hover_text(&out, 4),
        "```pikoc\n(field) Box.size: Reactive<i64>\n```"
    );
    assert_eq!(
        hover_text(&out, 5),
        "```pikoc\n(parameter) c: Reactive<i64>\n```"
    );
    assert_eq!(
        hover_text(&out, 6),
        "```pikoc\nreactive count: Reactive<i64>\n```"
    );
}

/// Enum variant uses (#81): `Shape.Circle` in an expression and in a pattern go to the variant
/// (and hover shows it), the enum name before it to the enum.
#[test]
fn enum_variant_uses() {
    const SRC: &str = r#"enum Shape {
  Circle(r: f64),
  Square
}
const s = Shape.Circle(r: 1.0)
const t = Shape.Square
const n = match (s) {
  Shape.Circle(r) => 1,
  Shape.Square => 2,
}
println(`${n} ${t == Shape.Square}`)
"#;
    let dir = tmp("variants");
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, SRC, needle, n, skip);
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, SRC, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, SRC),
        d(2, "Shape.Circle", 0, 6), // the variant in an expression
        d(3, "Shape.Square", 0, 6), // a unit variant
        d(4, "Shape.Circle", 1, 6), // in a pattern
        d(5, "Shape.Square", 1, 6), // a unit variant in a pattern
        d(6, "Shape.Circle", 0, 1), // the enum's name
        h(7, "Shape.Circle", 0, 6),
    ]);
    let l = |id| {
        let (u, line, ch) = def_line(&out, id);
        assert_eq!(u, uri);
        (line, ch)
    };
    assert_eq!(l(2), (1, 2));
    assert_eq!(l(3), (2, 2));
    assert_eq!(l(4), (1, 2));
    assert_eq!(l(5), (2, 2));
    assert_eq!(l(6), (0, 5));
    assert!(
        hover_text(&out, 7).contains("Shape.Circle"),
        "{}",
        hover_text(&out, 7)
    );
}

/// Type parameters (#81): a use of `T` goes to its declaration (a function's, a class's), and
/// hovering it says what it is.
#[test]
fn type_parameters() {
    const SRC: &str = r#"function first<T>(xs: T[]): T {
  return xs[0]
}
class Box<V> {
  value: V
  constructor(v: V) { this.value = v }
  public get(): V { return this.value }
}
println(`${first([1, 2])} ${new Box<i32>(3).get()}`)
"#;
    let dir = tmp("tparams");
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, SRC, needle, n, skip);
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, SRC, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, SRC),
        d(2, "T[]", 0, 0),      // a parameter's type
        d(3, "): T", 0, 3),     // the return type
        d(4, "value: V", 0, 7), // a field's type
        d(5, "(): V", 0, 4),    // a method's return type
        h(6, "T[]", 0, 0),
    ]);
    let l = |id| {
        let (u, line, ch) = def_line(&out, id);
        assert_eq!(u, uri);
        (line, ch)
    };
    assert_eq!(l(2), (0, 15));
    assert_eq!(l(3), (0, 15));
    assert_eq!(l(4), (3, 10));
    assert_eq!(l(5), (3, 10));
    assert!(
        hover_text(&out, 6).contains("type parameter"),
        "{}",
        hover_text(&out, 6)
    );
}

/// `this` (#81) goes to its class (or enum), and hovering it shows that type, not the method
/// whose name its binding borrows.
#[test]
fn this_goes_to_its_type() {
    const SRC: &str = r#"class Counter {
  count = 0
  public bump(): i64 {
    this.count += 1
    return this.count
  }
}
enum Dir {
  Up,
  Down
  public flip(): Dir { return if (this == Dir.Up) Dir.Down else Dir.Up }
}
println(`${new Counter().bump()} ${Dir.Up.flip() == Dir.Down}`)
"#;
    let dir = tmp("this");
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, SRC, needle, n, skip);
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, SRC, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, SRC),
        d(2, "this.count", 0, 0),
        d(3, "this ==", 0, 0),
        h(4, "this.count", 1, 0),
    ]);
    let l = |id| {
        let (u, line, ch) = def_line(&out, id);
        assert_eq!(u, uri);
        (line, ch)
    };
    assert_eq!(l(2), (0, 6));
    assert_eq!(l(3), (7, 5));
    let hv = hover_text(&out, 4);
    assert!(hv.contains("class Counter"), "{hv}");
    // Renaming the class leaves `this` alone; renaming at `this` isn't a rename of the class.
    let r = rename_at("rename_this", SRC, &[], ("Counter", 0, 0), "Tally").unwrap();
    assert!(r["main.pi"].contains("class Tally") && r["main.pi"].contains("this.count += 1"));
    assert!(r["main.pi"].contains("new Tally()"));
    let e = rename_at("rename_at_this", SRC, &[], ("this.count", 0, 0), "Tally").unwrap_err();
    assert!(e.contains("`this` is a keyword"), "{e}");
}

/// `ns.f`, `ns.Type` and `ns.Enum.Variant` through `import * as ns` (#81): definition goes to
/// the module's declaration.
#[test]
fn namespace_members() {
    let dir = tmp("namespaces");
    let geo = "export struct Vec2 {\n  x: i32\n  y: i32\n}\nexport function dot(a: Vec2, b: Vec2): i32 { a.x * b.x + a.y * b.y }\nexport const ORIGIN: Vec2 = Vec2 { x: 0, y: 0 }\nexport enum Axis {\n  X,\n  Y\n}\n";
    std::fs::write(dir.join("geo.pi"), geo).unwrap();
    let geo_uri = path_to_uri(&dir.join("geo.pi").canonicalize().unwrap());
    let main = "import * as geo from \"./geo\"\nconst v: geo.Vec2 = geo.ORIGIN\nconst a: geo.Axis = geo.Axis.X\nprintln(`${geo.dot(v, v)} ${a == geo.Axis.Y}`)\n";
    let uri = path_to_uri(&dir.join("main.pi"));
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, main, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, main),
        d(2, "geo.Vec2", 0, 4),   // a type
        d(3, "geo.ORIGIN", 0, 4), // a constant
        d(4, "geo.dot", 0, 4),    // a function
        d(5, "geo.Axis", 0, 4),   // an enum type
        d(6, "Axis.X", 0, 5),     // a variant through the namespace
    ]);
    let canon = |u: String| path_to_uri(&uri_to_path(&u).unwrap().canonicalize().unwrap());
    let l = |id| {
        let (u, line, ch) = def_line(&out, id);
        (canon(u), line, ch)
    };
    assert_eq!(l(2), (geo_uri.clone(), 0, 14));
    assert_eq!(l(3), (geo_uri.clone(), 5, 13));
    assert_eq!(l(4), (geo_uri.clone(), 4, 16));
    assert_eq!(l(5), (geo_uri.clone(), 6, 12));
    assert_eq!(l(6), (geo_uri.clone(), 7, 2));
}

/// Renaming in destructuring patterns and `export { a }` lists (#81): a shorthand field
/// (`{ x }`) keeps the field it reads (`{ x: ex }`), and an export list follows its binding.
#[test]
fn renames_in_destructuring_and_export_lists() {
    let main = "const [a, b] = [1, 2]\nconst { x, y: w } = { x: 3, y: 4 }\nprintln(`${a} ${b} ${x} ${w}`)\nexport { a }\n";
    let ok = |needle, new: &str| {
        rename_at("rename_destr", main, &[], needle, new).unwrap()["main.pi"].clone()
    };
    assert_eq!(
        ok(("a", 0, 0), "first"),
        "const [first, b] = [1, 2]\nconst { x, y: w } = { x: 3, y: 4 }\nprintln(`${first} ${b} ${x} ${w}`)\nexport { first }\n"
    );
    assert_eq!(
        ok(("a }", 0, 0), "first"),
        "const [first, b] = [1, 2]\nconst { x, y: w } = { x: 3, y: 4 }\nprintln(`${first} ${b} ${x} ${w}`)\nexport { first }\n"
    );
    assert_eq!(
        ok(("x", 0, 0), "ex"),
        "const [a, b] = [1, 2]\nconst { x: ex, y: w } = { x: 3, y: 4 }\nprintln(`${a} ${b} ${ex} ${w}`)\nexport { a }\n"
    );
    assert_eq!(
        ok(("w", 0, 0), "dub"),
        "const [a, b] = [1, 2]\nconst { x, y: dub } = { x: 3, y: 4 }\nprintln(`${a} ${b} ${x} ${dub}`)\nexport { a }\n"
    );
    // In a function: locals.
    let main = "struct P {\n  x: i32\n}\nfunction f(p: P): i32 {\n  const { x } = p\n  return x\n}\nprintln(f(P { x: 1 }))\n";
    let r = rename_at("rename_destr_local", main, &[], ("return x", 0, 7), "v").unwrap();
    assert_eq!(
        r["main.pi"],
        "struct P {\n  x: i32\n}\nfunction f(p: P): i32 {\n  const { x: v } = p\n  return v\n}\nprintln(f(P { x: 1 }))\n"
    );
    // Renaming the field keeps the variable.
    let r = rename_at("rename_destr_field", main, &[], ("x: i32", 0, 0), "px").unwrap();
    assert_eq!(
        r["main.pi"],
        "struct P {\n  px: i32\n}\nfunction f(p: P): i32 {\n  const { px: x } = p\n  return x\n}\nprintln(f(P { px: 1 }))\n"
    );
}

/// Incremental sync (#81): ranged changes apply in order (UTF-16 columns, across lines,
/// insertions and deletions); a change without a range replaces the text.
#[test]
fn incremental_changes() {
    let ch = |sl, sc, el, ec, text: &str| {
        json!({ "range": { "start": { "line": sl, "character": sc },
            "end": { "line": el, "character": ec } }, "text": text })
    };
    let mut t = "const a = 1\nconst é😀b = 2\n".to_string();
    crate::apply_change(&mut t, &ch(0, 6, 0, 7, "x")); // replace `a`
    assert_eq!(t, "const x = 1\nconst é😀b = 2\n");
    // (`é` is one UTF-16 unit, `😀` two: `b` is at 9.)
    crate::apply_change(&mut t, &ch(1, 9, 1, 10, "c"));
    assert_eq!(t, "const x = 1\nconst é😀c = 2\n");
    crate::apply_change(&mut t, &ch(0, 11, 1, 0, "\nprintln(x)\n")); // across lines
    assert_eq!(t, "const x = 1\nprintln(x)\nconst é😀c = 2\n");
    crate::apply_change(&mut t, &ch(1, 0, 2, 0, "")); // delete a line
    assert_eq!(t, "const x = 1\nconst é😀c = 2\n");
    crate::apply_change(&mut t, &ch(2, 0, 2, 0, "x\n")); // insert at the end
    assert_eq!(t, "const x = 1\nconst é😀c = 2\nx\n");
    crate::apply_change(&mut t, &json!({ "text": "whole\n" }));
    assert_eq!(t, "whole\n");

    // Through the server: two edits in one notification, then a hover on the result.
    let dir = tmp("incremental");
    let uri = path_to_uri(&dir.join("main.pi"));
    let before = "const answer = 42\nprintln(answer)\n";
    let after = "const total = 42\nprintln(total)\n";
    let out = session(vec![
        init(),
        open(&uri, before),
        json!({ "jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [ch(1, 8, 1, 14, "total"), ch(0, 6, 0, 12, "total")] } }),
        at(2, "textDocument/hover", &uri, after, "total", 1, 0),
    ]);
    assert_eq!(hover_text(&out, 2), "```pikoc\nconst total: i64\n```");
}

/// Unsaved buffers of other open modules (#81): imports see the editor's text, not the disk's,
/// and a change to one re-checks the documents that may import it.
#[test]
fn imports_see_unsaved_buffers() {
    let dir = tmp("overlay");
    std::fs::write(
        dir.join("geo.pi"),
        "export function dot(a: i32): i32 { a }\n",
    )
    .unwrap();
    let geo_uri = path_to_uri(&dir.join("geo.pi"));
    let geo = "export function dot(a: i32): i32 { a }\n/// Unsaved.\nexport function cross(a: i32): i32 { a * 2 }\n";
    let main = "import { cross } from \"./geo\"\nprintln(cross(2))\n";
    let uri = path_to_uri(&dir.join("main.pi"));
    let out = session(vec![
        init(),
        open(&geo_uri, geo),
        open(&uri, main),
        at(2, "textDocument/hover", &uri, main, "cross", 1, 0),
        // The buffer loses `cross` (still unsaved): `main.pi` is checked again.
        json!({ "jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": { "uri": geo_uri, "version": 2 },
            "contentChanges": [{ "text": "export function dot(a: i32): i32 { a }\n" }] } }),
        at(3, "textDocument/hover", &uri, main, "cross", 1, 0),
    ]);
    let main_diags: Vec<&Value> = out
        .iter()
        .filter(|m| {
            m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri.as_str()
        })
        .map(|m| &m["params"]["diagnostics"])
        .collect();
    assert!(
        main_diags
            .first()
            .is_some_and(|d| d.as_array().unwrap().is_empty()),
        "{main_diags:#?}"
    );
    assert!(
        hover_text(&out, 2).contains("Unsaved."),
        "{}",
        hover_text(&out, 2)
    );
    let last = main_diags.last().unwrap().as_array().unwrap();
    assert!(
        last.iter()
            .any(|d| d["message"].as_str().unwrap().contains("cross")),
        "{main_diags:#?}"
    );
}

/// Request cancellation (#81): a request whose `$/cancelRequest` is already waiting gets
/// `RequestCancelled` instead of an answer; the others are answered.
#[test]
fn cancelled_requests() {
    let dir = tmp("cancel");
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "const answer = 42\nprintln(answer)\n";
    let cancel =
        |id: u64| json!({ "jsonrpc": "2.0", "method": "$/cancelRequest", "params": { "id": id } });
    let out = session(vec![
        init(),
        open(&uri, text),
        at(2, "textDocument/hover", &uri, text, "answer", 1, 0),
        at(3, "textDocument/hover", &uri, text, "answer", 1, 0),
        cancel(2),
        cancel(99), // (an unknown or finished request: ignored)
    ]);
    let r2 = out.iter().find(|m| m["id"] == 2).unwrap();
    assert_eq!(r2["error"]["code"], -32800, "{r2:#}");
    assert!(r2.get("result").is_none());
    assert_eq!(hover_text(&out, 3), "```pikoc\nconst answer: i64\n```");
    assert!(out.iter().all(|m| m["id"] != 99));
}

/// Hover on built-ins without a pikoc declaration and on overloaded static methods (#81):
/// `push`, `length`, `println`; `Math.max` and `K.f(…)` (each call its own overload), whose
/// uses were recorded at `K.f` (not a name) and so had no hover or definition.
#[test]
fn builtins_and_overloaded_statics() {
    let dir = tmp("builtins");
    let uri = path_to_uri(&dir.join("main.pi"));
    let text = "class K {\n  public static f(a: int): int { return a }\n  public static f(a: string): string { return a }\n}\nconst xs = [1, 2]\nxs.push(3)\nprintln(`${xs.length} ${Math.max(1, 2)} ${Math.max(1.0, 2.0)} ${K.f(1)} ${K.f(\"s\")}`)\n";
    let h = |id, needle, n, skip| at(id, "textDocument/hover", &uri, text, needle, n, skip);
    let d = |id, needle, n, skip| at(id, "textDocument/definition", &uri, text, needle, n, skip);
    let out = session(vec![
        init(),
        open(&uri, text),
        h(2, "push", 0, 0),
        h(3, "length", 0, 0),
        h(4, "println", 0, 0),
        h(5, "max", 0, 0),
        h(6, "max", 1, 0),
        h(7, "K.f", 0, 2),
        h(8, "K.f", 1, 2),
        d(9, "K.f", 0, 2),
        d(10, "K.f", 1, 2),
    ]);
    let has = |id, s: &str| {
        let t = hover_text(&out, id);
        assert!(t.contains(s), "{id}: {t}");
    };
    has(2, "Array.push");
    has(3, "(property) length: i64");
    has(4, "function println");
    has(5, "Math.max(first: i64");
    has(6, "Math.max(...values: f64[])");
    has(7, "K.f(a: i64): i64");
    has(8, "K.f(a: string): string");
    assert_eq!(def_line(&out, 9), (uri.clone(), 1, 16));
    assert_eq!(def_line(&out, 10), (uri.clone(), 2, 16));
}

/// Completion snippets (#81): with a client that takes them, functions and methods insert a
/// call with their parameters as placeholders; not without, nor when a `(` follows already.
#[test]
fn completion_snippets() {
    let snippet_client = json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
        "capabilities": { "textDocument": { "completion": {
            "completionItem": { "snippetSupport": true } } } } } });
    let src = "function add(a: i32, b: i32): i32 { return a + b }\nfunction first<T>(xs: T[], ...more: T[]): T { return xs[0] }\nfunction now(): i32 { return 0 }\nclass C {\n  public bump(by: int): int { return by }\n}\nconst c = new C()\n";
    let snip = |name, tail: &str, client: &Value| {
        let (_, items) = complete_from(
            name,
            &format!("{src}{tail}"),
            &[],
            json!({}),
            client.clone(),
        );
        items
    };
    let items = snip("snip_fn", "‸\n", &snippet_client);
    let insert =
        |items: &[Value], l: &str| item(items, l)["insertText"].as_str().map(str::to_string);
    assert_eq!(
        insert(&items, "add").as_deref(),
        Some("add(${1:a}, ${2:b})$0")
    );
    assert_eq!(
        insert(&items, "first").as_deref(),
        Some("first(${1:xs}, ${2:more})$0")
    );
    assert_eq!(insert(&items, "now").as_deref(), Some("now()$0"));
    assert_eq!(item(&items, "add")["insertTextFormat"], 2);
    assert_eq!(insert(&items, "c"), None); // (not a function)
    let items = snip("snip_method", "c.‸\n", &snippet_client);
    assert_eq!(insert(&items, "bump").as_deref(), Some("bump(${1:by})$0"));
    // A call already written: just the name.
    let items = snip("snip_paren", "ad‸(1, 2)\n", &snippet_client);
    assert_eq!(insert(&items, "add"), None);
    // A client without snippets: just the name.
    let items = snip("snip_plain", "‸\n", &init());
    assert_eq!(insert(&items, "add"), None);
}
