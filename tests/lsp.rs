//! End-to-end and unit tests for `weir lsp` (docs/research/ide.md S6) and checker cancellation.

mod common;

use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

use common::Scratch;
use weir::Analysis;
use weir::check::{self, Prior, Rule};
use weir::diagnostics::{self, FixClass, Scope};
use weir::json::Json;
use weir::lsp;
use weir::package::FsLoader;

/// A JSON object of `fields`, in order.
fn obj<const N: usize>(fields: [(&str, Json); N]) -> Json {
    Json::Obj(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

fn text(s: &str) -> Json {
    Json::Str(s.to_string())
}

struct LspClient {
    child: Child,
    stdin: ChildStdin,
    /// The server's messages, read off its stdout by a thread so a read can time out.
    messages: Receiver<Json>,
    next_id: i64,
    /// The messages `response` skipped while waiting for a response.
    skipped: Vec<Json>,
}

impl LspClient {
    /// Spawns `weir lsp` and completes the handshake; checks the advertised capabilities
    /// `expect_caps`.
    fn start(expect_caps: &[(&str, Json)]) -> LspClient {
        LspClient::start_with(obj([]), expect_caps)
    }

    /// `start`, initializing with `params`.
    fn start_with(params: Json, expect_caps: &[(&str, Json)]) -> LspClient {
        LspClient::start_env(params, &[], expect_caps)
    }

    /// `start_with`, the server's environment setting `env`.
    fn start_env(params: Json, env: &[(&str, &Path)], expect_caps: &[(&str, Json)]) -> LspClient {
        let mut client = LspClient::spawn(env);
        let init = client.request("initialize", params);
        let caps = init
            .get("result")
            .and_then(|r| r.get("capabilities"))
            .expect("capabilities");
        for (cap, want) in expect_caps {
            assert_eq!(caps.get(cap), Some(want), "{cap}");
        }
        client.notify("initialized", obj([]));
        client
    }

    /// Spawns `weir lsp` with `env` set, before any handshake.
    fn spawn(env: &[(&str, &Path)]) -> LspClient {
        let mut child = Command::new(env!("CARGO_BIN_EXE_weir"))
            .arg("lsp")
            .envs(env.iter().copied())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn weir lsp");
        let stdin = child.stdin.take().expect("stdin");
        let mut stdout = BufReader::new(child.stdout.take().expect("stdout"));
        let (tx, messages) = mpsc::channel();
        std::thread::spawn(move || {
            while let Some(frame) = lsp::read_message(&mut stdout).expect("read frame") {
                let lsp::Frame::Body(body) = frame else {
                    panic!("unreadable frame from the server: {frame:?}");
                };
                let msg = Json::parse(&body).expect("valid JSON from server");
                if tx.send(msg).is_err() {
                    break;
                }
            }
        });
        LspClient {
            child,
            stdin,
            messages,
            next_id: 1,
            skipped: Vec::new(),
        }
    }

    /// Ends the server's input without `shutdown` or `exit`; its exit code.
    fn hang_up(self) -> i32 {
        let LspClient {
            mut child, stdin, ..
        } = self;
        drop(stdin);
        child
            .wait()
            .expect("wait weir lsp")
            .code()
            .expect("exit code")
    }

    fn send_raw(&mut self, body: &str) {
        write!(self.stdin, "Content-Length: {}\r\n\r\n{}", body.len(), body).expect("write frame");
        self.stdin.flush().expect("flush stdin");
    }

    fn send_bytes(&mut self, bytes: &[u8]) {
        self.stdin.write_all(bytes).expect("write bytes");
        self.stdin.flush().expect("flush stdin");
    }

    fn recv(&mut self) -> Json {
        self.messages
            .recv_timeout(common::RUN_LIMIT)
            .expect("weir lsp answers within RUN_LIMIT")
    }

    fn notify(&mut self, method: &str, params: Json) {
        let msg = obj([
            ("jsonrpc", text("2.0")),
            ("method", text(method)),
            ("params", params),
        ]);
        lsp::write_message(&mut self.stdin, &msg);
    }

    /// Sends a request under a fresh id; its response, skipping other messages.
    fn request(&mut self, method: &str, params: Json) -> Json {
        let id = self.send_request(method, params);
        self.response(&id)
    }

    /// Sends a request under a fresh id without waiting for its response; the id.
    fn send_request(&mut self, method: &str, params: Json) -> Json {
        let id = Json::Int(self.next_id);
        self.next_id += 1;
        let msg = obj([
            ("jsonrpc", text("2.0")),
            ("id", id.clone()),
            ("method", text(method)),
            ("params", params),
        ]);
        lsp::write_message(&mut self.stdin, &msg);
        id
    }

    /// The response to request `id`; the messages before it are kept in `skipped`.
    fn response(&mut self, id: &Json) -> Json {
        loop {
            let msg = self.recv();
            if msg.get("id") == Some(id) && msg.get("method").is_none() {
                return msg;
            }
            self.skipped.push(msg);
        }
    }

    fn open(&mut self, uri: &str, src: &str) {
        let doc = obj([
            ("uri", text(uri)),
            ("languageId", text("weir")),
            ("version", Json::Int(1)),
            ("text", text(src)),
        ]);
        self.notify("textDocument/didOpen", obj([("textDocument", doc)]));
    }

    /// The `textDocument/didChange` notification replacing a document's whole text.
    fn change(&mut self, uri: &str, version: i64, src: &str) {
        let params = obj([
            (
                "textDocument",
                obj([("uri", text(uri)), ("version", Json::Int(version))]),
            ),
            (
                "contentChanges",
                Json::Arr(vec![obj([("text", text(src))])]),
            ),
        ]);
        self.notify("textDocument/didChange", params);
    }

    /// The params of the next `publishDiagnostics`, skipping other messages.
    fn next_publish(&mut self) -> Json {
        loop {
            let msg = self.recv();
            if msg.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics") {
                return msg.get("params").expect("params").clone();
            }
        }
    }

    /// `textDocument/definition` from `from` must land on `decl`.
    fn assert_definition(&mut self, uri: &str, label: &str, from: (i64, i64), decl: (i64, i64)) {
        let res = self.request("textDocument/definition", doc_pos(uri, from.0, from.1));
        let loc = res.get("result").expect("definition result");
        assert_eq!(
            range_start(loc),
            decl,
            "{label}: definition from {from:?}: {res:?}"
        );
    }

    fn shutdown_and_exit(mut self) -> i32 {
        let res = self.request("shutdown", Json::Null);
        assert_eq!(res.get("result"), Some(&Json::Null));
        self.notify("exit", Json::Null);
        let status = self.child.wait().expect("wait weir lsp");
        status.code().expect("exit code")
    }

    /// The server's exit code once it ends, within `limit`.
    fn exits_within(&mut self, limit: Duration) -> i32 {
        let start = Instant::now();
        loop {
            if let Some(status) = self.child.try_wait().expect("poll weir lsp") {
                return status.code().expect("exit code");
            }
            assert!(
                start.elapsed() < limit,
                "weir lsp still running after {limit:?}"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

fn lsp_pos(line: i64, character: i64) -> Json {
    obj([
        ("line", Json::Int(line)),
        ("character", Json::Int(character)),
    ])
}

fn doc_uri_params(uri: &str) -> Json {
    obj([("textDocument", obj([("uri", text(uri))]))])
}

fn doc_pos(uri: &str, line: i64, character: i64) -> Json {
    obj([
        ("textDocument", obj([("uri", text(uri))])),
        ("position", lsp_pos(line, character)),
    ])
}

fn references_params(uri: &str, line: i64, character: i64, include_decl: bool) -> Json {
    obj([
        ("textDocument", obj([("uri", text(uri))])),
        ("position", lsp_pos(line, character)),
        (
            "context",
            obj([("includeDeclaration", Json::Bool(include_decl))]),
        ),
    ])
}

/// A response's `error.code`.
fn error_code(res: &Json) -> Option<i64> {
    res.get("error")
        .and_then(|e| e.get("code"))
        .and_then(Json::as_i64)
}

/// A response's array `result`.
fn result_arr(res: &Json) -> &[Json] {
    res.get("result")
        .and_then(Json::as_arr)
        .expect("array result")
}

/// A `publishDiagnostics`' diagnostics.
fn publish_diags(params: &Json) -> &[Json] {
    params
        .get("diagnostics")
        .and_then(Json::as_arr)
        .expect("diagnostics array")
}

/// The errors among what `params` publishes: a warning (severity 2) leaves a program accepted.
fn publish_errors(params: &Json) -> Vec<&Json> {
    (publish_diags(params).iter())
        .filter(|d| d.get("severity") == Some(&Json::Int(1)))
        .collect()
}

fn code_of(d: &Json) -> Option<&str> {
    d.get("code").and_then(Json::as_str)
}

fn hover_value(res: &Json) -> &str {
    (res.get("result").and_then(|r| r.get("contents")))
        .and_then(|c| c.get("value"))
        .and_then(Json::as_str)
        .unwrap_or("")
}

fn range_start(loc: &Json) -> (i64, i64) {
    let s = loc
        .get("range")
        .and_then(|r| r.get("start"))
        .expect("range.start");
    (
        s.get("line").and_then(Json::as_i64).expect("line"),
        s.get("character")
            .and_then(Json::as_i64)
            .expect("character"),
    )
}

/// The 0-based `(line, character)` of each range start in a locations or highlights result.
fn starts(res: &Json) -> Vec<(i64, i64)> {
    result_arr(res).iter().map(range_start).collect()
}

/// The 0-based `(line, character)` of `delta` bytes past the `nth` occurrence of `needle`.
fn needle_pos(src: &str, needle: &str, nth: usize, delta: usize) -> (i64, i64) {
    let at = src
        .match_indices(needle)
        .nth(nth)
        .expect("needle in source")
        .0
        + delta;
    let line_start = src[..at].rfind('\n').map_or(0, |n| n + 1);
    (
        src[..at].matches('\n').count() as i64,
        (at - line_start) as i64,
    )
}

/// The capabilities the navigation tests rely on.
const NAV_CAPS: [(&str, Json); 5] = [
    ("hoverProvider", Json::Bool(true)),
    ("definitionProvider", Json::Bool(true)),
    ("referencesProvider", Json::Bool(true)),
    ("documentSymbolProvider", Json::Bool(true)),
    ("documentHighlightProvider", Json::Bool(true)),
];

#[test]
fn lsp_protocol_end_to_end() {
    let mut client = LspClient::start(&[
        ("textDocumentSync", Json::Int(1)),
        ("hoverProvider", Json::Bool(true)),
        ("definitionProvider", Json::Bool(true)),
    ]);

    // Malformed JSON returns -32700 and the server keeps working; an unknown method -32601.
    client.send_raw("{broken json");
    assert_eq!(error_code(&client.recv()), Some(-32700));
    let unknown = client.request("textDocument/unknownMethod", obj([]));
    assert_eq!(error_code(&unknown), Some(-32601));

    // didOpen of a Core W reject corpus case publishes diagnostics with right ranges and rule codes.
    let reject_src = include_str!("corpus/reject/R-answer-discard-abstract.w");
    let reject_uri = "file:///tmp/R-answer-discard-abstract.w";
    client.open(reject_uri, reject_src);
    let published = client.next_publish();
    assert_eq!(
        published.get("uri").and_then(Json::as_str),
        Some(reject_uri)
    );
    let diags = publish_diags(&published);
    assert_eq!(diags.len(), 1, "expected 1 diagnostic: {diags:?}");
    assert_eq!(code_of(&diags[0]), Some("R-Linear"));
    // Line 8 in 1-based is line 7 in 0-based LSP coordinates.
    assert_eq!(range_start(&diags[0]).0, 7);

    // didChange fixing the error publishes an empty diagnostic list.
    let fixed_src = "fn helper(x: Int) -> Int { x +% 1 }\nfn main() -> Int { helper(41) }\n";
    client.change(reject_uri, 2, fixed_src);
    let fixed = client.next_publish();
    assert!(publish_diags(&fixed).is_empty(), "{fixed:?}");

    // Hover on a function returns its interface text.
    let hover = client.request("textDocument/hover", doc_pos(reject_uri, 0, 4));
    assert!(
        hover_value(&hover).contains("fn helper(x: Int) -> Int"),
        "hover missing interface: {hover:?}"
    );

    // Definition of `helper` on line 1 (`fn main() -> Int { helper(41) }`) jumps to line 0.
    let def = client.request("textDocument/definition", doc_pos(reject_uri, 1, 20));
    let def_loc = def.get("result").expect("definition location");
    assert_eq!(def_loc.get("uri").and_then(Json::as_str), Some(reject_uri));
    assert_eq!(range_start(def_loc).0, 0);

    // A surface `.weir` program with an error publishes at surface positions (UTF-16 columns).
    let weir_uri = "file:///tmp/surface_test.weir";
    // "😀" is 1 char (4 UTF-8 bytes, 2 UTF-16 code units).
    let weir_bad = "struct L: linear { n: Int }\nfn take(x: Int) -> Int { x }\nfn main() -> Int {\n    let l = L { n: 1 };\n    take(1)\n// 😀 }";
    client.open(weir_uri, weir_bad);
    let parse = client.next_publish();
    let parse_diags = publish_diags(&parse);
    assert_eq!(parse_diags.first().and_then(code_of), Some("S-Parse"));
    // On line 5 (`// 😀 }`), EOF is after 6 chars, which is 7 UTF-16 code units.
    assert_eq!(range_start(&parse_diags[0]), (5, 7));

    let weir_linear = "struct L: linear { n: Int }\nfn take(x: Int) -> Int { x }\nfn main() -> Int {\n    let l = L { n: 1 };\n    take(1)\n}\n";
    client.change(weir_uri, 2, weir_linear);
    let linear = client.next_publish();
    let weir_diags = publish_diags(&linear);
    assert_eq!(weir_diags.first().and_then(code_of), Some("R-Linear"));
    let line = range_start(&weir_diags[0]).0;
    assert!(
        (2..=5).contains(&line),
        "surface error line {line} should be inside surface `main`"
    );

    // Definition of `take` on line 4 (`    take(1)`) jumps to line 1 (`fn take...`).
    let weir_def = client.request("textDocument/definition", doc_pos(weir_uri, 4, 5));
    assert_eq!(range_start(weir_def.get("result").expect("location")).0, 1);

    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The language server publishes the errors of every phase, as `weir check` reports them
/// (surface.md §1 "Errors of every phase"): an S-Name in `next`'s body, then the W-Type of
/// `ready` and the R-OverflowFact of `total`.
#[test]
fn every_phase_is_published() {
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    let uri = "file:///tmp/phases.weir";
    let src = "fn next(seq: Int) -> Int {\n    sequence + 1\n}\n\nfn ready(n: Int) -> Bool {\n    n\n}\n\nfn total(a: Int, b: Int) -> Int {\n    a + b\n}\n\nfn main() -> Int {\n    total(next(1), 2)\n}\n";
    client.open(uri, src);
    let published = client.next_publish();
    let at: Vec<(Option<&str>, i64)> = (publish_diags(&published).iter())
        .map(|d| (code_of(d), range_start(d).0))
        .collect();
    assert_eq!(
        at,
        [
            (Some("S-Name"), 1),
            (Some("W-Type"), 4),
            (Some("R-OverflowFact"), 9)
        ]
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A warning (design decision 91) is published with the protocol's warning severity, 2, beside
/// an error's 1: an arm no value reaches, then the S-Name in another function.
#[test]
fn a_warning_is_published_with_severity_2() {
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    let uri = "file:///tmp/warned.weir";
    let src = "fn f(b: Bool) -> Int {\n    match b { true => 1, false => 2, true => 3 }\n}\n\nfn g() -> Int {\n    missing\n}\n\nfn main() -> Int with Panic {\n    f(true) + g()\n}\n";
    client.open(uri, src);
    let published = client.next_publish();
    let at: Vec<(Option<&str>, i64, Option<i64>)> = (publish_diags(&published).iter())
        .map(|d| {
            let severity = d.get("severity").and_then(Json::as_i64);
            (code_of(d), range_start(d).0, severity)
        })
        .collect();
    assert_eq!(
        at,
        [(Some("S-Match"), 1, Some(2)), (Some("S-Name"), 5, Some(1))]
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A published diagnostic as (code, 0-based line, severity, tags).
type Faded = (String, i64, Option<i64>, Option<Vec<i64>>);

/// An edit as (start, end, new text), 0-based (line, character) positions.
type Edit = ((i64, i64), (i64, i64), String);

/// Each published diagnostic, `Faded`.
fn faded(published: &Json) -> Vec<Faded> {
    (publish_diags(published).iter())
        .map(|d| {
            let tags = (d.get("tags").and_then(Json::as_arr))
                .map(|t| t.iter().filter_map(Json::as_i64).collect());
            let severity = d.get("severity").and_then(Json::as_i64);
            (
                code_of(d).unwrap_or("").to_string(),
                range_start(d).0,
                severity,
                tags,
            )
        })
        .collect()
}

/// The edits of the preferred quick fix a `codeAction` on 0-based line `line` of `uri` offers,
/// as (start, end, new text).
fn preferred_fix(client: &mut LspClient, uri: &str, line: i64) -> Vec<Edit> {
    let params = obj([
        ("textDocument", obj([("uri", text(uri))])),
        (
            "range",
            obj([("start", lsp_pos(line, 0)), ("end", lsp_pos(line, 0))]),
        ),
        ("context", obj([("diagnostics", Json::Arr(vec![]))])),
    ]);
    let actions = client.request("textDocument/codeAction", params);
    let preferred: Vec<&Json> = (result_arr(&actions).iter())
        .filter(|a| a.get("isPreferred") == Some(&Json::Bool(true)))
        .collect();
    let [fix] = preferred[..] else {
        panic!("one preferred quick fix on line {line}: {actions:?}");
    };
    let changes = (fix.get("edit").and_then(|e| e.get("changes")))
        .and_then(|c| c.get(uri))
        .and_then(Json::as_arr)
        .expect("edits of this document");
    (changes.iter())
        .map(|c| {
            let range = c.get("range").expect("range");
            let end = range.get("end").expect("end");
            let at = |p: &Json, k| p.get(k).and_then(Json::as_i64).unwrap_or(-1);
            (
                range_start(c),
                (at(end, "line"), at(end, "character")),
                c.get("newText")
                    .and_then(Json::as_str)
                    .unwrap_or("")
                    .to_string(),
            )
        })
        .collect()
}

/// Code that does nothing (design decision 91, v3.58) is published as a warning tagged
/// `Unnecessary` (1), which an editor fades, beside the errors of the same document, and its
/// machine-applicable fix is the preferred quick fix: the import's line deleted, `mut` deleted,
/// the binder renamed `_x`, a struct pattern's shorthand field `x: _x`. The unused `dead` is not reported beside the error: an item a
/// rejected program does not reach may be what its fix calls.
#[test]
fn unused_code_is_published_faded_with_its_fixes() {
    let mut client = LspClient::start(&[("codeActionProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_unused.weir";
    let src = "use std::cmp::{Order};\n\
               effect Tick { fn tick() -> Int; }\n\
               handler Count(mut n: Int) for Tick {\n    fn tick() { self.n }\n}\n\
               fn dead() -> Int { 1 }\n\
               fn total(a: Int, b: Int) -> Int { a + b }\n\
               fn main() -> Int { let unused = 1; let t = with Count(0) { Tick.tick() }; t +% total(1, 2) }\n\
               struct P { x: Int, y: Int }\n\
               fn py(p: P) -> Int { match p { P { x, y } => y } }\n";
    client.open(uri, src);
    let published = client.next_publish();
    let one = Some(vec![1]);
    assert_eq!(
        faded(&published),
        [
            ("S-UnusedImport".to_string(), 0, Some(2), one.clone()),
            ("S-UnusedMut".to_string(), 2, Some(2), one.clone()),
            ("R-OverflowFact".to_string(), 6, Some(1), None),
            ("S-UnusedVar".to_string(), 7, Some(2), one.clone()),
            ("S-UnusedVar".to_string(), 9, Some(2), one),
        ]
    );
    let blank = String::new;
    assert_eq!(
        preferred_fix(&mut client, uri, 0),
        [((0, 0), (1, 0), blank())]
    );
    assert_eq!(
        preferred_fix(&mut client, uri, 2),
        [((2, 14), (2, 18), blank())]
    );
    assert_eq!(
        preferred_fix(&mut client, uri, 7),
        [((7, 23), (7, 23), "_".to_string())]
    );
    assert_eq!(
        preferred_fix(&mut client, uri, 9),
        [((9, 35), (9, 36), "x: _x".to_string())]
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A binder's and an import's warnings follow the document's text: an edit that reads them
/// clears them on the next publish, and one that stops reading them brings them back, a
/// body-only edit each time, which the check memo serves from what it kept (decisions
/// 11780–11784): no warning is kept with it.
#[test]
fn an_unused_warning_follows_each_edit() {
    let mut client = LspClient::start(&[]);
    let uri = "file:///tmp/weir_lsp_unused_edit.weir";
    let unused = "use std::cmp::{max};\nfn main() -> Int {\n    let x = 1;\n    2\n}\n";
    let used = "use std::cmp::{max};\nfn main() -> Int {\n    let x = 1;\n    max(x, 2)\n}\n";
    client.open(uri, unused);
    let codes = |p: &Json| faded(p).into_iter().map(|d| (d.0, d.1)).collect::<Vec<_>>();
    let both = || {
        vec![
            ("S-UnusedImport".to_string(), 0),
            ("S-UnusedVar".to_string(), 2),
        ]
    };
    assert_eq!(codes(&client.next_publish()), both());
    client.change(uri, 2, used);
    assert_eq!(codes(&publish_to(&mut client, uri, |_| true)), []);
    client.change(uri, 3, unused);
    assert_eq!(codes(&publish_to(&mut client, uri, |_| true)), both());
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Every route by which the server computes a document's diagnostics publishes the warnings
/// surface.md §12's policy allows ("Which warnings a program with errors reports"): in a
/// package, a library module and a test file, each analysed as a library, publish their own;
/// the module's are published from its importer's analysis too, and an edit of the module
/// refreshes both (an item a `pub` one of it calls, or that the edit comes to call, is used);
/// and a script whose lowering fails in one body keeps its other binders' warnings, while its
/// imports and items, which the failure may hide uses of, are not reported.
#[test]
fn unused_warnings_on_every_route() {
    let dir = Scratch::new("lsp-unused-routes");
    std::fs::write(dir.join("weir.pkg"), "package demo\n").expect("write manifest");
    // The module's committed interface, as `weir interface --bless` writes it: a missing one
    // is the package pass's error, which keeps an unused item unreported.
    let iface = "# The committed interface of this module (R-Interface): each `pub fn` and `pub const` entry is\n\
                 # what every caller outside the module is checked against. `weir interface --bless` rewrites it;\n\
                 # review its diff with the code's, and a dependency's on every upgrade.\n\n\
                 pub fn double__demo__util(x: Int) -> Int\n";
    std::fs::write(dir.join("util.iface"), iface).expect("write interface");
    let util_src = "use std::cmp::{max};\n\npub fn double(x: Int) -> Int { twice(x) }\n\
                    fn twice(x: Int) -> Int { x +% x }\nfn dead() -> Int { 0 }\n";
    let main_src =
        "use util::double;\n\nfn main() -> Int {\n    let unused = 1;\n    double(21)\n}\n";
    let tests_src = "#[test]\nfn t() {\n    let x = 1;\n}\n";
    let uri = |name: &str, src: &str| {
        let path = dir.join(name);
        std::fs::write(&path, src).expect("write");
        format!("file://{}", path.display())
    };
    let (util_uri, main_uri, tests_uri) = (
        uri("util.weir", util_src),
        uri("main.weir", main_src),
        uri("tests.weir", tests_src),
    );
    let warned = |p: &Json| -> Vec<(String, i64)> {
        (faded(p).into_iter())
            .filter(|d| d.2 == Some(2))
            .map(|d| (d.0, d.1))
            .collect()
    };
    let has = |code: &'static str| move |d: &[Json]| d.iter().any(|d| code_of(d) == Some(code));
    let w = |c: &str, l| (c.to_string(), l);
    let mut client = LspClient::start(&[]);
    client.open(&util_uri, util_src);
    let util = publish_to(&mut client, &util_uri, has("S-UnusedItem"));
    assert_eq!(
        warned(&util),
        [w("S-UnusedImport", 0), w("S-UnusedItem", 4)]
    );
    client.open(&tests_uri, tests_src);
    let tests = publish_to(&mut client, &tests_uri, |_| true);
    assert_eq!(warned(&tests), [w("S-UnusedVar", 2)]);
    assert!(publish_errors(&tests).is_empty(), "{tests:?}");
    client.open(&main_uri, main_src);
    let main = publish_to(&mut client, &main_uri, |_| true);
    assert_eq!(warned(&main), [w("S-UnusedVar", 3)]);
    // The module's publish is every open analysis's: the warning goes once both are redone.
    let calls = util_src.replace("twice(x) }", "twice(x) +% dead() }");
    client.change(&util_uri, 2, &calls);
    let util = publish_to(&mut client, &util_uri, |d| !has("S-UnusedItem")(d));
    assert_eq!(warned(&util), [w("S-UnusedImport", 0)]);
    client.change(&util_uri, 3, util_src);
    let util = publish_to(&mut client, &util_uri, has("S-UnusedItem"));
    assert_eq!(
        warned(&util),
        [w("S-UnusedImport", 0), w("S-UnusedItem", 4)]
    );

    let script = "file:///tmp/weir_lsp_unused_partial.weir";
    let src = "use std::cmp::{max};\nfn ok(a: Int) -> Int { let b = 1; a }\n\
               fn bad(c: Int) -> Int { nope(c) }\nfn dead() -> Int { 0 }\n\
               fn main() -> Int { ok(1) +% bad(2) }\n";
    client.open(script, src);
    let partial = publish_to(&mut client, script, |_| true);
    let codes = faded(&partial)
        .into_iter()
        .map(|d| (d.0, d.1))
        .collect::<Vec<_>>();
    assert_eq!(codes, [w("S-UnusedVar", 1), w("S-Name", 2)]);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Documents layered over one cached std base (`lower::StdBase`) each publish their own
/// warnings, never another's or std's, and an import a document reaches std's impls through
/// (tests/std/btree_set.weir's `use std::cmp::{Ord}`, which loads `std::cmp`) is no warning
/// over the base, as on the command line (decision 12097's rescue crosses into the base's
/// items by `Lowering::item_files`).
#[test]
fn documents_over_one_base_publish_their_own_warnings() {
    let mut client = LspClient::start(&[]);
    let codes = |p: &Json| faded(p).into_iter().map(|d| (d.0, d.1)).collect::<Vec<_>>();
    let a = "file:///tmp/weir_lsp_base_a.weir";
    let b = "file:///tmp/weir_lsp_base_b.weir";
    client.open(a, "use std::cmp::{max};\nfn main() -> Int { 1 }\n");
    let pa = publish_to(&mut client, a, |_| true);
    client.open(b, "fn main() -> Int {\n    let x = 1;\n    2\n}\n");
    let pb = publish_to(&mut client, b, |_| true);
    assert_eq!(codes(&pa), [("S-UnusedImport".to_string(), 0)]);
    assert_eq!(codes(&pb), [("S-UnusedVar".to_string(), 1)]);
    let set = "file:///tmp/weir_lsp_base_set.weir";
    client.open(set, include_str!("std/btree_set.weir"));
    let published = publish_to(&mut client, set, |_| true);
    let unused: Vec<_> = (codes(&published).into_iter())
        .filter(|(c, _)| c.starts_with("S-Unused"))
        .collect();
    assert_eq!(unused, [], "{published:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A client that takes a diagnostic's `relatedInformation`
/// (`textDocument.publishDiagnostics.relatedInformation`), which a server sends only to such a
/// client, expecting `expect_caps` of the server.
fn related_client(expect_caps: &[(&str, Json)]) -> LspClient {
    let publish = obj([("relatedInformation", Json::Bool(true))]);
    let caps = obj([("textDocument", obj([("publishDiagnostics", publish)]))]);
    LspClient::start_with(obj([("capabilities", caps)]), expect_caps)
}

/// An unused import of a `use` written over several lines carries the `use` as related
/// information, where the editor shows what binds the faded name.
#[test]
fn an_unused_import_points_at_its_use() {
    let mut client = related_client(&[]);
    let uri = "file:///tmp/weir_lsp_unused_related.weir";
    client.open(
        uri,
        "use std::cmp::{\n    max,\n};\nfn main() -> Int { 1 }\n",
    );
    let published = client.next_publish();
    let [d] = publish_diags(&published) else {
        panic!("{published:?}")
    };
    assert_eq!(
        (code_of(d), range_start(d)),
        (Some("S-UnusedImport"), (1, 4))
    );
    let related = (d.get("relatedInformation").and_then(Json::as_arr)).expect("related");
    let [r] = related else { panic!("{related:?}") };
    assert_eq!(range_start(r.get("location").expect("location")), (0, 0));
    let message = r.get("message").and_then(Json::as_str);
    assert_eq!(message, Some("the `use` that binds it"));
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A function lacking `Alloc` at three uses is published once, at the first, the other two as
/// its related information, and each of those two keeps a marker: a hint there, naming the
/// capability and the first use, related back to the error. The row fix is the preferred quick
/// fix on each use's line, as when each use was an error of its own, the action at a hint's line
/// answering the hint. A client that does not take related information gets none, the hints
/// still (surface.md §12 "One `S-Cap` per unit and capability").
#[test]
fn a_capability_missing_at_several_uses_is_one_diagnostic_fixed_from_each() {
    let src = "fn build(n: Int) -> Int {\n    let a = Box::new(n);\n    let b = Box::new(*a);\n    \
               let c = Box::new(*b);\n    *c\n}\n\nfn main() -> Int with Alloc {\n    build(1)\n}\n";
    let uri = "file:///tmp/weir_lsp_cap_uses.weir";
    let starts = |ds: &[&Json]| -> Vec<(i64, i64)> { ds.iter().map(|d| range_start(d)).collect() };
    let related_at = |d: &Json| -> Vec<((i64, i64), String)> {
        (d.get("relatedInformation")
            .and_then(Json::as_arr)
            .into_iter()
            .flatten())
        .map(|r| {
            let at = range_start(r.get("location").expect("location"));
            let message = r.get("message").and_then(Json::as_str).unwrap_or("");
            (at, message.to_string())
        })
        .collect()
    };
    let here = "`Alloc` is needed here too".to_string();
    let hint = format!("{here}; the error is reported at its first use, 2:13");
    let error = "no `Alloc` capability in scope; 2 other uses in `build` need `Alloc` too";

    let mut client = related_client(&[("codeActionProvider", Json::Bool(true))]);
    client.open(uri, src);
    let published = client.next_publish();
    let ds = publish_diags(&published);
    let level = |n: i64| -> Vec<&Json> {
        (ds.iter())
            .filter(|d| d.get("severity") == Some(&Json::Int(n)))
            .collect()
    };
    let (errors, hints) = (level(1), level(4));
    let [d] = errors[..] else {
        panic!("{published:?}")
    };
    assert_eq!((code_of(d), range_start(d)), (Some("S-Cap"), (1, 12)));
    assert_eq!(
        related_at(d),
        [((2, 12), here.clone()), ((3, 12), here.clone())]
    );
    assert_eq!(starts(&hints), [(2, 12), (3, 12)], "{published:?}");
    for h in &hints {
        assert_eq!(code_of(h), Some("S-Cap"));
        assert_eq!(h.get("message").and_then(Json::as_str), Some(hint.as_str()));
        assert_eq!(related_at(h), [((1, 12), error.to_string())]);
    }
    let fix = vec![((0, 24), (0, 24), "with Alloc ".to_string())];
    for line in [1, 2, 3] {
        assert_eq!(preferred_fix(&mut client, uri, line), fix, "line {line}");
    }
    let params = |line: i64| {
        obj([
            ("textDocument", obj([("uri", text(uri))])),
            (
                "range",
                obj([("start", lsp_pos(line, 0)), ("end", lsp_pos(line, 0))]),
            ),
            ("context", obj([("diagnostics", Json::Arr(vec![]))])),
        ])
    };
    // Line 4, `*c`, is none of the uses: no action there.
    let off = client.request("textDocument/codeAction", params(4));
    assert!(result_arr(&off).is_empty(), "{off:?}");
    let actions = client.request("textDocument/codeAction", params(2));
    let answered: Vec<Option<&Json>> = (result_arr(&actions).iter())
        .flat_map(|a| {
            a.get("diagnostics")
                .and_then(Json::as_arr)
                .into_iter()
                .flatten()
        })
        .map(|d| d.get("severity"))
        .collect();
    assert_eq!(answered, [Some(&Json::Int(4))], "{actions:?}");
    assert_eq!(client.shutdown_and_exit(), 0);

    let mut client = LspClient::start(&[]);
    client.open(uri, src);
    let published = client.next_publish();
    let ds = publish_diags(&published);
    assert_eq!(ds.len(), 3, "{published:?}");
    assert!(
        ds.iter().all(|d| d.get("relatedInformation").is_none()),
        "{published:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A file with no `main` still has its binders judged beside W-Name's error, and the warnings
/// of a module the open document imports are published to the module: there a private
/// function only its `pub` one calls is used, one nothing calls is not, an item a file of
/// the package uses through `pub` is no candidate, and two `const _` checks are greyed as
/// nothing, nor is the function only they call.
#[test]
fn unused_warnings_of_a_library_and_of_an_imported_module() {
    let mut client = LspClient::start(&[]);
    let lib_uri = "file:///tmp/weir_lsp_unused_lib.weir";
    client.open(lib_uri, "#[test]\nfn t() {\n    let x = 1;\n}\n");
    let lib = publish_to(&mut client, lib_uri, |_| true);
    let codes = |p: &Json| faded(p).into_iter().map(|d| (d.0, d.1)).collect::<Vec<_>>();
    assert_eq!(
        codes(&lib),
        [("W-Name".to_string(), 0), ("S-UnusedVar".to_string(), 2)]
    );

    let dir = Scratch::new("lsp-unused-module");
    let util_src = "pub fn double(x: Int) -> Int { twice(x) }\n\
                    fn twice(x: Int) -> Int { x +% x }\n\
                    fn dead() -> Int { 0 }\n\
                    fn sample() -> Int { 1 }\n\
                    const _: Int = sample();\n\
                    const _: Int = sample();\n";
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, util_src).expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, main_src).expect("write main");
    let main_uri = format!("file://{}", main_path.display());
    let util_uri = format!("file://{}", util_path.display());
    client.open(&main_uri, main_src);
    let util = publish_to(&mut client, &util_uri, |d| !d.is_empty());
    assert_eq!(codes(&util), [("S-UnusedItem".to_string(), 2)]);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The diagnostics published for version `version` of document `uri`.
fn publish_of(client: &mut LspClient, uri: &str, version: i64) -> Vec<Json> {
    loop {
        let p = client.next_publish();
        let at = (
            p.get("uri").and_then(Json::as_str),
            p.get("version").and_then(Json::as_i64),
        );
        if at == (Some(uri), Some(version)) {
            return publish_diags(&p).to_vec();
        }
    }
}

/// The server analyses a std-using document's edits over std's lowering, which it keeps
/// (`lower::StdBase`): after a body edit, a signature edit, a declaration added and one
/// removed, a `use` of a std module the document did not load before, and a `match` on string
/// literals, which `std::cmp` tests, each version's diagnostics are those a fresh server
/// publishes for its text.
#[test]
fn edits_over_std_lowering_publish_what_a_fresh_server_does() {
    let uri = "file:///tmp/std-base-edits.weir";
    let first = String::from(
        "use std::map::{HashMap};\n\nfn bit(c: Bool, k: usize) -> usize {\n    if c { k } else { 0 }\n}\n\nfn count() -> usize with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    for i in 0..8u64 { m.insert(i, i) };\n    bit(m.len() == 8, 1)\n}\n\nfn stray(a: u64) -> u64 {\n    a + 1\n}\n\nfn main() -> usize with Alloc {\n    count() + 1\n}\n",
    );
    let body = first.replace("m.len() == 8, 1)", "m.len() == 8, 2)");
    let signature = body.replace("k: usize) -> usize", "k: u64) -> usize");
    let added = signature.replace(
        "fn count()",
        "struct Extra {\n    x: u64,\n}\n\nfn extra(e: Extra) -> u64 {\n    e.y\n}\n\nfn count()",
    );
    let removed = (added.replace(
        "fn bit(c: Bool, k: u64) -> usize {\n    if c { k } else { 0 }\n}\n\n",
        "",
    ))
    .replace("bit(m.len() == 8, 2)", "m.len()");
    let used = format!("use std::heap::{{BinaryHeap}};\n{removed}").replace(
        "    m.len()\n",
        "    let h: BinaryHeap<u64> = BinaryHeap::new();\n    h.push(3);\n    h.peek() + m.len()\n",
    );
    // A private helper's body edit breaks the result fact it declares, so its return raises
    // R-EnsureFact, then no longer does.
    let helper = used.replace(
        "fn main()",
        "fn helper(k: usize) -> usize ensures result < 4 {\n    if k < 4 { k } else { 3 }\n}\n\nfn at(k: usize) -> u8 {\n    let t = [0u8; 4];\n    t[helper(k)]\n}\n\nfn main()",
    );
    let unbounded = helper.replace("else { 3 }", "else { 4 }");
    let bounded = unbounded.replace("else { 4 }", "else { 0 }");
    // Appended after every diagnostic, so the earlier ones keep their positions.
    let strings = format!(
        "{bounded}\nfn mode(s: Str, m: &[u8]) -> usize {{\n    match (s, m) {{\n        (\"scan\", _) => 1,\n        (_, b\"loop\" | b\"\") => 2,\n        _ => 0,\n    }}\n}}\n"
    );
    let versions = [
        first, body, signature, added, removed, used, helper, unbounded, bounded, strings,
    ];
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    client.open(uri, &versions[0]);
    let mut edited = vec![publish_of(&mut client, uri, 1)];
    for (k, src) in versions.iter().enumerate().skip(1) {
        let version = k as i64 + 1;
        client.change(uri, version, src);
        edited.push(publish_of(&mut client, uri, version));
    }
    assert_eq!(client.shutdown_and_exit(), 0);
    for (src, edited) in versions.iter().zip(&edited) {
        let mut fresh = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
        fresh.open(uri, src);
        assert_eq!(*edited, publish_of(&mut fresh, uri, 1), "{src}");
        assert_eq!(fresh.shutdown_and_exit(), 0);
    }
    // Each version is rejected (`stray`'s `a + 1` may overflow), so none reports an unused
    // item; only the helper's unbounded version raises R-EnsureFact.
    let errors = |d: &[Json]| {
        d.iter()
            .filter(|d| d.get("severity") == Some(&Json::Int(1)))
            .count()
    };
    assert!(edited.iter().all(|d| errors(d) > 0), "{edited:?}");
    let entry = |d: &[Json]| d.iter().any(|d| code_of(d) == Some("R-EnsureFact"));
    let raised: Vec<bool> = edited[6..].iter().map(|d| entry(d)).collect();
    assert_eq!(raised, [false, true, false, false], "{edited:?}");
    // The `match` on string literals is accepted: it adds no diagnostic to the version before.
    assert_eq!(edited[9], edited[8], "{edited:?}");
}

/// How the language server loads a document (`lsp::cache::analyse`): std whole, as headers.
fn server_load() -> weir::surface::LoadOptions {
    weir::surface::LoadOptions {
        headers: true,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    }
}

/// How many times this process built the base of std's lowering `an` was lowered over: the
/// key of the std modules it loaded, read as headers.
fn base_builds(an: &Analysis) -> usize {
    let loaded: std::collections::BTreeSet<&str> = (an.elaboration().expect("a surface program"))
        .files
        .iter()
        .filter_map(|f| {
            Path::new(&f.name)
                .strip_prefix(weir::stdlib::ROOT)
                .ok()?
                .to_str()
        })
        .collect();
    let keys = weir::surface::std_base_builds();
    let mut of = keys.iter().filter(|(modules, headers, _)| {
        *headers
            && modules
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>()
                == loaded
    });
    let (_, _, n) = of.next().expect("a base of the modules it loaded");
    assert!(of.next().is_none());
    *n
}

/// Documents loading different std modules each keep the base of std's lowering they were
/// lowered over (`lower::StdBase`): edited round robin, as the server analyses three open
/// documents, each set of modules is lowered once.
#[test]
fn documents_of_different_std_imports_build_one_base_each() {
    let cancel = AtomicBool::new(false);
    let doc = |m: &str, k: u64| format!("use std::{m};\n\nfn main() -> u64 {{\n    {k}\n}}\n");
    let modules = ["base64", "hex", "percent"];
    let path = |m: &str| format!("/tmp/std-base-{m}.weir");
    let load = |m: &str| {
        Analysis::load_watched(
            &path(m),
            &doc(m, 0),
            &FsLoader,
            server_load(),
            Some(quiet(&cancel)),
        )
        .unwrap_or_else(|_| panic!("uncancelled"))
    };
    let mut open: Vec<Analysis> = modules.iter().map(|m| load(m)).collect();
    for k in 1..4 {
        for (i, m) in modules.iter().enumerate() {
            let watch = Some(quiet(&cancel));
            let edited =
                open.remove(i)
                    .reanalyse(&path(m), &doc(m, k), &FsLoader, server_load(), watch);
            open.insert(i, edited.unwrap_or_else(|_| panic!("uncancelled")));
        }
    }
    for an in &open {
        assert!(an.program().is_ok());
        assert_eq!(base_builds(an), 1);
    }
}

/// An analysis waiting for the base of std's lowering another analysis builds returns once
/// cancelled, holding the base for its next analysis, which the build serves
/// (docs/state-machines.md L-StdBase).
#[test]
fn a_cancelled_analysis_returns_while_std_base_builds() {
    let (path, src) = (
        "/tmp/std-base-glob.weir",
        "use std::glob;\n\nfn main() -> u64 {\n    1\n}\n",
    );
    let building = || {
        let keys = weir::surface::std_base_builds();
        keys.iter()
            .any(|(m, headers, n)| *headers && *n == 1 && m.contains(&"glob.weir"))
    };
    std::thread::scope(|s| {
        let builder = std::thread::Builder::new()
            .stack_size(weir::STACK_BYTES)
            .spawn_scoped(s, || Analysis::load(path, src, &FsLoader, server_load()))
            .expect("a thread");
        while !building() {
            std::thread::yield_now();
        }
        let cancelled = AtomicBool::new(true);
        let watch = Some(quiet(&cancelled));
        let waited = Analysis::load_watched(path, src, &FsLoader, server_load(), watch);
        let Err(earlier) = waited else {
            panic!("a cancelled analysis waited for std's base");
        };
        let built = builder.join().expect("built");
        let uncancelled = AtomicBool::new(false);
        let watch = Some(quiet(&uncancelled));
        let an = (earlier.reanalyse(path, src, &FsLoader, server_load(), watch))
            .unwrap_or_else(|_| panic!("uncancelled"));
        assert!(built.program().is_ok() && an.program().is_ok());
        assert_eq!(base_builds(&an), 1);
    });
}

/// A reference request lists the program's files' occurrences first, then std's, in the order
/// of their paths, each file's in position order: std's files' ids, their places in std, are
/// in path order.
#[test]
fn references_list_the_program_then_std_in_path_order() {
    let src = "use std::map::{HashMap};\nuse std::set::{HashSet};\n\nfn main() -> usize with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    let s: HashSet<u64> = HashSet::new();\n    s.insert(1);\n    m.len() + s.len()\n}\n";
    let an = Analysis::load("/tmp/std-base-refs.weir", src, &FsLoader, server_load());
    let at = src.find("HashMap<").expect("written") as u32;
    let nav = an.nav();
    let (_, target) = nav.at(weir::syntax::FileId::ENTRY, at).expect("resolved");
    let found: Vec<(bool, &str, u32)> = (nav.uses(target))
        .map(|s| {
            let name = an.sources().name(s.file);
            (name.starts_with(weir::stdlib::ROOT), name, s.lo)
        })
        .collect();
    assert!(found.iter().any(|(std, ..)| !std), "{found:?}");
    assert!(found.iter().any(|(std, ..)| *std), "{found:?}");
    assert!(found.is_sorted(), "{found:?}");
}

/// A `canon` resolution that would never end stops at its limit (R-Canon clause 13, decision
/// 10830): the server answers the diverging corpus case and its surface twin with their
/// R-Canon, naming the bounds followed, where it used to run without end.
#[test]
fn a_diverging_canon_resolution_is_published() {
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    let cases = [
        (
            "file:///tmp/R-canon-resolve-diverge.w",
            include_str!("corpus/reject/R-canon-resolve-diverge.w"),
            21,
            "it followed `Q: canon(Run<R>)` of `Run__W` first and `P: canon(Step<Q>)` of `Run__W` last",
        ),
        (
            "file:///tmp/R-canon-resolve-diverge-impls.weir",
            include_str!("surface/reject/R-canon-resolve-diverge-impls.weir"),
            22,
            "it followed `Q: canon(Run)` of `impl Run for W<P>` first and `P: canon(Step<Q>)` of `impl Run for W<P>` last",
        ),
    ];
    for (uri, src, line, chain) in cases {
        client.open(uri, src);
        let published = client.next_publish();
        let diags = publish_diags(&published);
        let at: Vec<(Option<&str>, i64)> = (diags.iter())
            .map(|d| (code_of(d), range_start(d).0))
            .collect();
        assert_eq!(at, [(Some("R-Canon"), line)], "{diags:?}");
        let msg = diags[0].get("message").and_then(Json::as_str);
        assert!(
            msg.is_some_and(|m| m.contains("did not end within the limit") && m.contains(chain)),
            "{msg:?}"
        );
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A watch that never cancels and drops its progress.
fn quiet(cancel: &AtomicBool) -> check::Watch<'_> {
    check::Watch {
        cancel,
        progress: &|_| {},
    }
}

#[test]
fn report_watched_honours_cancel_and_matches_report() {
    let src = "fn f(x: Int) -> Int { x +% 1 }\nfn main() -> Int { f(41) }\n";
    let prog = Analysis::new("cancel.w", src)
        .into_program()
        .expect("parses");

    let cancelled = AtomicBool::new(true);
    assert!(
        check::report(&prog, None, Some(quiet(&cancelled))).is_none(),
        "cancelled check must return None"
    );

    let uncancelled = AtomicBool::new(false);
    let got = check::report(&prog, None, Some(quiet(&uncancelled))).expect("uncancelled completes");
    let expected = check::report(&prog, None, None).expect("uncancellable");
    assert_eq!(got.diags, expected.diags);
    assert_eq!(got.interfaces(&prog), expected.interfaces(&prog));
    assert_eq!(got.summaries, expected.summaries);

    // A cancelled reusing check leaves what it would reuse to the next.
    let prior = Prior::Program(&prog);
    assert!(
        check::report(&prog, Some((prior, &expected)), Some(quiet(&cancelled))).is_none(),
        "cancelled reusing check must return None"
    );
    let reused = check::report(&prog, Some((prior, &expected)), Some(quiet(&uncancelled)))
        .expect("uncancelled reusing check completes");
    assert!(reused.rechecked.is_empty());
    assert!(reused.reused > 0);

    // So does an analysis's: its report after a cancelled one still reuses the earlier check.
    let an = Analysis::new("cancel.w", src);
    assert!(an.report().is_ok());
    let next = (an
        .reanalyse("cancel.w", src, &FsLoader, Default::default(), None)
        .ok())
    .expect("uncancelled");
    assert!(next.report_watched(quiet(&cancelled)).is_none());
    let r = next.report().expect("parses");
    assert!(r.rechecked.is_empty());
    assert!(r.reused > 0);
}

/// A watched check reports after every instance check, cold or reusing: `checked` counts up from
/// 1 over all rounds, rounds count from 1 and the next starts only when nothing is queued, and
/// the count ends at the instance checks its report records.
#[test]
fn watched_check_reports_every_instance_check() {
    let src = include_str!("../examples/core/kvd.w");
    let prog = Analysis::new("kvd.w", src).into_program().expect("parses");
    let uncancelled = AtomicBool::new(false);
    let watched = |reuse| {
        let ticks = RefCell::new(Vec::new());
        let tick = |p: check::Progress| ticks.borrow_mut().push(p);
        let watch = check::Watch {
            cancel: &uncancelled,
            progress: &tick,
        };
        let r = check::report(&prog, reuse, Some(watch)).expect("uncancelled");
        (r, ticks.into_inner())
    };
    let (cold, cold_ticks) = watched(None);
    let (warm, warm_ticks) = watched(Some((Prior::Program(&prog), &cold)));
    assert!(warm.rechecked.is_empty() && warm.reused > 0);
    for (r, ticks) in [(&cold, cold_ticks), (&warm, warm_ticks)] {
        let mut last: Option<check::Progress> = None;
        for p in ticks {
            let (round, checked) = match last {
                Some(l) if l.queued == 0 => (l.round + 1, l.checked + 1),
                Some(l) => (l.round, l.checked + 1),
                None => (1, 1),
            };
            assert_eq!((p.round, p.checked), (round, checked), "after {last:?}");
            last = Some(p);
        }
        let last = last.expect("a report per instance check");
        assert_eq!(last.queued, 0);
        assert_eq!(last.checked, r.rechecked.len() + r.reused);
    }
}

/// Where a token is in its work-done progress.
#[derive(Debug, PartialEq)]
enum Token {
    Created,
    Begun(i64),
    Ended,
}

/// A client showing work-done progress gets, for each analysis, a `window/workDoneProgress/create`
/// request, then `begin`, rising percentages and `end` on that token; one analysis's at a time,
/// each ended (a superseded one too), the last after the diagnostics it publishes. The server
/// takes the client's answers to its requests silently. A client that does not show progress
/// gets none.
#[test]
fn work_done_progress_over_the_protocol() {
    let caps = obj([("window", obj([("workDoneProgress", Json::Bool(true))]))]);
    let mut client = LspClient::start_with(obj([("capabilities", caps)]), &[]);
    let src = include_str!("../examples/kvd.weir");
    let uri = "file:///tmp/progress/kvd.weir";
    client.open(uri, src);
    client.change(uri, 2, &format!("{src}\n"));
    client.change(uri, 3, src);

    let mut tokens: HashMap<String, Token> = HashMap::new();
    let mut published = false;
    let active = |tokens: &HashMap<String, Token>| {
        (tokens.values())
            .filter(|t| matches!(t, Token::Begun(_)))
            .count()
    };
    while !published || active(&tokens) > 0 {
        let msg = client.recv();
        assert!(msg.get("error").is_none(), "{msg:?}");
        let params = msg.get("params").unwrap_or(&Json::Null);
        match msg.get("method").and_then(Json::as_str) {
            Some("window/workDoneProgress/create") => {
                let token = params.get("token").and_then(Json::as_str).expect("token");
                assert!(
                    tokens.insert(token.into(), Token::Created).is_none(),
                    "{token}"
                );
                let id = msg.get("id").expect("a request").clone();
                let reply = obj([("jsonrpc", text("2.0")), ("id", id), ("result", Json::Null)]);
                lsp::write_message(&mut client.stdin, &reply);
            }
            Some("$/progress") => {
                let token = params.get("token").and_then(Json::as_str).expect("token");
                let value = params.get("value").expect("value");
                let kind = value.get("kind").and_then(Json::as_str);
                let percent = value.get("percentage").and_then(Json::as_i64);
                let busy = active(&tokens);
                let state = tokens.get_mut(token).expect("a created token");
                *state = match (kind, &*state) {
                    (Some("begin"), Token::Created) => {
                        assert_eq!(busy, 0, "one analysis at a time");
                        Token::Begun(percent.unwrap_or(0))
                    }
                    (Some("report"), &Token::Begun(was)) => {
                        let now = percent.unwrap_or(was);
                        assert!(now >= was && now <= 100, "{was} then {now}");
                        Token::Begun(now)
                    }
                    (Some("end"), Token::Begun(_)) => Token::Ended,
                    (kind, state) => panic!("{kind:?} on {token} in {state:?}"),
                };
            }
            Some("textDocument/publishDiagnostics") => {
                let version = params.get("version").and_then(Json::as_i64);
                if version == Some(3) {
                    assert_eq!(active(&tokens), 1, "the publishing analysis has not ended");
                    published = true;
                }
            }
            _ => {}
        }
    }
    assert!(tokens.values().all(|t| *t == Token::Ended), "{tokens:?}");
    // The server answered nothing to the replies: the next message is this request's response.
    let request = obj([
        ("jsonrpc", text("2.0")),
        ("id", Json::Int(0)),
        ("method", text("textDocument/documentSymbol")),
        ("params", doc_uri_params(uri)),
    ]);
    lsp::write_message(&mut client.stdin, &request);
    let next = client.recv();
    assert_eq!(next.get("id"), Some(&Json::Int(0)), "{next:?}");
    assert!(next.get("result").is_some(), "{next:?}");
    assert_eq!(client.shutdown_and_exit(), 0);

    let mut plain = LspClient::start(&[]);
    plain.open("file:///tmp/progress/plain.w", "fn main() -> Int { 1 }\n");
    let first = plain.recv();
    assert_eq!(
        first.get("method").and_then(Json::as_str),
        Some("textDocument/publishDiagnostics"),
        "{first:?}"
    );
    assert_eq!(plain.shutdown_and_exit(), 0);
}

/// Each analysis takes a token of its own. The edits of `work_done_progress_over_the_protocol`
/// may reach the worker together and be analysed once, so here the second edit is sent only
/// after the first analysis has ended.
#[test]
fn a_second_analysis_takes_a_fresh_progress_token() {
    let caps = obj([("window", obj([("workDoneProgress", Json::Bool(true))]))]);
    let mut client = LspClient::start_with(obj([("capabilities", caps)]), &[]);
    let uri = "file:///tmp/progress/twice.w";
    let mut ended: Vec<String> = Vec::new();
    for version in 1..=2 {
        match version {
            1 => client.open(uri, "fn main() -> Int { 1 }\n"),
            v => client.change(uri, v, "fn main() -> Int { 2 }\n"),
        }
        loop {
            let msg = client.recv();
            let params = msg.get("params").unwrap_or(&Json::Null);
            let token = params.get("token").and_then(Json::as_str);
            match msg.get("method").and_then(Json::as_str) {
                Some("window/workDoneProgress/create") => {
                    let id = msg.get("id").expect("a request").clone();
                    let reply = obj([("jsonrpc", text("2.0")), ("id", id), ("result", Json::Null)]);
                    lsp::write_message(&mut client.stdin, &reply);
                }
                Some("$/progress") => {
                    let kind = params.get("value").and_then(|v| v.get("kind"));
                    if kind.and_then(Json::as_str) == Some("end") {
                        ended.push(token.expect("token").into());
                        break;
                    }
                }
                _ => {}
            }
        }
    }
    assert_ne!(ended[0], ended[1], "{ended:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// `textDocument/formatting` and `textDocument/codeAction`: `.weir` gets `weir fmt`'s output as
/// one whole-document edit, `.w` gets none; a machine-applicable fix of a check diagnostic on the
/// requested line is offered as a preferred quick fix carrying the fix's edit.
#[test]
fn formatting_and_code_actions_over_the_protocol() {
    let mut client = LspClient::start(&[
        ("documentFormattingProvider", Json::Bool(true)),
        ("codeActionProvider", Json::Bool(true)),
    ]);

    // Formatting: a non-canonical `.weir` gets one edit replacing the whole document.
    let fmt_uri = "file:///tmp/weir_lsp_fmt.weir";
    let fmt_src = "fn main() -> Int {   1 }\n";
    client.open(fmt_uri, fmt_src);
    let fmt = client.request("textDocument/formatting", doc_uri_params(fmt_uri));
    let edits = result_arr(&fmt);
    assert_eq!(edits.len(), 1);
    let want = weir::surface::read::format::format(fmt_src).expect("parses");
    assert_eq!(
        edits[0].get("newText").and_then(Json::as_str),
        Some(want.as_str())
    );

    // `.w` has no formatter: no edits.
    let w_uri = "file:///tmp/weir_lsp_fmt.w";
    client.open(w_uri, "fn main() -> Int { 1 }\n");
    let w_fmt = client.request("textDocument/formatting", doc_uri_params(w_uri));
    assert!(result_arr(&w_fmt).is_empty(), "{w_fmt:?}");

    // Code actions: the machine-applicable fix of R-Loan at line 7 (1-based).
    let fix_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/corpus/reject/R-excl-forward-suspend.w"
    );
    let fix_src = include_str!("corpus/reject/R-excl-forward-suspend.w");
    let fix_uri = format!("file://{fix_path}");
    client.open(&fix_uri, fix_src);
    let action_params = |line: i64| {
        obj([
            ("textDocument", obj([("uri", text(&fix_uri))])),
            (
                "range",
                obj([("start", lsp_pos(line, 0)), ("end", lsp_pos(line, 0))]),
            ),
            ("context", obj([("diagnostics", Json::Arr(vec![]))])),
        ])
    };
    let on_line = client.request("textDocument/codeAction", action_params(6));
    let preferred: Vec<&Json> = (result_arr(&on_line).iter())
        .filter(|a| a.get("isPreferred") == Some(&Json::Bool(true)))
        .collect();
    let [fix] = preferred[..] else {
        panic!("one preferred quick fix: {on_line:?}");
    };
    assert_eq!(fix.get("kind").and_then(Json::as_str), Some("quickfix"));
    let changes = fix
        .get("edit")
        .and_then(|e| e.get("changes"))
        .and_then(|c| c.get(fix_uri.as_str()))
        .and_then(Json::as_arr)
        .expect("edit for this document");
    let oracle = diagnostics::collect(
        &Analysis::load(fix_path, fix_src, &FsLoader, Default::default()),
        Scope::Check,
    );
    let want = (oracle.iter())
        .filter(|d| d.primary.line == 7)
        .flat_map(|d| &d.fixes)
        .find(|f| f.class == FixClass::MachineApplicable)
        .expect("a machine-applicable fix on line 7");
    let got: Vec<(i64, i64, Option<&str>)> = (changes.iter())
        .map(|c| {
            let (l, ch) = range_start(c);
            (l, ch, c.get("newText").and_then(Json::as_str))
        })
        .collect();
    let want: Vec<(i64, i64, Option<&str>)> = (want.edits.iter())
        .map(|e| {
            (
                i64::from(e.location.line) - 1,
                i64::from(e.location.col) - 1,
                Some(e.new_text.as_str()),
            )
        })
        .collect();
    assert_eq!(got, want);

    // Off the diagnostic's line (line 1 is a comment): no actions.
    let off_line = client.request("textDocument/codeAction", action_params(1));
    assert!(result_arr(&off_line).is_empty(), "{off_line:?}");

    // R-Canon's missing `Debug` help has no edit (decision 12472): its line offers no action.
    let help_uri = "file:///tmp/weir_lsp_no_debug.weir";
    let help_src = "enum Colour { Red }\n\
                    fn main() -> Int with Panic {\n    \
                        let r: Result<Int, Colour> = Ok(1);\n    \
                        r.unwrap()\n\
                    }\n";
    client.open(help_uri, help_src);
    let help_params = obj([
        ("textDocument", obj([("uri", text(help_uri))])),
        (
            "range",
            obj([("start", lsp_pos(3, 0)), ("end", lsp_pos(3, 0))]),
        ),
        ("context", obj([("diagnostics", Json::Arr(vec![]))])),
    ]);
    let help = client.request("textDocument/codeAction", help_params);
    assert!(result_arr(&help).is_empty(), "{help:?}");
    let oracle = diagnostics::collect(
        &Analysis::new_surface("no_debug.weir", help_src, &weir::surface::NoFiles),
        Scope::Check,
    );
    assert!(
        (oracle.iter()).any(|d| d.fixes.iter().any(|f| f.edits.is_empty())),
        "{oracle:?}"
    );

    assert_eq!(client.shutdown_and_exit(), 0);
}

/// `documentSymbol`, `references`, hole hover and the `type_in` fallback over the protocol.
#[test]
fn symbols_references_and_hole_hover_over_the_protocol() {
    let src = "struct Point { x: Int }\n\
               \n\
               trait Show { fn show(self) -> Str; }\n\
               \n\
               impl Show for Point { fn show(self) -> Str { \"p\" } }\n\
               \n\
               fn helper(x: Int) -> Int { x + 1 }\n\
               fn main() -> Int { helper(1) + helper(2) }\n";
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/weir_lsp_refs.weir";
    client.open(uri, src);

    let syms = client.request("textDocument/documentSymbol", doc_uri_params(uri));
    let items = result_arr(&syms);
    let name_of = |s: &Json| {
        s.get("name")
            .and_then(Json::as_str)
            .unwrap_or("")
            .to_string()
    };
    let names: Vec<String> = items.iter().map(name_of).collect();
    assert_eq!(
        names,
        ["Point", "Show", "impl Show for Point", "helper", "main"]
    );
    let kinds: Vec<i64> = (items.iter())
        .filter_map(|s| s.get("kind").and_then(Json::as_i64))
        .collect();
    assert_eq!(kinds, [23, 11, 19, 12, 12]);
    let children = |i: usize| -> Vec<String> {
        (items[i].get("children").and_then(Json::as_arr))
            .map(|c| c.iter().map(name_of).collect())
            .unwrap_or_default()
    };
    assert_eq!(children(1), ["show"]);
    assert_eq!(children(2), ["show"]);

    // References to `helper` (declared on line 7, 0-based 6): its two calls on line 8.
    let calls = client.request(
        "textDocument/references",
        references_params(uri, 6, 3, false),
    );
    assert_eq!(starts(&calls), [(7, 19), (7, 31)]);
    assert!((result_arr(&calls).iter()).all(|l| l.get("uri").and_then(Json::as_str) == Some(uri)));
    let with_decl = client.request(
        "textDocument/references",
        references_params(uri, 6, 3, true),
    );
    assert_eq!(result_arr(&with_decl).len(), 3);

    // The type fallback: the literal `1` in `helper(1)` is an `Int` expression.
    let lit = client.request("textDocument/hover", doc_pos(uri, 7, 26));
    assert!(hover_value(&lit).contains("Int"), "{lit:?}");

    // A hole's hover shows its W-Hole diagnostic (corpus R-hole-untyped: `?any` on line 8).
    let hole_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/corpus/reject/R-hole-untyped.w"
    );
    let hole_src = include_str!("corpus/reject/R-hole-untyped.w");
    let hole_uri = format!("file://{hole_path}");
    client.open(&hole_uri, hole_src);
    let hole = client.request("textDocument/hover", doc_pos(&hole_uri, 7, 12));
    let an = Analysis::new(hole_path, hole_src);
    let w_hole = (an.report().expect("parses").diags.iter())
        .find(|d| d.rule == Rule::Hole)
        .expect("a W-Hole diagnostic");
    let message = w_hole.message(an.sources());
    assert!(hover_value(&hole).contains(&message), "{hole:?}");

    // A surface document's hole hovers with its types and capabilities as the file writes them
    // (`tests/cli/hole_types.weir`: `?boxed` in `boxes<r>`).
    let surface_path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/cli/hole_types.weir");
    let surface_src = include_str!("cli/hole_types.weir");
    let surface_uri = format!("file://{surface_path}");
    client.open(&surface_uri, surface_src);
    let (line, character) = needle_pos(surface_src, "?boxed", 0, 1);
    let hole = client.request("textDocument/hover", doc_pos(&surface_uri, line, character));
    let want = "`?boxed` is an unfilled hole\n\
                - expected type: Box<Int> in r\n\
                - capability in scope: h: Alloc\n\
                - capability in scope: c: Alloc in r\n\
                - live value needing drop: a: Box<Int>\n\
                - live value needing drop: b: Box<Int> in r";
    assert!(hover_value(&hole).contains(want), "{hole:?}");

    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Across a module file: a call in the entry resolves to its definition there, and so does the
/// name in the `use` that imports it; references from the call include that declaration and the
/// `use`; the module file's own `pub` item hovers as its interface.
#[test]
fn module_file_navigation_over_the_protocol() {
    let dir = Scratch::new("lsp-modules");
    let util_src = "pub fn double(x: Int) -> Int { x + x }\n";
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, util_src).expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, main_src).expect("write main");
    let main_uri = format!("file://{}", main_path.display());
    let util_uri = format!("file://{}", util_path.display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&main_uri, main_src);
    let def = client.request("textDocument/definition", doc_pos(&main_uri, 2, 20));
    let target = def.get("result").expect("definition");
    assert_eq!(
        target.get("uri").and_then(Json::as_str),
        Some(util_uri.as_str())
    );
    assert_eq!(range_start(target).0, 0);
    let via_use = client.request("textDocument/definition", doc_pos(&main_uri, 0, 11));
    assert_eq!(via_use.get("result"), def.get("result"), "{via_use:?}");

    let refs = client.request(
        "textDocument/references",
        references_params(&main_uri, 2, 20, true),
    );
    let mut sites: Vec<(&str, i64)> = (result_arr(&refs).iter())
        .filter_map(|l| Some((l.get("uri").and_then(Json::as_str)?, range_start(l).0)))
        .collect();
    sites.sort_unstable();
    let mut want = [
        (main_uri.as_str(), 0),
        (main_uri.as_str(), 2),
        (util_uri.as_str(), 0),
    ];
    want.sort_unstable();
    assert_eq!(sites, want, "{refs:?}");

    client.open(&util_uri, util_src);
    let hover = client.request("textDocument/hover", doc_pos(&util_uri, 0, 8));
    assert!(hover_value(&hover).contains("double"), "{hover:?}");

    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The params of the next `publishDiagnostics` for `uri` that `want` accepts, skipping others.
fn publish_to(client: &mut LspClient, uri: &str, want: impl Fn(&[Json]) -> bool) -> Json {
    loop {
        let p = client.next_publish();
        if p.get("uri").and_then(Json::as_str) == Some(uri) && want(publish_diags(&p)) {
            return p;
        }
    }
}

/// Editing an open module re-analyses the open documents that import it: their navigation and
/// diagnostics follow the module's new text, not the text their last analysis loaded
/// (docs/state-machines.md, LSP issue L1).
#[test]
fn an_edited_module_refreshes_its_importers_over_the_protocol() {
    let dir = Scratch::new("lsp-module-edit");
    let util_src = "pub fn double(x: Int) -> Int { x + x }\n";
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, util_src).expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, main_src).expect("write main");
    let main_uri = format!("file://{}", main_path.display());
    let util_uri = format!("file://{}", util_path.display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&main_uri, main_src);
    client.open(&util_uri, util_src);
    publish_to(&mut client, &main_uri, <[Json]>::is_empty);
    client.assert_definition(&main_uri, "before the edit", (2, 20), (0, 7));

    client.change(&util_uri, 2, &format!("\n\n{util_src}"));
    client.assert_definition(&main_uri, "after the edit", (2, 20), (2, 7));

    client.change(&util_uri, 3, "pub fn twice(x: Int) -> Int { x + x }\n");
    let broken = publish_to(&mut client, &main_uri, |d| !d.is_empty());
    client.change(&util_uri, 4, util_src);
    publish_to(&mut client, &main_uri, <[Json]>::is_empty);
    assert!(!publish_diags(&broken).is_empty());
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Diagnostics an analysis published to a module file are cleared once no open document's
/// analysis reports them: closing the importer clears them, and the diagnostics worker, the one
/// publisher, publishes nothing for a document after its close (docs/state-machines.md, LSP
/// issue L2).
#[test]
fn closing_an_importer_clears_its_module_diagnostics_over_the_protocol() {
    let dir = Scratch::new("lsp-module-close");
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, "pub fn double(x: Int) -> Int { x + y }\n").expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, main_src).expect("write main");
    let main_uri = format!("file://{}", main_path.display());
    let util_uri = format!("file://{}", util_path.display());
    let other_uri = format!("file://{}", dir.join("other.weir").display());

    let mut client = LspClient::start(&[]);
    for round in 0..3 {
        client.open(&main_uri, main_src);
        publish_to(&mut client, &util_uri, |d| !d.is_empty());
        client.notify("textDocument/didClose", doc_uri_params(&main_uri));
        publish_to(&mut client, &util_uri, <[Json]>::is_empty);
        // The worker reads its queue in order: once it has published `other`, it has applied
        // the close, and nothing for `main` may follow the close's own clearing.
        client.open(&other_uri, &format!("fn main() -> Int {{ {round} }}\n"));
        let mut last_main = None;
        loop {
            let p = client.next_publish();
            match p.get("uri").and_then(Json::as_str) {
                Some(u) if u == main_uri => last_main = Some(p),
                Some(u) if u == other_uri => break,
                _ => {}
            }
        }
        if let Some(p) = last_main {
            assert!(publish_diags(&p).is_empty(), "round {round}: {p:?}");
        }
        client.notify("textDocument/didClose", doc_uri_params(&other_uri));
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A module two open documents import shows each diagnostic their analyses both report there
/// once (decision 5907: `WorkerState::publish` keeps a diagnostic only when no equal one is
/// kept; kills `src/lsp/worker.rs: replace == with != in WorkerState::publish`).
#[test]
fn a_module_two_importers_load_shows_their_shared_diagnostic_once() {
    let dir = Scratch::new("lsp-module-shared");
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, "pub fn double(x: Int) -> Int { x + y }\n").expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    let util_uri = format!("file://{}", util_path.display());
    let uris: Vec<String> = ["a.weir", "b.weir"]
        .iter()
        .map(|f| {
            let path = dir.join(f);
            std::fs::write(&path, main_src).expect("write importer");
            format!("file://{}", path.display())
        })
        .collect();

    let mut client = LspClient::start(&[]);
    client.open(&uris[0], main_src);
    let one = publish_to(&mut client, &util_uri, |d| !d.is_empty());
    assert_eq!(publish_diags(&one).len(), 1, "{one:?}");
    // The second importer's analysis publishes the module again, its diagnostic equal to the
    // first's.
    client.open(&uris[1], main_src);
    let both = publish_to(&mut client, &util_uri, |_| true);
    assert_eq!(publish_diags(&both), publish_diags(&one), "{both:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A program using std and effect inclusion (decision 1220): the smoke run that found decision
/// 1530's gaps.
const STD_NAV_SRC: &str = r#"use std::time::{Clock};
use std::task::{Tasks};
use std::sim::{Draws, world};

effect Ping {
    fn ping() -> Int;
}

effect Pong : Ping default shared cross {
    fn pong() -> Int;
}

fn nap(name: Str, d: Int) with Clock {
    Clock.sleep(d);
    event(name)
}

fn main() -> Int with Alloc, Panic {
    world(0, Draws::Seed(1), || {
        spawn(|| nap("slow", 30));
        Clock.sleep(20);
        Clock.now()
    })
}
"#;

/// The file a location names, and the text of its range's first line from its start.
fn location_file(loc: &Json) -> (std::path::PathBuf, String) {
    let uri = loc.get("uri").and_then(Json::as_str).expect("uri");
    let path = std::path::PathBuf::from(uri.strip_prefix("file://").expect("a file URI"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{uri}: {e}"));
    let (line, character) = range_start(loc);
    let at = text.lines().nth(line as usize).expect("range line");
    (path, at[character as usize..].to_string())
}

/// Decision 1530: a location in std names a file the client can open, with no client-side
/// support: the read-only copy of std's files in the per-user cache (`XDG_CACHE_HOME/weir`),
/// in a directory named by the hash of their texts, written once and rewritten when altered.
#[test]
fn definition_into_std_opens_its_copy_over_the_protocol() {
    let cache = Scratch::new("lsp-std-cache");
    let dir = Scratch::new("lsp-std");
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, STD_NAV_SRC).expect("write main");
    let uri = format!("file://{}", main_path.display());
    let env = [("XDG_CACHE_HOME", cache.path())];
    let copies = || -> Vec<std::path::PathBuf> {
        let entries = std::fs::read_dir(cache.join("weir")).expect("the per-user cache");
        (entries.flatten())
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .is_some_and(|n| n.to_string_lossy().starts_with("std-"))
            })
            .collect()
    };
    let definition = |client: &mut LspClient, needle: &str| {
        let (line, character) = needle_pos(STD_NAV_SRC, needle, 0, 0);
        let res = client.request("textDocument/definition", doc_pos(&uri, line, character));
        res.get("result").expect("definition").clone()
    };

    let mut client = LspClient::start_env(obj([]), &env, &NAV_CAPS);
    client.open(&uri, STD_NAV_SRC);
    // A name in a `use` list navigates as a use of the item does.
    for (needle, file, std_text) in [
        ("spawn(", "task.weir", include_str!("../std/task.weir")),
        ("world(", "sim.weir", include_str!("../std/sim.weir")),
        ("world}", "sim.weir", include_str!("../std/sim.weir")),
    ] {
        let loc = definition(&mut client, needle);
        let (path, at) = location_file(&loc);
        assert_eq!(
            copies(),
            [path.parent().expect("dir").to_path_buf()],
            "{loc:?}"
        );
        assert_eq!(path.file_name().and_then(|n| n.to_str()), Some(file));
        assert_eq!(std::fs::read_to_string(&path).expect("copy"), std_text);
        assert!(
            at.starts_with(&needle[..needle.len() - 1]),
            "{needle}: {at}"
        );
        let meta = std::fs::metadata(&path).expect("metadata");
        assert!(meta.permissions().readonly(), "{}", path.display());
    }
    let (line, character) = needle_pos(STD_NAV_SRC, "world(", 0, 0);
    let refs = client.request(
        "textDocument/references",
        references_params(&uri, line, character, true),
    );
    let (decl, at) = location_file(&result_arr(&refs)[0]);
    assert_eq!(
        decl.parent(),
        copies().first().map(|p| p.as_path()),
        "{refs:?}"
    );
    assert!(at.starts_with("world"), "{at}");
    let tampered = definition(&mut client, "spawn(");

    // Opened, the copy is checked as std is, a library of package `std` (decision 1531): no
    // W-Name for its missing `main`, and no other diagnostic.
    let copy_uri = tampered.get("uri").and_then(Json::as_str).expect("uri");
    let (copy, _) = location_file(&tampered);
    let copy_src = std::fs::read_to_string(&copy).expect("copy");
    client.open(copy_uri, &copy_src);
    let published = loop {
        let p = client.next_publish();
        if p.get("uri").and_then(Json::as_str) == Some(copy_uri) {
            break p;
        }
    };
    assert!(publish_diags(&published).is_empty(), "{published:?}");
    assert_eq!(client.shutdown_and_exit(), 0);

    // A copy someone altered is rewritten by the next server that names a place in std.
    let (path, _) = location_file(&tampered);
    let mut perms = std::fs::metadata(&path).expect("metadata").permissions();
    #[allow(clippy::permissions_set_readonly_false)]
    perms.set_readonly(false);
    std::fs::set_permissions(&path, perms).expect("chmod");
    std::fs::write(&path, "tampered").expect("tamper");
    let mut client = LspClient::start_env(obj([]), &env, &NAV_CAPS);
    client.open(&uri, STD_NAV_SRC);
    assert_eq!(definition(&mut client, "spawn("), tampered);
    let text = std::fs::read_to_string(&path).expect("copy");
    assert_eq!(text, include_str!("../std/task.weir"));
    assert_eq!(copies().len(), 1);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Decision 1530: hover names std's items as the program's author writes them, as diagnostics
/// do (never the Core W `Clock__std__time`): a function by its surface signature, an effect by
/// the name its file imports it under (`Clock`, decision 2500); and hover on an effect's name
/// (at its declaration, as a parent, in a row) shows its declaration: its surface `default`, and
/// every op with its kind and signature, those it includes from its parent first.
#[test]
fn hover_names_std_items_and_shows_effects_over_the_protocol() {
    let uri = "file:///tmp/lsp-std-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, STD_NAV_SRC);
    let mut hover = |needle: &str, nth: usize, delta: usize| {
        let (line, character) = needle_pos(STD_NAV_SRC, needle, nth, delta);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        let value = hover_value(&res).to_string();
        assert!(!value.contains("__std__"), "{needle}: {value}");
        value
    };
    assert_eq!(
        hover("nap(\"slow\"", 0, 0),
        "```weir\nfn nap(name: Str, d: Int) with Clock\n```"
    );
    // A function of std shows its signature as its file writes it, then its doc comment.
    let world = hover("world(", 0, 0);
    assert!(
        world.starts_with("```weir\npub fn world<T: drops {Alloc}>(") && !world.contains("bound "),
        "{world}"
    );
    let ping = "```weir\neffect Ping {\n    tail op ping() -> Int;\n}\n```";
    assert!(
        hover("Ping {", 0, 0).starts_with(ping),
        "at its declaration"
    );
    assert!(hover(": Ping", 0, 2).starts_with(ping), "as a parent");
    let pong = hover("Pong", 0, 0);
    assert!(
        pong.starts_with(
            "```weir\neffect Pong : Ping default shared cross {\n    tail op ping() -> Int; // from Ping\n    \
             tail op pong() -> Int;\n}\n```"
        ),
        "{pong}"
    );
    let clock = hover("with Clock", 0, 5);
    assert!(
        clock.starts_with(
            "```weir\neffect std::time::Clock default migrates {\n    tail op now() -> Int;\n    \
             once op sleep(d: Int) -> Unit;\n}\n```"
        ),
        "{clock}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Hover on a call of a built-in shows its `#[builtin]` declaration in std and its doc comment
/// (surface.md §3 "Built-in declarations"): a prelude one by its bare name, a home's through
/// its `use` and through its path from the root.
#[test]
fn hover_shows_builtin_declarations_over_the_protocol() {
    let src = "use std::raw::{ptr_null};\n\nfn main() -> Bool with Alloc, Panic {\n    \
               let r = rc(1);\n    let p: Ptr<Int> = ptr_null();\n    \
               *r == 1 && std::raw::ptr_is_null(p)\n}\n";
    let uri = "file:///tmp/lsp-builtin-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let mut hover = |needle: &str| {
        let (line, character) = needle_pos(src, needle, 0, 0);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        hover_value(&res).to_string()
    };
    for (needle, decl) in [
        ("rc(1)", "pub fn rc<"),
        ("ptr_null()", "pub fn ptr_null<"),
        ("ptr_is_null(p)", "pub fn ptr_is_null<"),
    ] {
        let value = hover(needle);
        let (code, doc) = value.split_once("```\n").unwrap_or((&value, ""));
        assert!(
            code.contains(decl) && !doc.trim().is_empty(),
            "{needle}: {value}"
        );
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Hover shows the doc comment (surface.md §15) of the item, method, op, field or named impl the
/// identifier names, after its signature or declaration, at a use and at the declaration; a local
/// has none. A named impl's name sits in its own node (`ImplName`), which takes no doc comment, so
/// its doc is the `impl`'s (decision 5105).
#[test]
fn hover_shows_doc_comments_over_the_protocol() {
    const SRC: &str = "\
/// Counts things.
pub effect Tally {
    /// Adds one.
    fn bump();
}

/// A pair of counts.
struct Pair {
    /// The left count.
    left: Int,
    right: Int,
}

impl Pair {
    /// The sum, wrapping.
    fn total(&self) -> Int {
        self.left +% self.right
    }
}

trait Weigh {
    fn weight(&self) -> Int;
}

impl Weigh for Int {
    fn weight(&self) -> Int {
        *self
    }
}

/// Weighs any value at one.
impl One<T: reflect(Weigh)> Weigh for T {
    fn weight(&self) -> Int {
        1
    }
}

impl Weigh for Pair = One;

/// Doubles `x`.
fn twice(x: Int) -> Int with Tally {
    bump();
    x +% x
}

fn main() -> Int {
    let p = Pair { left: 1, right: 2 };
    p.total() +% p.left
}
";
    let uri = "file:///tmp/lsp-doc-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, SRC);
    let mut hover = |needle: &str, nth: usize| {
        let (line, character) = needle_pos(SRC, needle, nth, 0);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        hover_value(&res).to_string()
    };
    let twice = hover("twice", 0);
    assert!(twice.contains("Doubles `x`."), "{twice}");
    assert!(
        hover("total()", 0).contains("The sum, wrapping."),
        "a method"
    );
    assert!(hover("bump();", 1).contains("Adds one."), "an op");
    assert!(hover("left +%", 0).contains("The left count."), "a field");
    assert!(hover("Tally {", 0).contains("Counts things."), "an effect");
    let named = hover("One;", 0);
    assert!(
        named.contains("Weighs any value at one."),
        "a named impl: {named}"
    );
    assert!(!hover("p.total", 0).contains("Doubles"), "a local");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Hover on a `?` that converts its error names the conversion variant it wraps by, whether it
/// throws or returns it; on one that throws its operand's own error it names none (surface.md
/// §5). Only the `?` itself answers: not its operand, not the position just past it.
#[test]
fn hover_names_the_variant_a_converting_try_wraps_by() {
    const SRC: &str = "\
enum SqlError: copy {
    Timeout,
}

enum AppError: copy {
    from Sql(SqlError),
}

fn query() -> Result<Int, SqlError> {
    Err(SqlError::Timeout)
}

fn load() -> Int with Throw<AppError> {
    query()?
}

fn exact() -> Int with Throw<SqlError> {
    query()?
}

fn ret() -> Result<Int, AppError> {
    let n = query()?;
    Ok(n)
}

fn main() -> Int {
    0
}
";
    let uri = "file:///tmp/lsp-try-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, SRC);
    let mut hover = |needle: &str, nth: usize, delta: usize| {
        let (line, character) = needle_pos(SRC, needle, nth, delta);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        hover_value(&res).to_string()
    };
    let converting = hover("?", 0, 0);
    assert!(
        converting.contains("`?` converts: an `Err(e)` throws `AppError::Sql(e)`"),
        "{converting}"
    );
    let exact = hover("?", 1, 0);
    assert!(!exact.contains("converts"), "{exact}");
    let operand = hover("query()?", 0, 0);
    assert!(!operand.contains("converts"), "{operand}");
    let past = hover("query()?", 0, "query()?".len());
    assert!(!past.contains("converts"), "{past}");
    // A `?` that returns its converted error from a `Result` function says so.
    let returning = hover("?", 2, 0);
    assert!(
        returning.contains("`?` converts: an `Err(e)` returns `Err(AppError::Sql(e))`"),
        "{returning}"
    );
    let operand = hover("query()?", 2, 0);
    assert!(!operand.contains("converts"), "{operand}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A `weir.pkg` package's program is checked against its committed `.iface`: a `pub` item the
/// empty `main.iface` does not list is reported as R-Interface.
#[test]
fn package_interface_diagnostic_over_the_protocol() {
    let dir = Scratch::new("lsp-package");
    std::fs::write(dir.join("weir.pkg"), "package demo\n").expect("write manifest");
    std::fs::write(dir.join("main.iface"), "").expect("write iface");
    let src = "pub fn answer() -> Int { 42 }\n\nfn main() -> Int { answer() }\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, src).expect("write main");
    let uri = format!("file://{}", main_path.display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&uri, src);
    let published = client.next_publish();
    let diags = publish_diags(&published);
    assert!(
        diags.iter().any(|d| code_of(d) == Some("R-Interface")),
        "{diags:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A package's dependency resolves in the editor as on the command line (decision 4100): the
/// entry `use`s a path dependency through its alias, under a ceiling it meets, and the server
/// publishes no diagnostic for it.
#[test]
fn package_dependency_resolves_over_the_protocol() {
    let dir = Scratch::new("lsp-deps");
    std::fs::create_dir_all(dir.join("geometry")).expect("mkdir");
    std::fs::create_dir_all(dir.join("shop")).expect("mkdir");
    std::fs::write(dir.join("geometry/weir.pkg"), "package geometry\n").expect("write");
    std::fs::write(
        dir.join("geometry/area.weir"),
        "pub fn square(side: Int) -> Int with Panic {\n    side * side\n}\n",
    )
    .expect("write");
    let iface = format!(
        "{}\npub fn square__geometry__area[Panic: Panic](side: Int) -> Int\n  bound Panic: Panic {{ panic: terminal }} any\n  scheduling point: Panic not quiet\n",
        weir::check::INTERFACE_HEADER
    );
    std::fs::write(dir.join("geometry/area.iface"), iface).expect("write");
    let manifest = "package shop\ndep geo path ../geometry with { Panic }\n";
    std::fs::write(dir.join("shop/weir.pkg"), manifest).expect("write");
    let src = "use geo::area::{square};\n\nfn main() -> Int with Panic {\n    square(3)\n}\n";
    let main_path = dir.join("shop/main.weir");
    std::fs::write(&main_path, src).expect("write main");
    let uri = format!("file://{}", main_path.display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&uri, src);
    let published = client.next_publish();
    let diags = publish_diags(&published);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// One binder, field, method, op, variant, type and region parameter and item of each kind;
/// `broken` is a check error in the same file, which must not stop navigation.
const NAV_SRC: &str = r#"struct Point { x: Int, y: Int }
enum Shape { Dot(Int), Line(Point) }
effect Admit {
    fn release(n: Int);
}
handler Quota for Admit {
    fn release(n: Int) {
        ()
    }
}
impl Point {
    fn sum(&self) -> Int {
        self.x + self.y
    }
}
fn first<T>(v: T) -> T {
    let kept = v;
    kept
}
fn spend(p: Point, s: Shape) -> Int with Admit {
    Admit.release(p.x);
    let q = Point { x: 1, y: 2 };
    let shape = Dot(p.sum());
    let w = first(q.y);
    match s {
        Dot(k) => k,
        Line(l) => l.x,
    }
}
fn broken() -> Int {
    let z: Bool = 1;
    0
}
fn keep<r>(b: Box<Int> in r) -> Int with Free in r {
    Box::into_inner(b)
}
"#;

const W_NAV_SRC: &str = r#"struct Point: forget copy { x: Int, y: Int }
effect Admit { tail op release(n: Int) -> Unit; }
fn spend[ad: Admit](p: Point) -> Int {
    let k = p.x;
    ad.release(k);
    k
}
fn twice[ad: Admit](p: Point) -> Int {
    spend[ad](p)
}
"#;

/// Go-to-definition, references and document highlight for every binder kind the navigation index
/// records, with a check error elsewhere in the file.
#[test]
fn navigation_resolves_every_binder_kind_over_the_protocol() {
    let uri = "file:///tmp/weir_lsp_nav.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, NAV_SRC);
    let cases: [(&str, &str, usize, &str, usize); 12] = [
        ("local", "kept\n", 0, "kept =", 0),
        ("parameter", "= v;", 2, "v: T", 0),
        ("field access", "p.x", 2, "x: Int, y", 0),
        ("field literal", "x: 1", 0, "x: Int, y", 0),
        ("pattern binder", "=> k,", 3, "k) => k", 0),
        ("method via receiver", "sum()", 0, "sum(&self)", 0),
        ("op at perform", "release(p.x)", 0, "release(n: Int);", 0),
        (
            "op at handler clause",
            "release(n: Int) {",
            0,
            "release(n: Int);",
            0,
        ),
        ("variant", "Dot(p.sum", 0, "Dot(Int)", 0),
        ("type parameter", "T) -> T", 0, "T>(v", 0),
        ("struct item", "Point { x: 1", 0, "Point { x", 0),
        ("region parameter", "Box<Int> in r)", 12, "r>(b", 0),
    ];
    for (label, use_at, delta, decl_at, decl_delta) in cases {
        let from = needle_pos(NAV_SRC, use_at, 0, delta);
        let decl = needle_pos(NAV_SRC, decl_at, 0, decl_delta);
        client.assert_definition(uri, label, from, decl);
    }

    // `kept` is declared on line 16 and used on line 17: references and the highlight of the pair.
    let kept_decl = needle_pos(NAV_SRC, "kept =", 0, 0);
    let kept_use = needle_pos(NAV_SRC, "kept\n", 0, 0);
    let mut want = vec![kept_decl, kept_use];
    want.sort();
    let refs = client.request(
        "textDocument/references",
        references_params(uri, kept_use.0, kept_use.1, true),
    );
    let mut got = starts(&refs);
    got.sort();
    assert_eq!(got, want, "{refs:?}");
    let hl = client.request(
        "textDocument/documentHighlight",
        doc_pos(uri, kept_decl.0, kept_decl.1),
    );
    let mut got = starts(&hl);
    got.sort();
    assert_eq!(got, want, "{hl:?}");

    // The field `x`: the `self.x` read, the access, the literal and the `l.x` of the match arm.
    let x_decl = needle_pos(NAV_SRC, "x: Int, y", 0, 0);
    let refs = client.request(
        "textDocument/references",
        references_params(uri, x_decl.0, x_decl.1, false),
    );
    let lines: Vec<i64> = starts(&refs).iter().map(|p| p.0).collect();
    for line in [12, 20, 21, 26] {
        assert!(lines.contains(&line), "field x uses on lines {lines:?}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Navigation survives a parse error: the snapshot of the last good analysis maps the offsets of
/// the unchanged prefix (the edit appends a line that does not parse).
#[test]
fn navigation_survives_a_parse_error_over_the_protocol() {
    let uri = "file:///tmp/weir_lsp_nav_parse.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, NAV_SRC);
    // The diagnostics worker's analysis of the good text is the snapshot; no query precedes the edit.
    client.next_publish();
    client.change(uri, 2, &format!("{NAV_SRC}fn oops() -> Int {{ (1 + \n"));
    client.assert_definition(
        uri,
        "local after a parse error",
        needle_pos(NAV_SRC, "kept\n", 0, 0),
        needle_pos(NAV_SRC, "kept =", 0, 0),
    );
    client.assert_definition(
        uri,
        "pattern binder after a parse error",
        needle_pos(NAV_SRC, "=> k,", 0, 3),
        needle_pos(NAV_SRC, "k) => k", 0, 0),
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A use that ends the text has its range: the edit cuts the text right after the last use of
/// `one`, which the snapshot of the last good analysis still maps, and its span ends at the
/// text's end (decision 5906's line-start table; kills `src/lsp/text.rs: replace > with == in
/// Lines<'t>::span_range` at `hi > text.len()`).
#[test]
fn a_use_ending_the_text_keeps_its_range_over_the_protocol() {
    let uri = "file:///tmp/weir_lsp_nav_text_end.weir";
    let src = "fn one() -> Int { 1 }\n\nfn main() -> Int { one() }\n";
    let cut = &src[..src.rfind("one").expect("the use") + "one".len()];
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    client.next_publish();
    client.change(uri, 2, cut);
    let pos = |line, character| {
        Json::obj([
            ("line", Json::Int(line)),
            ("character", Json::Int(character)),
        ])
    };
    let range = |line, lo, hi| Json::obj([("start", pos(line, lo)), ("end", pos(line, hi))]);
    let ranges = |res: &Json| -> Vec<Json> {
        (res.get("result").and_then(Json::as_arr).expect("result"))
            .iter()
            .map(|r| r.get("range").expect("range").clone())
            .collect()
    };
    let want = vec![range(0, 3, 6), range(2, 19, 22)];
    let refs = client.request(
        "textDocument/references",
        references_params(uri, 0, 3, true),
    );
    assert_eq!(ranges(&refs), want, "{refs:?}");
    let hl = client.request("textDocument/documentHighlight", doc_pos(uri, 2, 20));
    assert_eq!(ranges(&hl), want, "{hl:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A use after an edit that does not parse moves with the text: the snapshot of the last good
/// analysis maps both ends of a span past the edit (`Edit::map_span`; kills its two
/// "delete field lo/hi from struct Span" mutants, which left an end at its offset in the old
/// text).
#[test]
fn a_use_past_an_unparsed_edit_moves_with_the_text_over_the_protocol() {
    let uri = "file:///tmp/weir_lsp_nav_mid_edit.weir";
    let src = "fn one() -> Int { 1 }\n\nfn main() -> Int { one() }\n";
    let edited = src.replacen("\n\n", "\nfn oops(\n\n", 1);
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    client.next_publish();
    client.change(uri, 2, &edited);
    let pos = |line, character| {
        Json::obj([
            ("line", Json::Int(line)),
            ("character", Json::Int(character)),
        ])
    };
    let range = |line, lo, hi| Json::obj([("start", pos(line, lo)), ("end", pos(line, hi))]);
    let ranges = |res: &Json| -> Vec<Json> {
        (res.get("result").and_then(Json::as_arr).expect("result"))
            .iter()
            .map(|r| r.get("range").expect("range").clone())
            .collect()
    };
    let refs = client.request(
        "textDocument/references",
        references_params(uri, 3, 20, true),
    );
    assert_eq!(
        ranges(&refs),
        vec![range(0, 3, 6), range(3, 19, 22)],
        "{refs:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A method's document symbol spans its whole declaration, name to body end, in a trait (a
/// provided method) and in an impl (`item_symbol`; kills its two "delete field hi from struct
/// Span" mutants, which ended the range at the name).
#[test]
fn a_method_symbol_spans_its_body_over_the_protocol() {
    let src = "trait Gauge {\n    fn level(&self) -> Int;\n    fn doubled(&self) -> Int {\n        self.level() *% 2\n    }\n}\n\nstruct Tank { v: Int }\n\nimpl Gauge for Tank {\n    fn level(&self) -> Int {\n        self.v\n    }\n}\n";
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/weir_lsp_method_ranges.weir";
    client.open(uri, src);
    let syms = client.request("textDocument/documentSymbol", doc_uri_params(uri));
    let items = result_arr(&syms);
    let child_range = |i: usize, j: usize| -> ((i64, i64), (i64, i64)) {
        let c = &(items[i].get("children").and_then(Json::as_arr)).expect("children")[j];
        let r = c.get("range").expect("range");
        let at = |k: &str| {
            let p = r.get(k).expect(k);
            let n = |f: &str| p.get(f).and_then(Json::as_i64).expect(f);
            (n("line"), n("character"))
        };
        (at("start"), at("end"))
    };
    // `doubled` (trait line 3, 0-based 2) and the impl's `level` (line 11, 0-based 10).
    assert_eq!(child_range(0, 1), ((2, 7), (4, 5)), "{syms:?}");
    assert_eq!(child_range(2, 0), ((10, 7), (12, 5)), "{syms:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Go-to-definition over `cases` (label, use needle, delta, declaration needle, delta) in `src`.
fn definitions_land(uri: &str, src: &str, cases: &[(&str, &str, usize, &str, usize)]) {
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    for &(label, use_at, delta, decl_at, decl_delta) in cases {
        let from = needle_pos(src, use_at, 0, delta);
        let decl = needle_pos(src, decl_at, 0, decl_delta);
        client.assert_definition(uri, label, from, decl);
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Core W navigation: a local, a capability parameter, an op at its perform, an item and a struct.
#[test]
fn w_file_navigation_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_nav.w",
        W_NAV_SRC,
        &[
            ("local", "    k\n}", 4, "k = p.x", 0),
            ("capability parameter", "ad.release", 0, "ad: Admit", 0),
            ("op at perform", "release(k)", 0, "release(n: Int)", 0),
            ("item", "spend[ad](p)\n}", 0, "spend[ad: Admit]", 0),
            ("struct", "Point) -> Int", 0, "Point: forget", 0),
        ],
    );
}

const PROJECTION_SRC: &str = r#"trait Iter {
    type Item;
    fn next(&mut self) -> Option<Self::Item>;
}
fn first<I: Iter>(it: &mut I, d: I::Item) -> I::Item {
    d
}
"#;

/// The owner of a projection `I::Item` is a use of the type parameter `I` (`Env::project`).
#[test]
fn projection_owner_navigates_to_its_type_parameter() {
    definitions_land(
        "file:///tmp/weir_lsp_projection.weir",
        PROJECTION_SRC,
        &[("projection's owner", "I::Item) ->", 0, "I: Iter", 0)],
    );
}

const BOUND_CALL_SRC: &str = "fn run<P: Fn(Int) -> Int>(parse: P, x: Int) -> Int with P::E {
    parse(x)
}
";

/// The callee of `parse(x)`, a value of a type parameter bounded by `Fn`, is a use of the local
/// `parse`: the bound's method the call elaborates to has no text of its own (decision 12600).
#[test]
fn bound_call_callee_navigates_to_its_local() {
    definitions_land(
        "file:///tmp/weir_lsp_bound_call.weir",
        BOUND_CALL_SRC,
        &[("callee", "parse(x)", 0, "parse: P", 0)],
    );
}

const W_SAME_NAMES_SRC: &str = r#"struct P: forget { x: Int }
effect E { tail op op(n: Int) -> Unit; }
limit Row = names only {E} ground {};
fn run[al: Alloc](f: for<r: region> fn(Ref[r] P) -> Int) -> Int {
    let a1 = arena[al]();
    let x = alloc_ref(a1, P { x: 5 });
    let v = f(x);
    destroy a1;
    v
}
fn g<r: region>[al: Alloc, e: E](o: Ref[r] P) -> Int {
    e.op(1);
    run[al](for<r: region> |y: Ref[r] P| -> Int { y.x }) +% o.x
}
"#;

/// Core W names that equal a keyword or another binder's name resolve where the parser read
/// them: an op named `op` (not the `op` keyword before it), a closure's `for<r>` shadowing the
/// function's `r`, and an effect a bound names.
#[test]
fn w_file_same_names_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_same_names.w",
        W_SAME_NAMES_SRC,
        &[
            ("op named `op`", "op(1)", 0, "op(n: Int)", 0),
            ("closure region", "r] P| ->", 0, "r: region> |y", 0),
            (
                "function region",
                "r] P) -> Int {\n    e.op",
                0,
                "r: region>[al",
                0,
            ),
            ("bound's effect", "E} ground", 0, "E { tail", 0),
        ],
    );
}

/// Core W navigation into an `extern "C" fn`: its parameter at a use in its body, and the
/// extern at a call.
#[test]
fn w_file_extern_navigation_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_extern.w",
        "extern \"C\" fn mix(n: Int) -> Int { n +% 1 }\nfn main() -> Int { mix(2) }\n",
        &[
            ("extern parameter", "n +% 1", 0, "n: Int", 0),
            ("extern at a call", "mix(2)", 0, "mix(n", 0),
        ],
    );
}

/// Core W navigation of a reflected literal's field binder where its field expression names it
/// as a type.
#[test]
fn w_file_reflected_literal_binder_navigation_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_reflect.w",
        "struct P: forget copy { a: Int, b: Int }\n\
         fn main() -> Int {\n    \
         let q = P { a: 1, b: 2 };\n    \
         let p = P { [f]: { let x: &f = &q.[f]; loop { } } };\n    \
         p.a\n}\n",
        &[("literal's field binder", "f = &q", 0, "f]: {", 0)],
    );
}

/// Core W navigation through an activation and a `destroy`: the owner `with o { … }` activates,
/// the capability a `destroy[…]` names, and the value it destroys (decision 10327).
#[test]
fn w_file_activate_and_destroy_navigation_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_activate.w",
        "struct P: forget { x: Int }\nfn main[al: Alloc]() -> Int {\n    let o = pool[al]();\n    \
         let b = with o { new[o.alloc] P { x: 3 } };\n    let x = (*b).x;\n    \
         with o { destroy[o.free] b };\n    destroy o;\n    x\n}\n",
        &[
            ("activated owner", "o { destroy", 0, "o = pool", 0),
            ("destroy's capability", "o.free", 0, "o = pool", 0),
            ("destroyed value", "b };", 0, "b = with", 0),
            ("destroyed owner", "o;\n    x", 0, "o = pool", 0),
        ],
    );
}

/// A leading BOM is no column: definition, highlight and symbol ranges on line 1 of a BOM
/// document start where the identifier does.
#[test]
fn bom_document_ranges_over_the_protocol() {
    let src = "\u{feff}fn helper(x: Int) -> Int { x }\nfn main() -> Int { helper(1) }\n";
    let uri = "file:///tmp/weir_lsp_bom.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    client.assert_definition(uri, "item", (1, 19), (0, 3));
    let hl = client.request("textDocument/documentHighlight", doc_pos(uri, 0, 3));
    assert_eq!(starts(&hl), [(0, 3), (1, 19)], "{hl:?}");
    let syms = client.request("textDocument/documentSymbol", doc_uri_params(uri));
    let sel = result_arr(&syms)[0]
        .get("selectionRange")
        .and_then(|r| r.get("start"));
    assert_eq!(sel, Some(&lsp_pos(0, 3)), "{syms:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A `#[test]` (systems.md §13.1) is a function symbol whose range starts at its attribute, with
/// the detail `test`; another function has no detail.
#[test]
fn test_symbol_over_the_protocol() {
    let src = "#[test]\nfn passes() {}\nfn main() {}\n";
    let uri = "file:///tmp/weir_lsp_test_attr.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let syms = client.request("textDocument/documentSymbol", doc_uri_params(uri));
    let [test, main] = result_arr(&syms) else {
        panic!("two symbols: {syms:?}")
    };
    assert_eq!(test.get("name").and_then(Json::as_str), Some("passes"));
    assert_eq!(test.get("kind").and_then(Json::as_i64), Some(12));
    assert_eq!(test.get("detail").and_then(Json::as_str), Some("test"));
    let start = test.get("range").and_then(|r| r.get("start"));
    assert_eq!(start, Some(&lsp_pos(0, 0)), "{syms:?}");
    assert_eq!(main.get("detail"), None, "{syms:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A `const` (decision 471): its document symbol, definition and references from every place it
/// is named (a `[u8; N]` type, a repeat length, `requires`, an expression), highlight, and hover
/// showing its value.
#[test]
fn const_navigation_and_hover_over_the_protocol() {
    let src = "const CAP: usize = 4 + 4;\n\
               fn get(b: &[u8; CAP], i: usize) -> u8 requires i < CAP {\n\
               \x20   match b.get(i) {\n\
               \x20       Some(x) => x,\n\
               \x20       None => 0u8,\n\
               \x20   }\n\
               }\n\
               fn main() -> usize { let b = [0u8; CAP]; b.len() + CAP }\n";
    let uri = "file:///tmp/weir_lsp_const.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let syms = client.request("textDocument/documentSymbol", doc_uri_params(uri));
    let first = &result_arr(&syms)[0];
    assert_eq!(first.get("name").and_then(Json::as_str), Some("CAP"));
    assert_eq!(first.get("kind").and_then(Json::as_i64), Some(14));

    let decl = needle_pos(src, "CAP", 0, 0);
    let uses: Vec<(i64, i64)> = (1..5).map(|n| needle_pos(src, "CAP", n, 0)).collect();
    for u in &uses {
        client.assert_definition(uri, "const", *u, decl);
    }
    let refs = client.request(
        "textDocument/references",
        references_params(uri, decl.0, decl.1, false),
    );
    let mut got = starts(&refs);
    got.sort();
    assert_eq!(got, uses, "{refs:?}");
    let hl = client.request(
        "textDocument/documentHighlight",
        doc_pos(uri, decl.0, decl.1),
    );
    assert_eq!(starts(&hl).len(), 5, "{hl:?}");
    let hover = client.request("textDocument/hover", doc_pos(uri, uses[3].0, uses[3].1));
    assert!(
        hover_value(&hover).contains("const CAP: usize = 8"),
        "{hover:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A fact term's constant expression and a guard's pattern are navigated as code is (decision
/// 11913): definition from `CAP` inside `CAP * 2` and inside a guarded fact lands on the `const`,
/// from `j` in a fact on its binder in the guard's pattern, and from `cnt` on the parameter;
/// references of `j` are its two uses in the `&&` chain.
#[test]
fn fact_term_navigation_over_the_protocol() {
    let src = "const CAP: usize = 4;\n\
               fn pair(cnt: usize) -> Option<(usize, usize)> requires cnt < CAP * 2 ensures Some((i, j)) => i < j && j < CAP {\n\
               \x20   None\n\
               }\n\
               fn main() -> usize { 0 }\n";
    let uri = "file:///tmp/weir_lsp_fact_terms.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let cap = needle_pos(src, "CAP", 0, 0);
    client.assert_definition(uri, "const in a term", needle_pos(src, "CAP", 1, 0), cap);
    client.assert_definition(
        uri,
        "const in a guarded fact",
        needle_pos(src, "CAP", 2, 0),
        cap,
    );
    let cnt = needle_pos(src, "cnt", 0, 0);
    client.assert_definition(
        uri,
        "parameter in a term",
        needle_pos(src, "cnt", 1, 0),
        cnt,
    );
    let j = needle_pos(src, "j", 0, 0);
    let uses = vec![needle_pos(src, "j", 1, 0), needle_pos(src, "j", 2, 0)];
    for u in &uses {
        client.assert_definition(uri, "guard name", *u, j);
    }
    let refs = client.request(
        "textDocument/references",
        references_params(uri, j.0, j.1, false),
    );
    let mut got = starts(&refs);
    got.sort();
    assert_eq!(got, uses, "{refs:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Core W's navigation index reads a fact's names term by term (decision 11911): in `requires
/// i + N <= v, i < M` the parameters define at their binders and the `const`s at their items,
/// and a guarded `ensures` skips its binder before reading `M`.
#[test]
fn core_fact_terms_navigate_over_the_protocol() {
    let src = "const N: usize = 2;\n\
               const M: usize = 9;\n\
               fn f(i: usize, v: usize) -> usize requires i + N <= v, i < M { i }\n\
               fn g(k: usize) -> Option<usize> ensures Some(x) => x < M { None<usize>() }\n\
               fn main() -> usize { f(1, 5) }\n";
    let uri = "file:///tmp/weir_lsp_core_facts.w";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let (i, v) = (needle_pos(src, "i:", 0, 0), needle_pos(src, "v:", 0, 0));
    client.assert_definition(uri, "path after a const", needle_pos(src, "v", 1, 0), v);
    client.assert_definition(uri, "path of a term", needle_pos(src, "i +", 0, 0), i);
    let (n, m) = (needle_pos(src, "N", 0, 0), needle_pos(src, "M", 0, 0));
    client.assert_definition(uri, "const of a term", needle_pos(src, "N", 1, 0), n);
    client.assert_definition(uri, "const alone", needle_pos(src, "M", 1, 0), m);
    client.assert_definition(
        uri,
        "const of a guarded fact",
        needle_pos(src, "M", 2, 0),
        m,
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// `Int::STEP` names the inherent const of the built-in `Int` before a trait's of the same name,
/// as for any type: definition lands on it even where the `impl Int` outside std is S-Coherence
/// (decision 6365).
#[test]
fn builtin_inherent_const_navigates_before_a_traits() {
    let src = "trait Stepped {\n\
               \x20   const STEP: Bool;\n\
               }\n\
               impl Stepped for Int {\n\
               \x20   const STEP: Bool = true;\n\
               }\n\
               impl Int {\n\
               \x20   const STEP: Int = 2;\n\
               }\n\
               fn main() -> Int { Int::STEP }\n";
    let uri = "file:///tmp/weir_lsp_builtin_inherent_const.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let (from, decl) = (needle_pos(src, "STEP", 3, 0), needle_pos(src, "STEP", 2, 0));
    client.assert_definition(uri, "inherent const", from, decl);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// An interpolated literal's holes are expressions of the file (decision 4042): definition from a
/// name in a hole lands on its binder, hover there shows the local with its type, and hover on
/// the literal's text shows the deferred formatting value; a hole's format specification after its
/// expression changes none of it (decision 10600).
#[test]
fn interpolated_literal_navigation_over_the_protocol() {
    let src = "use std::string::{String, Display};\n\
               fn label(name: Str, count: Int) -> String with Alloc {\n\
               \x20   String::from_fmt(f\"{name:>6}: {count +% 1:04} left\")\n\
               }\n\
               fn main() -> Int with Alloc {\n\
               \x20   let s = label(\"a\", 1);\n\
               \x20   s.byte_len().wrap::<Int>()\n\
               }\n";
    let uri = "file:///tmp/weir_lsp_interp.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, src);
    let name = needle_pos(src, "name", 1, 0);
    client.assert_definition(uri, "hole", name, needle_pos(src, "name", 0, 0));
    let count = needle_pos(src, "count", 1, 0);
    client.assert_definition(uri, "hole", count, needle_pos(src, "count", 0, 0));
    let hover = client.request("textDocument/hover", doc_pos(uri, name.0, name.1));
    assert_eq!(hover_value(&hover), "```weir\nname: Str\n```", "{hover:?}");
    let hover = client.request("textDocument/hover", doc_pos(uri, count.0, count.1));
    assert_eq!(hover_value(&hover), "```weir\ncount: Int\n```", "{hover:?}");
    // Hover on a spec shows the view it makes; its scalar operands are at no span of it.
    let spec = needle_pos(src, ":04", 0, 2);
    let hover = client.request("textDocument/hover", doc_pos(uri, spec.0, spec.1));
    assert_eq!(
        hover_value(&hover),
        "```weir\nstd::string::IntFmt<Int>\n```",
        "{hover:?}"
    );
    let text = needle_pos(src, " left", 0, 2);
    let hover = client.request("textDocument/hover", doc_pos(uri, text.0, text.1));
    assert!(hover_value(&hover).contains("Formatted"), "{hover:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

const LET_FORMS_SRC: &str = r#"enum Shape { Dot(Int), Sq(Int) }
fn area(s: &Shape, o: Option<Int>) -> Int {
    let Some(side) = o else { return 0 };
    let total = if let Sq(edge) = s { *edge *% side } else { side };
    let left = Some(total);
    while let Some(rest) = left {
        left = if rest > 0 { Some(rest -% 1) } else { None };
    }
    total
}
fn ends(a: [Int; 3], b: &[Int; 2]) -> Int {
    let [first, _, last] = a;
    let [lo, hi] = b;
    first +% last +% *lo +% *hi
}
"#;

/// The names an `if let`, a `while let`, a `let … else` and an array pattern bind (decisions 4825,
/// 8961) are binders like any pattern's: definition, references and highlight reach them, hover
/// types them, and a variant in their pattern is its enum's.
#[test]
fn let_forms_navigation_over_the_protocol() {
    let uri = "file:///tmp/weir_lsp_let_forms.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, LET_FORMS_SRC);
    let cases = [
        ("`if let` binder", "*edge", 1, "edge) =", 0),
        ("`let … else` binder", "{ side }", 2, "side) =", 0),
        ("`while let` binder", "rest > 0", 0, "rest) =", 0),
        ("variant of an `if let`", "Sq(edge)", 0, "Sq(Int)", 0),
        ("array pattern binder", "*hi", 1, "hi] =", 0),
        ("array pattern binder by value", "last +%", 0, "last] =", 0),
    ];
    for (label, use_at, delta, decl_at, decl_delta) in cases {
        let from = needle_pos(LET_FORMS_SRC, use_at, 0, delta);
        let decl = needle_pos(LET_FORMS_SRC, decl_at, 0, decl_delta);
        client.assert_definition(uri, label, from, decl);
    }

    let edge_decl = needle_pos(LET_FORMS_SRC, "edge) =", 0, 0);
    let edge_use = needle_pos(LET_FORMS_SRC, "*edge", 0, 1);
    let refs = client.request(
        "textDocument/references",
        references_params(uri, edge_use.0, edge_use.1, true),
    );
    assert_eq!(starts(&refs), [edge_decl, edge_use], "{refs:?}");
    let side_decl = needle_pos(LET_FORMS_SRC, "side) =", 0, 0);
    let hl = client.request(
        "textDocument/documentHighlight",
        doc_pos(uri, side_decl.0, side_decl.1),
    );
    let side_uses = [
        side_decl,
        needle_pos(LET_FORMS_SRC, "*% side", 0, 3),
        needle_pos(LET_FORMS_SRC, "{ side }", 0, 2),
    ];
    assert_eq!(starts(&hl), side_uses, "{hl:?}");

    for (needle, delta, shown) in [
        ("side) =", 0, "side: Int"),
        ("rest > 0", 0, "rest: Int"),
        ("first,", 0, "first: Int"),
        ("last] =", 0, "last: Int"),
    ] {
        let (line, character) = needle_pos(LET_FORMS_SRC, needle, 0, delta);
        let hover = client.request("textDocument/hover", doc_pos(uri, line, character));
        let want = format!("```weir\n{shown}\n```");
        assert_eq!(hover_value(&hover), want, "{needle}: {hover:?}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

const REFLECT_NAV_SRC: &str = r#"trait Eq {
    fn eq(&self, o: &Self) -> Bool;
}
impl DeriveEq<T: reflect(Eq)> Eq for T {
    fn eq(&self, o: &T) -> Bool {
        comptime for v in variants::<T>() {
            match self {
                [v](a) => {
                    comptime for f in v.fields() {
                        let x: &f = &a.[f];
                        if !x.eq(&a.[f]) { return false }
                    }
                    return v.index == 0
                },
                _ => (),
            }
        }
        false
    }
}
struct P: copy { n: Int }
impl Eq for P = DeriveEq;
"#;

/// Reflection's binders (systems.md §12.5): a `comptime for`'s variant and field binders at
/// `[v]`, `v.fields()`, `x.[f]`, a type and `.index`, a `[v](p)` arm's borrow, and a named impl
/// at the `impl … = H` naming it.
#[test]
fn reflection_navigation_over_the_protocol() {
    definitions_land(
        "file:///tmp/weir_lsp_reflect.weir",
        REFLECT_NAV_SRC,
        &[
            ("variant binder at [v]", "[v](a)", 1, "v in variants", 0),
            (
                "variant binder in a domain",
                "v.fields()",
                0,
                "v in variants",
                0,
            ),
            ("field binder at x.[f]", "a.[f];", 3, "f in v.fields", 0),
            ("field binder as a type", "&f =", 1, "f in v.fields", 0),
            ("arm borrow", "a.[f];", 0, "a) => {", 0),
            ("binder query", "v.index", 0, "v in variants", 0),
            ("named impl", "DeriveEq;", 0, "DeriveEq<T", 0),
        ],
    );
}

fn rename_params(uri: &str, at: (i64, i64), new: &str) -> Json {
    obj([
        ("textDocument", obj([("uri", text(uri))])),
        ("position", lsp_pos(at.0, at.1)),
        ("newName", text(new)),
    ])
}

/// The message of a response that refuses its request (`RequestFailed`, -32803).
fn refusal(res: &Json) -> &str {
    assert_eq!(error_code(res), Some(-32803), "{res:?}");
    (res.get("error").and_then(|e| e.get("message")))
        .and_then(Json::as_str)
        .expect("an error message")
}

/// The byte offset in `src`, whose lines are ASCII, of the 0-based `(line, character)`.
fn offset_of(src: &str, (line, character): (i64, i64)) -> usize {
    let lines = src.split_inclusive('\n').take(line as usize);
    lines.map(str::len).sum::<usize>() + character as usize
}

/// A `WorkspaceEdit`'s `documentChanges`: each document's URI, its version and its edits.
fn document_changes(edit: &Json) -> Vec<(&str, &Json, &[Json])> {
    let changes = edit.get("documentChanges").and_then(Json::as_arr);
    (changes.expect("documentChanges").iter())
        .map(|c| {
            let doc = c.get("textDocument").expect("textDocument");
            (
                doc.get("uri").and_then(Json::as_str).expect("uri"),
                doc.get("version").expect("version"),
                c.get("edits").and_then(Json::as_arr).expect("edits"),
            )
        })
        .collect()
}

/// `src`, whose lines are ASCII, with the `TextEdit`s `edits` applied.
fn apply_edits(src: &str, edits: &[Json]) -> String {
    let mut spans: Vec<(usize, usize, &str)> = (edits.iter())
        .map(|e| {
            let end = (e.get("range").and_then(|r| r.get("end"))).expect("range.end");
            let end = (
                end.get("line").and_then(Json::as_i64).expect("line"),
                end.get("character")
                    .and_then(Json::as_i64)
                    .expect("character"),
            );
            let new = e.get("newText").and_then(Json::as_str).expect("newText");
            (offset_of(src, range_start(e)), offset_of(src, end), new)
        })
        .collect();
    spans.sort_unstable();
    let mut out = src.to_string();
    for (lo, hi, new) in spans.into_iter().rev() {
        out.replace_range(lo..hi, new);
    }
    out
}

/// Opens `src` as `uri` and renames the identifier `delta` bytes into its first `at` to `new`:
/// the answer is one versioned edit of the document, which applied gives `want`, a program the
/// server publishes no diagnostic for, where the identifier at `renamed` has as many references
/// as the one renamed had.
fn assert_renames(
    client: &mut LspClient,
    uri: &str,
    src: &str,
    (at, delta): (&str, usize),
    new: &str,
    want: &str,
    renamed: &str,
) {
    client.open(uri, src);
    let at = needle_pos(src, at, 0, delta);
    let refs = references_params(uri, at.0, at.1, true);
    let before = client.request("textDocument/references", refs);
    let res = client.request("textDocument/rename", rename_params(uri, at, new));
    let edit = res
        .get("result")
        .unwrap_or_else(|| panic!("{uri}: {res:?}"));
    let changes = document_changes(edit);
    let [(doc, version, edits)] = changes.as_slice() else {
        panic!("{uri}: one document's edits: {edit:?}");
    };
    assert_eq!((*doc, *version), (uri, &Json::Int(1)), "{edit:?}");
    assert_eq!(apply_edits(src, edits), want, "{uri}: {edit:?}");

    client.change(uri, 2, want);
    let checked = loop {
        let p = client.next_publish();
        if p.get("uri").and_then(Json::as_str) == Some(uri)
            && p.get("version") == Some(&Json::Int(2))
        {
            break p;
        }
    };
    assert!(publish_errors(&checked).is_empty(), "{uri}: {checked:?}");
    let now = needle_pos(want, renamed, 0, 0);
    let refs = references_params(uri, now.0, now.1, true);
    let after = client.request("textDocument/references", refs);
    assert_eq!(
        result_arr(&after).len(),
        result_arr(&before).len(),
        "{uri}: {before:?} then {after:?}"
    );
}

const RENAME_FIELD_SRC: &str = r#"struct P { a: Int, b: Int }
fn mk(a: Int) -> P {
    let b = a;
    P { a, b }
}
fn get(p: P) -> Int {
    let P { a, b: other } = p;
    a +% other
}
fn main() -> Int {
    get(mk(1))
}
"#;

const RENAME_OP_SRC: &str = r#"effect Admit {
    fn release(n: Int) -> Int;
}
handler Quota for Admit {
    fn release(n: Int) {
        n +% 1
    }
}
fn spend(n: Int) -> Int with Admit {
    release(n) +% Admit.release(n)
}
fn main() -> Int {
    with Quota {
        spend(1)
    }
}
"#;

const RENAME_ITEMS_SRC: &str = r#"struct Meter { n: Int }
impl Meter {
    fn read(&self) -> Int {
        self.n
    }
}
const LIMIT: Int = 3;
fn main() -> Int {
    let m = Meter { n: LIMIT };
    pick(m.read(), 0)
}
fn pick<T>(v: T, w: T) -> T {
    v
}
"#;

/// `textDocument/rename` rewrites every occurrence `references` lists, for each kind of name:
/// the result checks and resolves as many occurrences. A shorthand field (`P { a }`) names a
/// field and a local with one identifier, so renaming either spells the other out; at the
/// shorthand itself the field is the one renamed.
#[test]
fn rename_rewrites_every_occurrence_over_the_protocol() {
    let prepare = obj([("prepareProvider", Json::Bool(true))]);
    let mut client = LspClient::start(&[("renameProvider", prepare)]);
    let uri = |label: &str| format!("file:///tmp/weir_lsp_rename_{label}.weir");

    let local = "fn main() -> Int {\n    let total = 1;\n    total +% total\n}\n";
    let want = local.replace("total", "sum");
    assert_renames(
        &mut client,
        &uri("local"),
        local,
        ("total +%", 0),
        "sum",
        &want,
        "sum =",
    );

    let closure = "fn scale(factor: Int) -> Int {\n    let f = |x: Int| x *% factor;\n    f(factor)\n}\nfn main() -> Int {\n    scale(2)\n}\n";
    let want = closure.replace("factor", "by");
    assert_renames(
        &mut client,
        &uri("closure"),
        closure,
        ("factor;", 0),
        "by",
        &want,
        "by: Int",
    );

    let variant = "enum Shape { Dot(Int), Line(Int) }\nfn area(s: Shape) -> Int {\n    match s {\n        Dot(k) => k,\n        Line(l) => l,\n    }\n}\nfn main() -> Int {\n    area(Dot(3)) +% area(Line(4))\n}\n";
    let want = variant.replace("Dot", "Point");
    assert_renames(
        &mut client,
        &uri("variant"),
        variant,
        ("Dot(k)", 0),
        "Point",
        &want,
        "Point(Int)",
    );

    // A binder a guard reads: its pattern, the guard and the arm.
    let guard = "fn sign(o: Option<Int>) -> Int {\n    match o {\n        Some(n) if n > 9 => n,\n        Some(m) if m < 0 => -1,\n        _ => 0,\n    }\n}\nfn main() -> Int {\n    sign(Some(10))\n}\n";
    let want = guard.replace("Some(n) if n > 9 => n", "Some(big) if big > 9 => big");
    assert_renames(
        &mut client,
        &uri("guard"),
        guard,
        ("n > 9", 0),
        "big",
        &want,
        "big)",
    );

    // A binder of an array pattern, in a `let` and in a `match` arm.
    let array = "fn main() -> Int {\n    let [lo, hi] = [1, 2];\n    match [lo, hi] {\n        [0, x] => x,\n        [_, _] => hi,\n    }\n}\n";
    let want = array.replace("hi", "top");
    assert_renames(
        &mut client,
        &uri("array-pattern"),
        array,
        ("hi]", 0),
        "top",
        &want,
        "top] =",
    );

    // An op parameter `held(g)` names (R-Held clause 11): renamed there too, else the op is R-Held.
    let held = "effect Ex {\n    fn go(grp: &Group, f: held(grp) fn());\n}\nfn main() -> Int {\n    0\n}\n";
    let want = held.replace("grp", "team");
    assert_renames(
        &mut client,
        &uri("held-group"),
        held,
        ("grp:", 0),
        "team",
        &want,
        "team:",
    );

    // (label, the identifier renamed, its new name, each rewritten fragment, an occurrence after).
    type Case<'a> = (
        &'a str,
        (&'a str, usize),
        &'a str,
        &'a [(&'a str, &'a str)],
        &'a str,
    );
    let rewritten = |src: &str, parts: &[(&str, &str)]| {
        (parts.iter()).fold(src.to_string(), |text, (old, new)| {
            assert!(text.contains(old), "{old}");
            text.replace(old, new)
        })
    };
    let fields: [Case; 5] = [
        (
            "field",
            ("a: Int, b", 0),
            "q",
            &[
                ("{ a: Int", "{ q: Int"),
                ("P { a, b }", "P { q: a, b }"),
                ("P { a, b: other }", "P { q: a, b: other }"),
            ],
            "q: Int",
        ),
        (
            "field-at-shorthand",
            ("a, b }", 3),
            "y",
            &[
                ("b: Int", "y: Int"),
                ("P { a, b }", "P { a, y: b }"),
                ("b: other", "y: other"),
            ],
            "y: Int",
        ),
        (
            "local-in-literal",
            ("b = a", 0),
            "c",
            &[("let b = a", "let c = a"), ("P { a, b }", "P { a, b: c }")],
            "c = a",
        ),
        (
            "parameter-in-literal",
            ("a: Int) -> P", 0),
            "x",
            &[
                ("mk(a: Int)", "mk(x: Int)"),
                ("let b = a", "let b = x"),
                ("P { a, b }", "P { a: x, b }"),
            ],
            "x: Int) -> P",
        ),
        (
            "binder-in-pattern",
            ("a +% other", 0),
            "left",
            &[
                ("P { a, b: other }", "P { a: left, b: other }"),
                ("a +% other", "left +% other"),
            ],
            "left +% other",
        ),
    ];
    let ops: [Case; 3] = [
        (
            "op",
            ("release(n: Int) {", 0),
            "free",
            &[("release", "free")],
            "free(n: Int) -> Int;",
        ),
        (
            "effect",
            ("Admit.", 0),
            "Gate",
            &[("Admit", "Gate")],
            "Gate {",
        ),
        (
            "handler",
            ("Quota {\n        spend", 0),
            "Cap",
            &[("Quota", "Cap")],
            "Cap for",
        ),
    ];
    let items: [Case; 5] = [
        (
            "struct",
            ("Meter { n: LIMIT", 0),
            "Gauge",
            &[("Meter", "Gauge")],
            "Gauge { n: Int",
        ),
        (
            "method",
            ("read()", 0),
            "value",
            &[("read", "value")],
            "value(&self)",
        ),
        ("const", ("LIMIT }", 0), "CAP", &[("LIMIT", "CAP")], "CAP:"),
        (
            "type-parameter",
            ("T) -> T", 0),
            "Any",
            &[("<T>(v: T, w: T) -> T", "<Any>(v: Any, w: Any) -> Any")],
            "Any>",
        ),
        (
            "function",
            ("pick(m", 0),
            "choose",
            &[("pick", "choose")],
            "choose<T>",
        ),
    ];
    for (src, cases) in [
        (RENAME_FIELD_SRC, &fields[..]),
        (RENAME_OP_SRC, &ops[..]),
        (RENAME_ITEMS_SRC, &items[..]),
    ] {
        for &(label, at, new, parts, renamed) in cases {
            let want = rewritten(src, parts);
            assert_renames(&mut client, &uri(label), src, at, new, &want, renamed);
        }
    }

    // `prepareRename` answers the identifier's range and the name to edit, from any occurrence,
    // its end included.
    let field_uri = uri("field");
    let (line, character) = needle_pos(RENAME_FIELD_SRC, "other\n", 0, 5);
    let prepared = client.request(
        "textDocument/prepareRename",
        doc_pos(&field_uri, line, character),
    );
    let result = prepared.get("result").expect("a range and a placeholder");
    assert_eq!(range_start(result), (line, character - 5), "{prepared:?}");
    assert_eq!(
        result.get("placeholder").and_then(Json::as_str),
        Some("other")
    );
    // A document that is not open has nothing to rename.
    let closed = uri("closed");
    let res = client.request("textDocument/rename", rename_params(&closed, (0, 0), "x"));
    assert_eq!(res.get("result"), Some(&Json::Null), "{res:?}");
    let res = client.request("textDocument/rename", doc_pos(&field_uri, 0, 11));
    assert_eq!(error_code(&res), Some(-32602), "{res:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// What a rename refuses is refused with its reason, by `prepareRename` already when no new
/// name is needed to know: a position that names no declaration (a keyword, a literal, a label,
/// which the navigation index does not resolve, a built-in, an occurrence the name is not written
/// at), a name a form uses without writing it, a program that does not elaborate, a new name that
/// is no identifier, and a new name under which some occurrence would resolve differently, found
/// by resolving the renamed program, not by guessing: shadowing that changes nothing is accepted.
#[test]
fn rename_refusals_say_why_over_the_protocol() {
    let mut client = LspClient::start(&[]);
    let uri = "file:///tmp/weir_lsp_rename_refused.weir";
    let src = r#"struct Down { n: Int }
impl Down {
    fn next(&mut self) -> Option<Int> {
        if self.n > 0 {
            self.n = self.n -% 1;
            Some(self.n)
        } else {
            None
        }
    }
}
fn add(x: Int) -> Int {
    let y = 1;
    x +% y
}
fn inc(x: Int) -> Int {
    x +% 1
}
fn main() -> Int with Panic {
    let total = 0;
    let it = Down { n: 3 };
    'outer: loop {
        for v in it {
            total = total +% v;
        }
        break 'outer;
    }
    if total > 42 {
        panic("too many");
    }
    add(total)
}
"#;
    client.open(uri, src);
    let mut refused = |method: &str, (needle, delta): (&str, usize), new: &str| {
        let at = needle_pos(src, needle, 0, delta);
        let params = match method {
            "prepareRename" => doc_pos(uri, at.0, at.1),
            _ => rename_params(uri, at, new),
        };
        let res = client.request(&format!("textDocument/{method}"), params);
        refusal(&res).to_string()
    };

    let unnamed = "names no declaration here: a keyword, a literal, a Core W label or a built-in form is not renamed";
    for (at, word) in [
        (("fn add", 0), "fn"),
        (("42", 1), "42"),
        (("self.n > 0", 0), "self"),
        (("Int)", 0), "Int"),
        // A `for` loop is a use of its iterator's `next`, which it does not write.
        (("for v in it", 0), "for"),
    ] {
        let want = format!("`{word}` {unnamed}");
        assert_eq!(refused("prepareRename", at, ""), want);
        assert_eq!(refused("rename", at, "fresh"), want);
    }
    assert_eq!(
        refused("prepareRename", ("    x +% y", 0), ""),
        "there is no name to rename at this position"
    );
    assert_eq!(
        refused("prepareRename", ("panic(", 0), ""),
        "`panic` is built in: it has no declaration to rename"
    );
    let unwritten = "`next` is also named on line 23 of /tmp/weir_lsp_rename_refused.weir by a form that does not write it, which a rename cannot rewrite";
    assert_eq!(refused("prepareRename", ("next(", 0), ""), unwritten);
    assert_eq!(refused("rename", ("next(", 0), "advance"), unwritten);

    for (new, why) in [
        (
            "",
            "`` is not an identifier: a name is ASCII letters, digits and `_`, and starts with no digit",
        ),
        (
            "1x",
            "`1x` is not an identifier: a name is ASCII letters, digits and `_`, and starts with no digit",
        ),
        (
            "to-tal",
            "`to-tal` is not an identifier: a name is ASCII letters, digits and `_`, and starts with no digit",
        ),
        ("_", "`_` is the wildcard, not a name"),
        (
            "sub__total",
            "`sub__total` contains `__`, which is reserved for the names Weir generates",
        ),
    ] {
        assert_eq!(refused("rename", ("total = 0", 0), new), why);
    }

    // The inner `let y` would capture the uses of the parameter; the parameter's use would be
    // captured by the `let`, were that one renamed.
    let changed = "would change what a name resolves to";
    assert_eq!(
        refused("rename", ("x: Int", 0), "y"),
        format!(
            "renaming `x` to `y` {changed}: `y` on line 14 of /tmp/weir_lsp_rename_refused.weir would name another declaration"
        )
    );
    assert_eq!(
        refused("rename", ("y = 1", 0), "x"),
        format!(
            "renaming `y` to `x` {changed}: `x` on line 14 of /tmp/weir_lsp_rename_refused.weir names another declaration, and would name this one"
        )
    );
    assert_eq!(
        refused("rename", ("add(x", 0), "inc"),
        "renaming `add` to `inc` would leave a program that does not elaborate: /tmp/weir_lsp_rename_refused.weir:16: S-Name: `inc` is declared more than once"
    );
    // A new name that shadows a declaration no occurrence reaches changes nothing.
    let at = needle_pos(src, "total = 0", 0, 0);
    let res = client.request("textDocument/rename", rename_params(uri, at, "y"));
    let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
    let changes = document_changes(edit);
    assert_eq!(changes[0].2.len(), 5, "{edit:?}");

    let broken_uri = "file:///tmp/weir_lsp_rename_broken.weir";
    let broken = "fn main() -> Int {\n    let a = 1;\n    a +% missing\n}\n";
    client.open(broken_uri, broken);
    let why = "the program does not elaborate, so not every name in it is resolved: /tmp/weir_lsp_rename_broken.weir:3: S-Name: `missing` is not in scope";
    let res = client.request("textDocument/prepareRename", doc_pos(broken_uri, 1, 8));
    assert_eq!(refusal(&res), why);
    let res = client.request(
        "textDocument/rename",
        rename_params(broken_uri, (1, 8), "b"),
    );
    assert_eq!(refusal(&res), why);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A rename reaches every module of the document's package, whichever of them the document is:
/// open documents are edited at their versions, the others as they are on disk (version
/// `null`), and a module the document does not import is rewritten too. A name a dependency
/// declares is not renamed; a document of the package's directory that no file on disk holds
/// yet is renamed as a program of its own.
#[test]
fn rename_reaches_every_module_of_the_package_over_the_protocol() {
    let dir = Scratch::new("lsp-rename-package");
    std::fs::create_dir_all(dir.join("geometry")).expect("mkdir");
    std::fs::create_dir_all(dir.join("shop")).expect("mkdir");
    std::fs::write(dir.join("geometry/weir.pkg"), "package geometry\n").expect("write");
    let area = "pub fn square(side: Int) -> Int {\n    side *% side\n}\n";
    std::fs::write(dir.join("geometry/area.weir"), area).expect("write");
    let manifest = "package shop\ndep geo path ../geometry\n";
    std::fs::write(dir.join("shop/weir.pkg"), manifest).expect("write");
    let util = "pub fn double(x: Int) -> Int {\n    x +% x\n}\n";
    let other = "use util::{double};\n\npub fn quad(x: Int) -> Int {\n    double(double(x))\n}\n";
    let main = "use util::double;\nuse geo::area::{square};\n\nfn main() -> Int {\n    double(21) +% square(2)\n}\n";
    let file = |name: &str, src: &str| {
        let path = dir.join("shop").join(name);
        std::fs::write(&path, src).expect("write");
        format!("file://{}", path.display())
    };
    let (util_uri, other_uri, main_uri) = (
        file("util.weir", util),
        file("other.weir", other),
        file("main.weir", main),
    );
    let sources = [
        (main_uri.as_str(), main),
        (other_uri.as_str(), other),
        (util_uri.as_str(), util),
    ];

    let mut client = LspClient::start(&[]);
    let renamed = |client: &mut LspClient, from: &str, at: (i64, i64)| -> Vec<(String, Json)> {
        let res = client.request("textDocument/rename", rename_params(from, at, "twice"));
        let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
        let mut versions = Vec::new();
        for (uri, version, edits) in document_changes(edit) {
            let (_, src) =
                (sources.iter().find(|(u, _)| *u == uri)).expect("a file of the package");
            assert_eq!(
                apply_edits(src, edits),
                src.replace("double", "twice"),
                "{uri}"
            );
            versions.push((uri.to_string(), version.clone()));
        }
        versions.sort_by(|a, b| a.0.cmp(&b.0));
        versions
    };
    let versions = |main: Json, util: Json| {
        [
            (main_uri.clone(), main),
            (other_uri.clone(), Json::Null),
            (util_uri.clone(), util),
        ]
    };

    client.open(&main_uri, main);
    let call = needle_pos(main, "double(21)", 0, 0);
    assert_eq!(
        renamed(&mut client, &main_uri, call),
        versions(Json::Int(1), Json::Null)
    );
    // The request left the server's documents as they were: the same rename is answered again,
    // and from the module that declares the function once it is open.
    assert_eq!(
        renamed(&mut client, &main_uri, call),
        versions(Json::Int(1), Json::Null)
    );
    client.open(&util_uri, util);
    client.change(&util_uri, 7, util);
    let decl = needle_pos(util, "double", 0, 0);
    assert_eq!(
        renamed(&mut client, &util_uri, decl),
        versions(Json::Int(1), Json::Int(7))
    );

    let (line, character) = needle_pos(main, "square(2)", 0, 0);
    let res = client.request(
        "textDocument/prepareRename",
        doc_pos(&main_uri, line, character),
    );
    let why = refusal(&res);
    assert!(
        why.starts_with("`square` is declared in ")
            && why
                .ends_with("area.weir, outside this document's package: a dependency is read-only"),
        "{why}"
    );

    let fresh_uri = format!("file://{}", dir.join("shop/fresh.weir").display());
    let fresh = "fn main() -> Int {\n    let a = 1;\n    a\n}\n";
    client.open(&fresh_uri, fresh);
    let res = client.request(
        "textDocument/rename",
        rename_params(&fresh_uri, (2, 4), "b"),
    );
    let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
    let changes = document_changes(edit);
    let [(uri, version, edits)] = changes.as_slice() else {
        panic!("one document's edits: {edit:?}");
    };
    assert_eq!((*uri, *version), (fresh_uri.as_str(), &Json::Int(1)));
    assert_eq!(
        apply_edits(fresh, edits),
        "fn main() -> Int {\n    let b = 1;\n    b\n}\n"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// An import's alias (`use util::{double as twice};`) navigates through to the item it renames
/// (definition, hover), the item's references include the alias's, and a rename of the alias
/// rewrites only the alias, while a rename of the item rewrites its name in the `use` and
/// leaves the alias's uses alone (reference.md §8.1).
#[test]
fn use_alias_navigates_and_renames_over_the_protocol() {
    let dir = Scratch::new("lsp-use-alias");
    std::fs::write(dir.join("weir.pkg"), "package shop\n").expect("write");
    let util = "pub fn double(x: Int) -> Int {\n    x +% x\n}\n";
    // A local spelled as the alias is no use of it.
    let main = "use util::{double as twice};\n\nfn main() -> Int {\n    twice(21) +% twice(1)\n}\n\nfn other() -> Int {\n    let twice = 3;\n    twice\n}\n";
    let file = |name: &str, src: &str| {
        let path = dir.join(name);
        std::fs::write(&path, src).expect("write");
        format!("file://{}", path.display())
    };
    let (util_uri, main_uri) = (file("util.weir", util), file("main.weir", main));
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&main_uri, main);
    let call = needle_pos(main, "twice(21)", 0, 0);

    let res = client.request(
        "textDocument/definition",
        doc_pos(&main_uri, call.0, call.1),
    );
    let loc = res.get("result").expect("definition");
    assert_eq!(
        loc.get("uri").and_then(Json::as_str),
        Some(util_uri.as_str())
    );
    assert_eq!(range_start(loc), (0, 7), "{res:?}");

    let hover = client.request("textDocument/hover", doc_pos(&main_uri, call.0, call.1));
    assert!(hover_value(&hover).contains("fn double("), "{hover:?}");

    // The item's references: its declaration, its name in the `use`, the alias and its uses.
    let in_use = needle_pos(main, "double as", 0, 0);
    let refs = client.request(
        "textDocument/references",
        references_params(&main_uri, in_use.0, in_use.1, true),
    );
    assert_eq!(result_arr(&refs).len(), 5, "{refs:?}");
    // The alias's: itself and its two uses.
    let refs = client.request(
        "textDocument/references",
        references_params(&main_uri, call.0, call.1, true),
    );
    assert_eq!(result_arr(&refs).len(), 3, "{refs:?}");

    let edits_of = |client: &mut LspClient, at: (i64, i64), new: &str| -> Vec<(String, String)> {
        let res = client.request("textDocument/rename", rename_params(&main_uri, at, new));
        let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
        let mut out: Vec<(String, String)> = (document_changes(edit).into_iter())
            .map(|(uri, _, edits)| {
                let src = if uri == main_uri { main } else { util };
                (uri.to_string(), apply_edits(src, edits))
            })
            .collect();
        out.sort();
        out
    };
    let alias_renamed = main.replace("twice(", "dbl(").replace("as twice", "as dbl");
    assert_eq!(
        edits_of(&mut client, call, "dbl"),
        [(main_uri.clone(), alias_renamed)]
    );
    let mut want = vec![
        (main_uri.clone(), main.replace("double", "triple")),
        (util_uri.clone(), util.replace("double", "triple")),
    ];
    want.sort();
    assert_eq!(edits_of(&mut client, in_use, "triple"), want);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// std is read-only: a name it declares is not renamed, from a program that uses it or from
/// the copy of std's file that `definition` opens.
#[test]
fn rename_in_std_is_refused_over_the_protocol() {
    let cache = Scratch::new("lsp-rename-std-cache");
    let dir = Scratch::new("lsp-rename-std");
    let env = [("XDG_CACHE_HOME", cache.path())];
    let mut client = LspClient::start_env(obj([]), &env, &[]);
    let src = "use std::buf::{Buf};\n\nfn main() -> Int with Alloc {\n    let b: Buf<Int> = Buf::new();\n    0\n}\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, src).expect("write main");
    let uri = &format!("file://{}", main_path.display());
    client.open(uri, src);
    let why = "`Buf` is declared in std, which is read-only";
    let (line, character) = needle_pos(src, "Buf<Int>", 0, 0);
    let res = client.request("textDocument/prepareRename", doc_pos(uri, line, character));
    assert_eq!(refusal(&res), why);
    let res = client.request(
        "textDocument/rename",
        rename_params(uri, (line, character), "Vec"),
    );
    assert_eq!(refusal(&res), why);

    let def = client.request("textDocument/definition", doc_pos(uri, line, character));
    let loc = def.get("result").expect("definition");
    let copy_uri = loc.get("uri").and_then(Json::as_str).expect("uri");
    let (path, _) = location_file(loc);
    client.open(
        copy_uri,
        &std::fs::read_to_string(path).expect("std's copy"),
    );
    let (line, character) = range_start(loc);
    let res = client.request(
        "textDocument/rename",
        rename_params(copy_uri, (line, character), "Vec"),
    );
    assert_eq!(refusal(&res), why);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A `.w` file's names rename as its `references` resolve them. A Core W name may hold `__`;
/// a local may take the name of a parameter its uses do not reach; a function may not take
/// the name of another, whichever of the two is declared first.
#[test]
fn w_file_rename_over_the_protocol() {
    let mut client = LspClient::start(&[]);
    let uri = "file:///tmp/weir_lsp_rename_nav.w";
    client.open(uri, W_NAV_SRC);
    let mut rename = |needle: &str, new: &str| {
        let at = needle_pos(W_NAV_SRC, needle, 0, 0);
        client.request("textDocument/rename", rename_params(uri, at, new))
    };
    let applied = |res: &Json| {
        let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
        let changes = document_changes(edit);
        apply_edits(W_NAV_SRC, changes[0].2)
    };
    assert_eq!(
        applied(&rename("spend[ad](p)", "pay__once")),
        W_NAV_SRC.replace("spend", "pay__once")
    );
    assert_eq!(
        applied(&rename("release(k)", "free")),
        W_NAV_SRC.replace("release", "free")
    );
    let shadowing = W_NAV_SRC
        .replace("let k = p.x", "let p = p.x")
        .replace("release(k);\n    k", "release(p);\n    p");
    assert_eq!(applied(&rename("k = p.x", "p")), shadowing);

    let changed = "would change what a name resolves to";
    assert_eq!(
        refusal(&rename("spend[ad: Admit]", "twice")),
        format!(
            "renaming `spend` to `twice` {changed}: `twice` on line 8 of /tmp/weir_lsp_rename_nav.w names another declaration, and would name this one"
        )
    );
    assert_eq!(
        refusal(&rename("twice", "spend")),
        format!(
            "renaming `twice` to `spend` {changed}: `spend` on line 8 of /tmp/weir_lsp_rename_nav.w would name another declaration"
        )
    );
    assert_eq!(
        refusal(&rename("fn spend", "pay")),
        "`fn` names no declaration here: a keyword, a literal, a Core W label or a built-in form is not renamed"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A raw name in a `.w` file, `r#loop`, is the name `loop` declared bare: hover and
/// `prepareRename` show it plainly from either form, and a rename writes every occurrence as
/// the new name is written, `run` or `r#match`; a bare word a use cannot read is refused.
#[test]
fn a_raw_name_is_hovered_and_renamed_as_its_plain_one() {
    let src = "fn loop(r#y: Int) -> Int { r#y }\nfn main() -> Int { r#loop(5) }\n";
    let uri = "file:///tmp/weir_lsp_raw_names.w";
    let mut client = LspClient::start(&[]);
    client.open(uri, src);
    for (needle, placeholder) in [("loop(r#y", "loop"), ("r#loop(5)", "loop"), ("r#y }", "y")] {
        let (line, character) = needle_pos(src, needle, 0, 0);
        let at = doc_pos(uri, line, character);
        let res = client.request("textDocument/prepareRename", at);
        let result = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
        assert_eq!(range_start(result), (line, character), "{needle}");
        let shown = result.get("placeholder").and_then(Json::as_str);
        assert_eq!(shown, Some(placeholder), "{needle}");
    }
    let (line, character) = needle_pos(src, "r#y }", 0, 0);
    let res = client.request("textDocument/hover", doc_pos(uri, line, character));
    let shown = hover_value(&res);
    assert!(shown.contains("y: Int") && !shown.contains("r#"), "{shown}");

    let mut rename = |needle: &str, new: &str| {
        let at = needle_pos(src, needle, 0, 0);
        client.request("textDocument/rename", rename_params(uri, at, new))
    };
    let applied = |res: &Json| {
        let edit = res.get("result").unwrap_or_else(|| panic!("{res:?}"));
        apply_edits(src, document_changes(edit)[0].2)
    };
    let run = src.replace("r#loop", "loop").replace("loop", "run");
    assert_eq!(applied(&rename("loop(r#y", "run")), run);
    assert_eq!(applied(&rename("r#loop(5)", "run")), run);
    assert_eq!(
        applied(&rename("r#loop(5)", "r#match")),
        src.replace("r#loop", "loop").replace("loop", "r#match")
    );
    assert_eq!(
        applied(&rename("r#y }", "r#y2")),
        src.replace("r#y", "r#y2")
    );
    let refused = rename("r#loop(5)", "match");
    let why = refusal(&refused);
    assert!(why.contains("does not elaborate"), "{why}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A frame the server cannot take is answered with a parse error (-32700, id `null`) and
/// skipped, and later requests are served: a body that is not UTF-8, and one longer than
/// `lsp::MAX_FRAME`, whose bytes are read and dropped, never held. A header line too long to
/// frame leaves the stream unframed: the server answers -32700 and ends.
#[test]
fn unreadable_frames_are_answered_and_skipped() {
    let mut client = LspClient::start(&[]);
    let not_utf8 = b"{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"shutdown\",\"params\":\"\xff\"}";
    let header = format!("Content-Length: {}\r\n\r\n", not_utf8.len());
    client.send_bytes(&[header.as_bytes(), not_utf8].concat());
    let rejected = client.recv();
    assert_eq!(error_code(&rejected), Some(-32700), "{rejected:?}");
    assert_eq!(rejected.get("id"), Some(&Json::Null), "{rejected:?}");

    let len = lsp::MAX_FRAME + 1;
    client.send_bytes(format!("Content-Length: {len}\r\n\r\n").as_bytes());
    let chunk = vec![b' '; 1 << 20];
    let mut left = len;
    while left > 0 {
        let n = left.min(chunk.len());
        client.send_bytes(&chunk[..n]);
        left -= n;
    }
    let rejected = client.recv();
    assert_eq!(error_code(&rejected), Some(-32700), "{rejected:?}");
    let unknown = client.request("textDocument/unknownMethod", obj([]));
    assert_eq!(error_code(&unknown), Some(-32601), "{unknown:?}");
    assert_eq!(client.shutdown_and_exit(), 0);

    let mut unframed = LspClient::start(&[]);
    unframed.send_bytes(&[b'a'; 5000]);
    let error = unframed.recv();
    assert_eq!(error_code(&error), Some(-32700), "{error:?}");
    // A stream that lost its framing ends the server, and without `shutdown` not cleanly.
    assert_eq!(unframed.exits_within(common::RUN_LIMIT), 1);
}

/// The protocol's lifecycle (docs/state-machines.md, LSP issue L3): before `initialize` a
/// request is answered -32002 and a notification dropped; a second `initialize` is an error;
/// input that ends without `shutdown` exits 1, after it 0.
#[test]
fn lifecycle_states_over_the_protocol() {
    let mut early = LspClient::spawn(&[]);
    let hover = early.request("textDocument/hover", doc_pos("file:///tmp/x.weir", 0, 0));
    assert_eq!(error_code(&hover), Some(-32002), "{hover:?}");
    early.open(
        "file:///tmp/weir_lsp_early.weir",
        "fn main() -> Int { y }\n",
    );
    let init = early.request("initialize", obj([]));
    assert!(init.get("result").is_some(), "{init:?}");
    let again = early.request("initialize", obj([]));
    assert_eq!(error_code(&again), Some(-32600), "{again:?}");
    let symbols = early.request(
        "textDocument/documentSymbol",
        doc_uri_params("file:///tmp/weir_lsp_early.weir"),
    );
    assert_eq!(
        symbols.get("result"),
        Some(&Json::Null),
        "dropped didOpen: {symbols:?}"
    );
    assert_eq!(early.hang_up(), 1);

    let mut clean = LspClient::start(&[]);
    let res = clean.request("shutdown", Json::Null);
    assert_eq!(res.get("result"), Some(&Json::Null), "{res:?}");
    assert_eq!(clean.hang_up(), 0);
}

/// Hover runs a whole check (the explain probe's) on a thread with the CLI's stack: a program
/// nested nearly as deep as the parser takes is hovered like any other. On the 8 MiB main
/// thread this one overflowed the stack and killed the server.
#[test]
fn hover_on_a_deeply_nested_program() {
    let mut client = LspClient::start(&[("hoverProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_deep.weir";
    client.open(
        uri,
        &format!("fn main() -> Bool {{ {}true }}\n", "!".repeat(990)),
    );
    let published = client.next_publish();
    assert!(publish_diags(&published).is_empty(), "{published:?}");
    let hover = client.request("textDocument/hover", doc_pos(uri, 0, 3));
    assert!(
        hover_value(&hover).contains("fn main() -> Bool"),
        "{hover:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A program whose analysis takes long whatever the machine: `n` `const`s whose initialisers
/// each run until the compile-time fuel, a count the compiler fixes, runs out (R-Comptime;
/// about 0.15 s each in a release build). Each initialiser differs, so no memo shares a run.
fn fuel_burner(n: usize) -> String {
    let consts: String = (0..n)
        .map(|i| format!("const N{i}: Int = {{ let k = {i}; loop {{}} }};\n"))
        .collect();
    format!("{consts}fn main() -> Int {{ N0 }}\n")
}

/// Starts a server that shows progress, opens `uri` with `src`, and returns once the worker has
/// begun analysing it.
fn busy_with(uri: &str, src: &str) -> LspClient {
    let caps = obj([("window", obj([("workDoneProgress", Json::Bool(true))]))]);
    let mut client = LspClient::start_with(obj([("capabilities", caps)]), &[]);
    client.open(uri, src);
    loop {
        let msg = client.recv();
        let value = msg.get("params").and_then(|p| p.get("value"));
        if value.and_then(|v| v.get("kind")).and_then(Json::as_str) == Some("begin") {
            return client;
        }
    }
}

/// Whether the client was sent diagnostics for `uri`.
fn published_for(client: &LspClient, uri: &str) -> bool {
    client.skipped.iter().any(|m| {
        m.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics")
            && m.get("params")
                .and_then(|p| p.get("uri"))
                .and_then(Json::as_str)
                == Some(uri)
    })
}

/// A document whose analysis is under way blocks no request: another document is hovered and
/// navigated meanwhile, and a hover on the busy document is answered `ContentModified` (-32801)
/// as soon as an edit makes it moot.
#[test]
fn a_busy_analysis_blocks_no_request() {
    let slow = "file:///tmp/weir_lsp_busy/slow.w";
    let mut client = busy_with(slow, &fuel_burner(100));
    let small = "file:///tmp/weir_lsp_busy/small.w";
    let small_src = "fn helper(x: Int) -> Int { x +% 1 }\nfn main() -> Int { helper(41) }\n";
    client.open(small, small_src);
    let hover = client.request("textDocument/hover", doc_pos(small, 0, 4));
    assert!(hover_value(&hover).contains("fn helper"), "{hover:?}");
    let def = client.request("textDocument/definition", doc_pos(small, 1, 20));
    assert_eq!(range_start(def.get("result").expect("location")).0, 0);
    assert!(
        !published_for(&client, slow),
        "the slow analysis ended early"
    );

    let busy_hover = client.send_request("textDocument/hover", doc_pos(slow, 0, 6));
    client.change(slow, 2, "fn main() -> Int { 2 }\n");
    let moot = client.response(&busy_hover);
    assert_eq!(error_code(&moot), Some(-32801), "{moot:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// `shutdown` is answered and `exit` ends the server at once while an analysis is still under
/// way: no thread is joined.
#[test]
fn exit_while_an_analysis_runs() {
    let slow = "file:///tmp/weir_lsp_exit/slow.w";
    let mut client = busy_with(slow, &fuel_burner(100));
    let res = client.request("shutdown", Json::Null);
    assert_eq!(res.get("result"), Some(&Json::Null), "{res:?}");
    let exit = Instant::now();
    client.notify("exit", Json::Null);
    assert_eq!(client.exits_within(Duration::from_secs(5)), 0);
    assert!(
        !published_for(&client, slow),
        "the analysis ended before `exit`"
    );
    assert!(exit.elapsed() < Duration::from_secs(5));
}

/// A rename follows the rule of every request on a query thread: an edit of its document while
/// it is computed answers it `ContentModified` (-32801), as it does the `prepareRename` and the
/// hover waiting beside it, and a later rename of the document supersedes it (-32800).
#[test]
fn a_stale_rename_is_answered_as_any_stale_request() {
    let slow = "file:///tmp/weir_lsp_stale_rename.w";
    let mut client = busy_with(slow, &fuel_burner(100));
    let superseded = client.send_request("textDocument/rename", rename_params(slow, (0, 6), "M0"));
    let prepare = client.send_request("textDocument/prepareRename", doc_pos(slow, 0, 6));
    let hover = client.send_request("textDocument/hover", doc_pos(slow, 0, 6));
    let rename = client.send_request("textDocument/rename", rename_params(slow, (0, 6), "M1"));
    let res = client.response(&superseded);
    assert_eq!(error_code(&res), Some(-32800), "{res:?}");
    client.change(slow, 2, "fn main() -> Int { 2 }\n");
    let mut pending = vec![prepare, hover, rename];
    while !pending.is_empty() {
        let msg = client.recv();
        let answers = |id: &Json| msg.get("id") == Some(id) && msg.get("method").is_none();
        if let Some(i) = pending.iter().position(answers) {
            assert_eq!(error_code(&msg), Some(-32801), "{msg:?}");
            pending.swap_remove(i);
        }
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A program with a struct, a method, an enum, std imports and a function `weir fmt` would
/// reflow: what the hover and completion tests read.
const EDITOR_SRC: &str = r#"use std::buf::{Buf};
use std::string::{String, println};

struct P { x: Int, y: Int }

impl P {
    fn sum(&self) -> Int with Panic { self.x + self.y }
    fn origin() -> P { P { x: 0, y: 0 } }
}

enum Shape { Dot, Sq(Int) }

/// Squares `x`.
fn sq(x: Int) -> Int with Panic { x * x }

fn  wide( a:Int,b :Int )->Int { a }

fn main() with Alloc, Panic, Stdout {
    let p = P { x: 1, y: 2 };
    let b: Box<Int> = Box::new(3);
    let v: Buf<Int> = Buf::new();
    let n = sq(p.sum());
    let s = String::new();
    let t = (n, true);
    println(&n);
}
"#;

/// `EDITOR_SRC` with `line` written before `main`'s last statement: a buffer in mid-edit.
fn editing(line: &str) -> String {
    EDITOR_SRC.replace("    println(&n);\n", &format!("{line}\n    println(&n);\n"))
}

/// Hover shows what the identifier names and nothing of the check's working: a local as
/// `name: Type` in the surface's spelling (its written type, its initializer's, a region as
/// `in r`, a tuple as written), an expression's type alone, a function of the file or of std by
/// its signature as `weir fmt` writes it, then its doc comment. Never the enclosing function's
/// interface or the explain probe's beliefs.
#[test]
fn hover_shows_types_and_signatures_over_the_protocol() {
    let uri = "file:///tmp/lsp-editor-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, EDITOR_SRC);
    let mut hover = |needle: &str, nth: usize, delta: usize| {
        let (line, character) = needle_pos(EDITOR_SRC, needle, nth, delta);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        let value = hover_value(&res).to_string();
        for dump in ["explain line", "bound ", "instance", "__std__", "[heap]"] {
            assert!(!value.contains(dump), "{needle}: `{dump}` in {value}");
        }
        value
    };
    let block = |code: &str| format!("```weir\n{code}\n```");
    assert_eq!(hover("p.sum()", 0, 0), block("p: P"), "a use");
    assert_eq!(hover("let p", 0, 4), block("p: P"), "its binder");
    assert_eq!(hover("let b", 0, 4), block("b: Box<Int>"), "a written type");
    assert_eq!(hover("let s", 0, 4), block("s: String in heap"), "a region");
    assert_eq!(hover("let t", 0, 4), block("t: (Int, Bool)"), "a tuple");
    assert_eq!(hover("(x: Int", 0, 1), block("x: Int"), "a parameter");
    assert_eq!(hover("self.x", 0, 5), block("x: Int"), "a field");
    assert_eq!(hover("self.x", 0, 0), block("self: &P"), "the receiver");
    assert_eq!(
        hover("Box::new(3)", 0, 5),
        block("Box<Int> in heap"),
        "an expression"
    );
    let sq = format!(
        "{}\n\nSquares `x`.",
        block("fn sq(x: Int) -> Int with Panic")
    );
    assert_eq!(hover("sq(p", 0, 0), sq, "a call");
    assert_eq!(hover("fn sq", 0, 3), sq, "its declaration");
    assert_eq!(
        hover("sum()", 0, 0),
        block("fn sum(&self) -> Int with Panic"),
        "a method"
    );
    assert_eq!(
        hover("wide(", 0, 0),
        block("fn wide(a: Int, b: Int) -> Int"),
        "as `weir fmt` writes it"
    );
    let println = hover("println(&n)", 0, 0);
    let signature = block("pub fn println<T: Display>(x: &T) with Stdout");
    assert!(
        println.starts_with(&format!("{signature}\n\nWrites `x` formatted")),
        "a std function: {println}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A completion response's items as `(label, kind, detail)`, in order.
fn completions(client: &mut LspClient, uri: &str, at: (i64, i64)) -> Vec<(String, i64, String)> {
    let res = client.request("textDocument/completion", doc_pos(uri, at.0, at.1));
    let field = |item: &Json, key: &str| item.get(key).and_then(Json::as_str).map(String::from);
    result_arr(&res)
        .iter()
        .map(|item| {
            let kind = item.get("kind").and_then(Json::as_i64).expect("kind");
            let sort = field(item, "sortText").expect("sortText");
            assert_eq!(sort.len(), 5, "{item:?}");
            (
                field(item, "label").expect("label"),
                kind,
                field(item, "detail").expect("detail"),
            )
        })
        .collect()
}

/// The item labelled `label`.
fn labelled<'a>(items: &'a [(String, i64, String)], label: &str) -> (i64, &'a str) {
    let found = items.iter().find(|(l, ..)| l == label);
    let (_, kind, detail) = found.unwrap_or_else(|| panic!("no `{label}` in {items:?}"));
    (*kind, detail)
}

/// `textDocument/completion` is advertised with its trigger characters and answers in its three
/// contexts while the buffer is in mid-edit: after `e.` the fields and methods of `e`'s type,
/// from the last text that elaborated (a local's initializer, a std type's methods); after a
/// path the variants of an enum, the associated functions of a type and a std module's items;
/// elsewhere the locals, the file's items, its imports, the prelude and the keywords, a local
/// first. A buffer with a syntax error still completes names; a `.w` document has none.
#[test]
fn completion_over_the_protocol() {
    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    let uri = "file:///tmp/lsp-editor-completion.weir";
    client.open(uri, EDITOR_SRC);
    assert!(publish_errors(&client.next_publish()).is_empty());
    let mut version = 1;
    let mut after = |client: &mut LspClient, line: &str| {
        let src = editing(line);
        version += 1;
        client.change(uri, version, &src);
        let at = needle_pos(&src, line, 0, line.len());
        completions(client, uri, at)
    };

    let members = after(&mut client, "    p.");
    let labels: Vec<&str> = members.iter().map(|(l, ..)| l.as_str()).collect();
    assert_eq!(labels, ["x", "y", "sum"], "{members:?}");
    assert_eq!(labelled(&members, "x"), (5, "x: Int"));
    assert_eq!(
        labelled(&members, "sum"),
        (2, "fn sum(&self) -> Int with Panic")
    );
    let typed = after(&mut client, "    let z = s.pu");
    assert_eq!(
        labelled(&typed, "push_str"),
        (2, "pub fn push_str(&mut self, s: Str) with Alloc in r")
    );
    assert!(typed.iter().all(|(l, ..)| l != "sum"), "{typed:?}");

    let variants = after(&mut client, "    let k = Shape::");
    assert_eq!(
        variants,
        [
            ("Dot".to_string(), 20, "Dot".to_string()),
            ("Sq".to_string(), 20, "Sq(Int)".to_string())
        ]
    );
    let associated = after(&mut client, "    let k = P::");
    assert_eq!(
        associated,
        [("origin".to_string(), 3, "fn origin() -> P".to_string())]
    );
    let consts = after(&mut client, "    let k = ExitCode::");
    let labels: Vec<&str> = consts.iter().map(|(l, ..)| l.as_str()).collect();
    assert_eq!(labels, ["from", "SUCCESS", "FAILURE"], "{consts:?}");
    assert_eq!(labelled(&consts, "FAILURE").0, 21, "{consts:?}");
    let module = after(&mut client, "    let k = std::buf::");
    assert_eq!(labelled(&module, "Buf").0, 22, "{module:?}");
    let modules = after(&mut client, "    let k = std::");
    assert_eq!(labelled(&modules, "string"), (9, "std::string"));

    // `(1 + ;` does not parse: the names come from the buffer's own tree.
    let src = editing("    let k = (1 + ;\n    ");
    let (_, errors) = weir::surface::read::parse::parse(weir::syntax::FileId::ENTRY, &src);
    assert!(!errors.is_empty(), "the buffer has a syntax error");
    client.change(uri, 99, &src);
    let names = completions(&mut client, uri, needle_pos(&src, "+ ;\n    ", 0, 8));
    assert_eq!(names[0].1, 6, "a local first: {names:?}");
    assert_eq!(labelled(&names, "p"), (6, "let p = P { x: 1, y: 2 };"));
    assert_eq!(labelled(&names, "b"), (6, "b: Box<Int>"));
    assert_eq!(
        labelled(&names, "sq"),
        (3, "fn sq(x: Int) -> Int with Panic")
    );
    assert_eq!(labelled(&names, "P"), (22, "struct P"));
    assert_eq!(labelled(&names, "Shape"), (13, "enum Shape"));
    assert_eq!(labelled(&names, "String"), (22, "pub struct String"));
    assert_eq!(labelled(&names, "println").0, 3);
    assert_eq!(labelled(&names, "Alloc").0, 8);
    assert_eq!(labelled(&names, "Option"), (13, "prelude enum"));
    assert_eq!(labelled(&names, "Int"), (22, "built-in type"));
    assert_eq!(labelled(&names, "let"), (14, "keyword"));

    // The names an `if let` and a `while let` bind are in scope in their blocks, a `let … else`'s
    // after it.
    let line = "    while let Some(rest) = v.pop() { if let Sq(edge) = Dot { e } }";
    let src = editing(&format!(
        "    let Sq(side) = Sq(1) else {{ return }};\n{line}"
    ));
    client.change(uri, 100, &src);
    let names = completions(&mut client, uri, needle_pos(&src, "{ e }", 0, 3));
    for name in ["side", "rest", "edge"] {
        assert_eq!(labelled(&names, name), (6, "pattern binding"));
    }
    let names = completions(&mut client, uri, needle_pos(&src, line, 0, line.len()));
    assert!(names.iter().all(|(l, ..)| l != "edge"), "{names:?}");

    let core = "file:///tmp/lsp-editor-completion.w";
    client.open(core, "fn main() -> Int { 1 }\n");
    assert!(completions(&mut client, core, (0, 19)).is_empty());
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// `completion::complete` is a function of the buffer, a position and an analysis: without an
/// analysis it completes by name (a syntax error in the buffer changes nothing) and types a
/// receiver from what its binder is written with or what its initializer's declarations give;
/// with the analysis of an earlier text it types a receiver whose `let` that text has. Nothing
/// completes inside a comment, a string, a character literal or a hole's format specification;
/// a cursor just before a literal's or a block comment's opening delimiter, or just after its
/// closing one, is outside it.
#[test]
fn completion_is_a_function_of_the_buffer_and_an_analysis() {
    use lsp::completion::{Checked, Kind, complete};
    let at = |src: &str, needle: &str| (src.find(needle).expect("needle") + needle.len()) as u32;
    let labels = |checked: Option<&Checked<'_>>, src: &str, needle: &str| -> Vec<String> {
        let items = complete(checked, src, at(src, needle));
        assert!(items.iter().all(|i| !i.detail.contains('\n')), "{items:?}");
        items.into_iter().map(|i| i.label.to_string()).collect()
    };

    let packet =
        "fn f() { with sink = Log; let [tag @ ..[2], rest @ ..] = s else { return }; here }";
    let names = labels(None, packet, "; here");
    for name in ["sink", "tag", "rest"] {
        assert!(names.iter().any(|l| l == name), "{name}: {names:?}");
    }
    let zipped = "fn f() { for lhs in xs, rhs in ys { here } }";
    let inside = labels(None, zipped, "{ here");
    assert!(inside.iter().any(|l| l == "lhs") && inside.iter().any(|l| l == "rhs"));
    assert!(!labels(None, zipped, "in ys").iter().any(|l| l == "lhs"));
    let broken = editing("    let k = (1 + ;\n    wi");
    let names = complete(None, &broken, at(&broken, "    wi"));
    let sq = names.iter().find(|i| i.label == "sq").expect("sq");
    assert_eq!(
        (sq.kind, sq.detail.as_ref()),
        (Kind::Function, "fn sq(x: Int) -> Int with Panic")
    );
    for name in [
        "t", "n", "wide", "main", "Buf", "Result", "Some", "panic", "while",
    ] {
        assert!(names.iter().any(|i| i.label == name), "{name}: {names:?}");
    }
    let wide = names.iter().find(|i| i.label == "wide").expect("wide");
    assert_eq!(wide.detail, "fn wide(a:Int,b :Int)->Int", "on one line");
    let bounded = format!("limit quiet = names any;\n{broken}");
    let names = complete(None, &bounded, at(&bounded, "    wi"));
    let quiet = names.iter().find(|i| i.label == "quiet").expect("quiet");
    assert_eq!(quiet.kind, Kind::TypeParameter, "a `bound` item: {quiet:?}");

    let method = EDITOR_SRC.replace("{ self.x + self.y }", "{ self. }");
    assert_eq!(labels(None, &method, "{ self."), ["x", "y", "sum"]);
    let unknown = editing("    s.");
    let declared = labels(None, &unknown, "    s.");
    assert!(declared.iter().any(|l| l == "push_str"), "{declared:?}");
    assert!(declared.iter().all(|l| l != "sum"), "{declared:?}");
    let chained = editing("    P::origin().");
    assert_eq!(labels(None, &chained, "origin()."), ["x", "y", "sum"]);
    let ops = editing("    Stdout.");
    assert_eq!(
        labels(None, &ops, "Stdout."),
        ["write", "write_bytes", "try_write"]
    );

    let an = Analysis::load("editor.weir", EDITOR_SRC, &FsLoader, Default::default());
    assert!(an.program().is_ok());
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let typed = labels(Some(&checked), &unknown, "    s.");
    assert!(typed.iter().any(|l| l == "push_str"), "{typed:?}");
    assert!(typed.iter().all(|l| l != "sum"), "{typed:?}");
    let boxed = editing("    v.");
    let buf = labels(Some(&checked), &boxed, "    v.");
    assert!(buf.iter().any(|l| l == "push"), "{buf:?}");
    // What only the check types (an `if`) completes by the check's type: a type the buffer
    // declares, a built-in one, and one of a std module it does not import.
    let lets = "    let m = if true { p } else { p };\n    let k = if true { 1 } else { 2 };\n    let d = if true { std::debug::debug_str(b\"x\") } else { std::debug::debug_str(b\"y\") };";
    let an = Analysis::load("editor.weir", &editing(lets), &FsLoader, Default::default());
    assert!(an.program().is_ok(), "{:?}", an.program().err());
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let at_recv = |recv: &str| {
        let src = editing(&format!("{lets}\n    {recv}."));
        labels(Some(&checked), &src, &format!("    {recv}."))
    };
    assert_eq!(at_recv("m"), ["x", "y", "sum"]);
    let literal = labels(None, &editing("    let k2 = 1;\n    k2."), "k2.");
    assert_eq!(at_recv("k"), literal, "the check's `Int` as a literal's");
    assert!(
        !at_recv("d").is_empty(),
        "a std type the buffer does not import"
    );

    assert!(labels(None, EDITOR_SRC, "/// Squ").is_empty(), "a comment");
    let string = editing("    let m = \"p.\";");
    assert!(labels(None, &string, "\"p.").is_empty(), "a string");
    let ch = editing("    let m = 'p';");
    assert!(labels(None, &ch, "'p").is_empty(), "a character literal");
    let block = editing("    /* wi */");
    assert!(labels(None, &block, "/* wi").is_empty(), "a block comment");
    let completes =
        |src: &str, needle: &str| labels(None, src, needle).iter().any(|l| l == "while");
    assert!(
        completes(&editing("    wi/* c */"), "    wi"),
        "before a block comment"
    );
    assert!(
        completes(&editing("    /* c */"), "*/"),
        "after a block comment"
    );
    assert!(
        completes(&editing("    let m = wi'p';"), "= wi"),
        "before a literal"
    );
    assert!(
        completes(&editing("    let m = 'p'"), "'p'"),
        "after a literal"
    );
    assert!(labels(None, &editing("    let m = 1."), "= 1.").is_empty());
    // A hole's format specification is literal text; the hole's expression before it completes.
    let spec = editing("    let m = f\"{wi:wi}\";");
    assert!(
        labels(None, &spec, "{wi:wi").is_empty(),
        "a format specification"
    );
    assert!(
        completes(&spec, "{wi"),
        "a hole's expression before its spec"
    );
}

/// Completion names an aliased import by its alias (`B`, `biggest`), never by the item's own
/// name, and completes a path through an item's or a module's alias (`B::`, `order::`); an
/// unresolved aliased item is offered as the reference its `use` writes, and a path through a
/// name that is no alias is completed as before.
#[test]
fn completion_names_imports_by_their_aliases() {
    use lsp::completion::complete;
    let src = "use std::buf::{Buf as B};\nuse std::cmp::max as biggest;\nuse std::cmp as order;\nuse std::nosuch::{gone as lost, kept};\nstruct P { x: Int }\nimpl P {\n    fn origin() -> P { P { x: 0 } }\n}\nfn main() {\n    let k = ;\n    let a = B::;\n    let b = order::;\n    let c = P::;\n}\n";
    let items = |needle: &str| {
        let at = src.find(needle).expect("needle") + needle.len();
        complete(None, src, at as u32)
    };
    let names = items("let k = ");
    let label = |l: &str| names.iter().find(|i| i.label == l);
    assert!(label("B").is_some(), "{names:?}");
    assert!(label("biggest").is_some(), "{names:?}");
    assert!(
        label("Buf").is_none() && label("max").is_none(),
        "{names:?}"
    );
    let lost = label("lost").expect("the unresolved alias");
    assert_eq!(lost.detail, "use std::nosuch::{gone as lost}");
    assert_eq!(
        label("kept").expect("kept").detail,
        "use std::nosuch::{kept}"
    );
    let words = |w: &str| w.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    assert!(names.iter().all(|i| words(i.label)), "{names:?}");

    let labels = |needle: &str| -> Vec<String> {
        (items(needle).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    assert!(labels("B::").contains(&"new".to_string()), "B::");
    assert!(labels("order::").contains(&"max".to_string()), "order::");
    assert_eq!(labels("P::"), ["origin"]);
}

/// After `#[` completion offers the attributes that may stand there (surface.md §3): before an
/// item `test`, the three inline hints and `on_abort = `, narrowed by the item keyword written
/// after it; before a method of an `impl` or a trait or a handler's clause the hints alone; none
/// in a body, before an op or before a member no attribute is for.
#[test]
fn completion_after_an_attribute_opener_offers_what_stands_there() {
    use lsp::completion::complete;
    let labels = |src: &str| -> Vec<String> {
        let at = src.find("#[\n").expect("an opener") as u32 + 2;
        (complete(None, src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    let hints = ["inline", "inline(always)", "inline(never)"];
    let item = [
        "test",
        "inline",
        "inline(always)",
        "inline(never)",
        "on_abort = ",
    ];
    assert_eq!(labels("#[\n"), item);
    assert_eq!(labels("#[\nfn f() {}\n"), item[..4]);
    assert_eq!(labels("#[\npub fn f() {}\n"), item[..4]);
    assert_eq!(labels("#[\nconst fn f() {}\n"), item[..4]);
    // A word of no item, the rest of a half-written line, says nothing of what follows.
    assert_eq!(labels("#[\nfoo fn f() {}\n"), item);
    assert_eq!(labels("#[\nstruct S: linear { x: Int }\n"), ["on_abort = "]);
    assert!(labels("#[\nenum E { A }\n").is_empty());
    assert_eq!(labels("impl S {\n    #[\n    fn f(&self) {}\n}\n"), hints);
    assert!(labels("impl S {\n    #[\n    type X = Int;\n}\n").is_empty());
    assert_eq!(labels("trait T {\n    #[\n}\n"), hints);
    assert_eq!(
        labels("trait T {\n    #[\n    fn p(&self) -> Int { 1 }\n}\n"),
        hints
    );
    // A required method takes no hint, and a kind is written once an item.
    assert!(labels("trait T {\n    #[\n    fn r(&self) -> Int;\n}\n").is_empty());
    assert_eq!(labels("#[test]\n#[\nfn t() {}\n"), hints);
    assert_eq!(labels("#[\n#[inline]\nfn t() {}\n"), ["test"]);
    let arg = "#[inline(\nfn f() {}\n";
    let at = arg.find('(').expect("an argument") as u32 + 1;
    let names: Vec<&str> = complete(None, arg, at).iter().map(|i| i.label).collect();
    assert_eq!(names, ["always", "never"]);
    assert_eq!(
        labels("handler H for E {\n    #[\n    fallible fn op() { 1 }\n}\n"),
        hints
    );
    assert!(labels("handler H for E {\n    #[\n    finally {}\n}\n").is_empty());
    assert!(labels("effect E {\n    #[\n    fn op();\n}\n").is_empty());
    assert!(labels("fn f() {\n    #[\n}\n").is_empty());
    // A closed block is no member's: an attribute after an `impl` stands before an item. A `;`
    // ends the item a keyword began: a block after a derived impl is no impl's.
    assert_eq!(
        labels("impl S {\n    fn f(&self) {}\n}\n#[\nfn g() {}\n"),
        item[..4]
    );
    assert!(labels("impl Tr for S = H;\n{\n    #[\n}\n").is_empty());
    // A name begun after the opener completes too.
    let begun = "#[inl\nfn f() {}\n";
    let at = begun.find("inl").expect("begun") as u32 + 3;
    let names: Vec<&str> = complete(None, begun, at).iter().map(|i| i.label).collect();
    assert_eq!(names, item[..4]);
    // A name begun after an attribute already written: that kind is not offered again.
    let begun = "#[test]\n#[inl\nfn f() {}\n";
    let at = begun.find("inl").expect("begun") as u32 + 3;
    let names: Vec<&str> = complete(None, begun, at).iter().map(|i| i.label).collect();
    assert_eq!(names, hints);
}

/// In a file of the checkout's std (a package named `std`, as rename judges it), completion
/// after `#[` offers `builtin` beside what a user's file gets; in a user's file it does not.
#[test]
fn completion_offers_builtin_in_a_file_of_std() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/std/sched.weir");
    let src = std::fs::read_to_string(path).expect("std/sched.weir");
    let text = src.replacen("#[builtin]", "#[", 1);
    let at = needle_pos(&text, "#[\n", 0, 2);
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    let std_uri = format!("file://{path}");
    client.open(&std_uri, &text);
    let user_uri = "file:///tmp/not-std/sched.weir";
    client.open(user_uri, &text);
    let labels = |items: Vec<(String, i64, String)>| -> Vec<String> {
        items.into_iter().map(|(l, ..)| l).collect()
    };
    let in_std = labels(completions(&mut client, &std_uri, at));
    let outside = labels(completions(&mut client, user_uri, at));
    assert!(in_std.iter().any(|l| l == "builtin"), "{in_std:?}");
    assert!(outside.iter().all(|l| l != "builtin"), "{outside:?}");
    // Before a method of an inherent `impl` of std, `builtin` beside the hints.
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/std/option.weir");
    let src = std::fs::read_to_string(path).expect("std/option.weir");
    let text = src.replacen("    #[builtin]", "    #[", 1);
    let at = needle_pos(&text, "    #[\n", 0, 6);
    let option_uri = format!("file://{path}");
    client.open(&option_uri, &text);
    let method = labels(completions(&mut client, &option_uri, at));
    assert_eq!(
        method,
        ["inline", "inline(always)", "inline(never)", "builtin"],
        "{method:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Hover on a hinted function shows its attribute line above its signature, as `weir fmt` lays
/// it out; and an edit that adds, changes or removes only an inline hint publishes the
/// diagnostics the text before it did and, for a function, rechecks nothing (the check memo
/// leaves the hint out, `memo::same_fn`): a clause's hint rechecks its handler alone, whose
/// spans it moves.
#[test]
fn an_inline_hint_is_shown_on_hover_and_its_edit_rechecks_nothing() {
    let uri = "file:///tmp/inline-hint-edit.weir";
    let src = "fn noisy() -> Int {\n    let unused = 1;\n    2\n}\n\nfn twice(x: Int) -> Int {\n    x *% 2\n}\n\neffect Ask {\n    fn get() -> Int;\n}\n\nhandler One for Ask {\n    fn get() {\n        1\n    }\n}\n\nfn main() -> Int {\n    noisy() +% twice(with One { get() })\n}\n";
    let always = src.replace("fn twice", "#[inline(always)]\nfn twice");
    let never = always.replace("inline(always)", "inline(never)");
    let clause = src.replace("    fn get() {", "    #[inline]\n    fn get() {");
    let versions = [
        src.to_string(),
        always.clone(),
        never,
        src.to_string(),
        clause.clone(),
    ];
    let mut client = LspClient::start(&[("textDocumentSync", Json::Int(1))]);
    client.open(uri, &versions[0]);
    let first = publish_of(&mut client, uri, 1);
    assert!(
        first.iter().any(|d| code_of(d) == Some("S-UnusedVar")),
        "{first:?}"
    );
    for (k, text) in versions.iter().enumerate().skip(1) {
        let version = k as i64 + 1;
        client.change(uri, version, text);
        assert_eq!(publish_of(&mut client, uri, version), first, "{text}");
    }
    client.change(uri, 6, &always);
    publish_of(&mut client, uri, 6);
    let (line, col) = needle_pos(&always, "twice", 0, 0);
    let hover = client.request("textDocument/hover", doc_pos(uri, line, col));
    assert!(
        hover_value(&hover).contains("#[inline(always)]\nfn twice(x: Int) -> Int"),
        "{hover:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);

    let path = "/tmp/inline-hint-edit.weir";
    let load = |text: &str| Analysis::load_watched(path, text, &FsLoader, server_load(), None);
    let edited = |from: &str, to: &str| {
        let an = load(from).unwrap_or_else(|_| panic!("uncancelled"));
        assert!(an.report().is_ok());
        let next = an.reanalyse(path, to, &FsLoader, server_load(), None);
        let next = next.unwrap_or_else(|_| panic!("uncancelled"));
        let r = next.report().expect("elaborated");
        (r.rechecked.clone(), r.reused)
    };
    for (from, to) in [(src, &always), (&always, &src.to_string())] {
        let (rechecked, reused) = edited(from, to);
        assert!(rechecked.is_empty() && reused > 0, "{rechecked:?}\n{to}");
    }
    let (rechecked, _) = edited(src, &clause);
    assert!(
        !rechecked.is_empty() && rechecked.iter().all(|u| format!("{u:?}").contains("One")),
        "{rechecked:?}"
    );
}

/// Each keyword completion offers is one `editors/nvim/syntax/weir.vim` highlights, so the two
/// lists follow the grammar together.
#[test]
fn completion_keywords_are_highlighted() {
    let vim = include_str!("../editors/nvim/syntax/weir.vim");
    let highlighted: Vec<&str> = (vim.lines())
        .filter_map(|l| l.strip_prefix("syn keyword "))
        .flat_map(str::split_whitespace)
        .collect();
    for keyword in lsp::completion::KEYWORDS {
        assert!(
            highlighted.contains(keyword),
            "`{keyword}` is not in weir.vim"
        );
    }
}

/// A buffer whose `BinaryHeap` nothing has typed yet, around an element type with fields and a
/// method of its own, which a completion that does not know the heap's type would offer.
const HEAP_HEAD: &str = "use std::cmp::{Ord, Order};
use std::heap::{BinaryHeap};

struct Freq: copy {
    k: Int,
    f: Int,
}

impl Ord for Freq {
    fn cmp(&self, o: &Self) -> Order {
        self.f.cmp(&o.f)
    }
}

fn main() with Alloc, Panic {
";

/// The methods of `std::heap`'s `BinaryHeap`, in the order completion lists them.
const HEAP_METHODS: &[&str] = &[
    "len",
    "is_empty",
    "capacity",
    "peek",
    "iter",
    "into_buf",
    "pop",
    "try_push",
    "replace_top",
    "update_top",
    "into_sorted_buf",
    "retain",
    "clear",
    "drain",
    "reserve",
    "shrink_to_fit",
    "push",
    "append",
    "clone",
    "debug",
];

/// Constructors returning `Result<Conn, Fault>`, `Self`, `Result<Self, Fault>` and
/// `Option<Self>`, a method chain and a field chain, generic functions and a `use` alias.
const CONN_HEAD: &str = "use std::heap::{BinaryHeap as BH};

struct Fault { code: Int }

struct Conn { fd: Int }

impl Conn {
    fn open(fd: Int) -> Result<Conn, Fault> {
        Ok(Conn { fd })
    }
    fn new() -> Self {
        Conn { fd: 0 }
    }
    fn try_new() -> Result<Self, Fault> {
        Ok(Conn { fd: 0 })
    }
    fn maybe() -> Option<Self> {
        None
    }
    fn link(&self) -> Link {
        Link { cost: 0, peer: Peer { id: self.fd } }
    }
    fn send(&self /* once */) -> Int {
        self.fd
    }
    fn id(&self) -> Int // the descriptor
    {
        self.fd
    }
}

enum Shape { Dot, Sq(Int) }

impl Shape {
    fn area(&self) -> Int {
        0
    }
}

const LIMIT: Int = 3;

struct Link { cost: Int, peer: Peer }

struct Peer { id: Int }

impl Peer {
    fn ping(&self) -> Int {
        self.id
    }
}

fn first<T>(v: T) -> T {
    v
}

fn wrap<T>(v: T) -> Result<T, Fault> {
    Ok(v)
}

fn mk() -> BH<Int> {
    BH::new()
}

fn main() -> Result<Int, Fault> {
";

/// `buffer` without its `$0`, and the byte the `$0` was at.
fn cursor(buffer: &str) -> (String, u32) {
    let at = buffer.find("$0").expect("a `$0` cursor");
    (buffer.replacen("$0", "", 1), at as u32)
}

/// Completion with no analysis in buffers no check has typed. A receiver is typed by what its
/// initializer's declarations give: a constructor's declared result (never a guess from the
/// path's name), `Self` wherever a result writes it, `?` on a `Result` or an `Option`, a
/// method's result and a field's type, a callee's type parameter as its argument or receiver
/// fixes it (unknown when nothing does). A type name is the declaration the file's scope
/// gives it (its own, through a `use` and its alias, or a module path), never a same-named
/// type of another module. A receiver of no known type completes to nothing, and a name may be
/// a built-in function. Each row is a buffer with `$0` at the cursor, the labels it offers (all
/// of them, in order, when `whole`), and labels it must not offer.
#[test]
fn completion_types_receivers_by_their_declarations() {
    use lsp::completion::complete;
    // What it is, the buffer, the labels it offers (all of them when `whole`), and those it must not.
    type Row<'s> = (&'s str, String, &'s [&'s str], bool, &'s [&'s str]);
    let heap = |body: &str| format!("{HEAP_HEAD}{body}\n}}\n");
    let conn = |body: &str| format!("{CONN_HEAD}{body}\n}}\n");
    let conn_fns = &["fd", "link", "send", "id"][..];
    let encodes = &["encode"][..];
    let area = &["area"][..];
    let freq = &["k", "f", "cmp"][..];
    let none = &[][..];
    let rows: Vec<Row<'_>> = vec![
        ("an unannotated heap", heap("    let h = BinaryHeap::new();\n    h.$0"), HEAP_METHODS, true, freq),
        ("an annotated heap", heap("    let h: BinaryHeap<Freq> = BinaryHeap::new();\n    h.$0"), HEAP_METHODS, true, none),
        (
            "a heap pushed to",
            heap("    let h = BinaryHeap::new();\n    h.push(Freq { k: 1, f: 1 });\n    h.$0"),
            HEAP_METHODS,
            true,
            none,
        ),
        ("a `let` whose `;` is missing", heap("    let h = BinaryHeap::new()\n    h.$0"), HEAP_METHODS, true, none),
        (
            "a heap's element by its annotation",
            heap("    let h: BinaryHeap<Freq> = BinaryHeap::new();\n    let top = h.pop()?;\n    top.$0"),
            freq,
            true,
            none,
        ),
        (
            "a heap's element nothing fixed",
            heap("    let h = BinaryHeap::new();\n    let top = h.pop()?;\n    top.$0"),
            none,
            true,
            none,
        ),
        (
            "a parameter of type `&Self`",
            format!("{}}}\n", HEAP_HEAD.replace("self.f.cmp(&o.f)", "o.$0")),
            freq,
            true,
            none,
        ),
        ("a constructor returning a `Result`", conn("    let c = Conn::open(3);\n    c.$0"), &["clone"], false, conn_fns),
        ("`?` on a constructor's `Result`", conn("    let c = Conn::open(3)?;\n    c.$0"), conn_fns, true, none),
        ("a constructor returning `Self`", conn("    Conn::new().$0"), conn_fns, true, none),
        ("`?` on a `Result<Self, _>`", conn("    let c = Conn::try_new()?;\n    c.$0"), conn_fns, true, none),
        ("`?` on an `Option<Self>`", conn("    Conn::maybe()?.$0"), conn_fns, true, none),
        ("a method's result", conn("    let c = Conn::new();\n    c.link().$0"), &["cost", "peer"], true, none),
        ("a chain through a method and a field", conn("    let c = Conn::new();\n    c.link().peer.$0"), &["id", "ping"], true, none),
        ("a generic function's argument", conn("    let c = first(Conn::new());\n    c.$0"), conn_fns, true, none),
        ("`?` on a generic function's result", conn("    wrap(Conn::new())?.$0"), conn_fns, true, none),
        ("a type parameter nothing fixes", conn("    let c = first(nowhere());\n    c.$0"), none, true, none),
        ("an alias in a written type", conn("    let h: BH<Int> = BH::new();\n    h.$0"), HEAP_METHODS, true, none),
        ("an alias in a parameter's type", conn("    Ok(0)\n}\n\nfn g(h: &BH<Int>) {\n    h.$0"), HEAP_METHODS, true, none),
        ("an alias in a result type", conn("    mk().$0"), HEAP_METHODS, true, none),
        ("a receiver of no known type", conn("    let x = nowhere(1);\n    x.$0"), none, true, none),
        ("a closure's untyped parameter", conn("    let g = |q| q.$0"), none, true, none),
        ("a parameter named like an effect", conn("    Ok(0)\n}\n\nfn g(Stdout: Conn) {\n    Stdout.$0"), conn_fns, true, none),
        (
            "`self` in a trait's default method",
            conn("    Ok(0)\n}\n\ntrait Named {\n    fn name(&self) -> Int;\n    fn make() -> Self;\n    fn me(&self) -> Self;\n    fn shout(&self) -> Int {\n        self.name()\n    }\n    fn whisper(&self) -> Int {\n        self.me().$0\n    }"),
            &["name", "me", "shout", "whisper"],
            true,
            none,
        ),
        ("a struct named like std's", "struct Error { code: Int }\n\nfn main() {\n    let e = Error { code: 1 };\n    e.$0\n}\n".into(), &["code"], true, none),
        ("a parameter of a type named like std's", "struct Date { y: Int }\n\nfn f(d: Date) {\n    d.$0\n}\n".into(), &["y"], true, none),
        (
            "a type named like std's, beside std's by its path",
            "struct BinaryHeap { a: Int }\n\nimpl BinaryHeap {\n    fn new() -> Self {\n        BinaryHeap { a: 0 }\n    }\n}\n\nfn main() {\n    let h = BinaryHeap::new();\n    let s = std::heap::BinaryHeap::new();\n    h.$0\n}\n".into(),
            &["a"],
            true,
            none,
        ),
        (
            "std's type by its path, beside one named like it",
            "struct BinaryHeap { a: Int }\n\nfn main() {\n    std::heap::BinaryHeap::new().$0\n}\n".into(),
            HEAP_METHODS,
            true,
            &["a"],
        ),
        (
            "an imported type named like other modules'",
            "use std::error::{Error};\n\nfn f(e: &Error) {\n    e.$0\n}\n".into(),
            &["raw_os_error"],
            false,
            &["line", "column", "message"],
        ),
        (
            "a module a `use` names",
            "use std::heap;\n\nfn main() {\n    let h = heap::BinaryHeap::new();\n    h.$0\n}\n".into(),
            HEAP_METHODS,
            true,
            none,
        ),
        ("a prelude enum's variants", conn("    let o = Option::$0"), &["Some", "None"], false, &["Ok"]),
        ("a built-in function", conn("    let n = size_o$0"), &["size_of"], false, none),
        ("no built-in only syntax spells", conn("    let n = fad$0"), none, false, &["fadd"]),
        ("no private item of std", conn("    let n = sift_$0"), none, false, &["sift_up", "sift_down"]),
        ("a trait's methods by its path", conn("    Ok(0)\n}\n\ntrait Named {\n    fn name(&self) -> Int;\n    fn make() -> Int;\n}\n\nfn g() {\n    let n = Named::$0"), &["name", "make"], true, none),
        ("an `Int` literal", conn("    let n = 5;\n    n.$0"), encodes, false, none),
        ("a `u8` literal", conn("    let n = 5u8;\n    n.$0"), encodes, false, none),
        ("an `f32` literal", conn("    let n = 1.5f32;\n    n.$0"), encodes, false, none),
        ("a `char` literal", conn("    let n = 'c';\n    n.$0"), encodes, false, none),
        ("a `Str` literal", conn("    let n = \"s\";\n    n.$0"), encodes, false, none),
        ("a `Bool` literal", conn("    let n = true;\n    n.$0"), encodes, false, none),
        ("a `const`", conn("    let n = LIMIT;\n    n.$0"), encodes, false, none),
        ("a parenthesized expression", conn("    let q = (Conn::new());\n    q.$0"), conn_fns, true, none),
        ("`??` on an `Option`", conn("    let q = Conn::maybe() ?? Fault { code: 1 };\n    q.$0"), conn_fns, true, none),
        ("`??` on what is no `Option`", conn("    let q = nowhere() ?? Fault { code: 1 };\n    q.$0"), &["code"], true, none),
        ("a struct literal", conn("    let f = Fault { code: 1 };\n    f.$0"), &["code"], true, none),
        (
            "a struct literal of `Self`",
            conn("    Ok(0)\n}\n\nimpl Fault {\n    fn again(&self) -> Int {\n        let me = Self { code: 1 };\n        me.$0\n    }"),
            &["code", "again"],
            true,
            none,
        ),
        ("a variant by its enum's path", conn("    let s = Shape::Sq(2);\n    s.$0"), area, true, none),
        ("a variant written bare", conn("    let s = Sq(2);\n    s.$0"), area, true, none),
        ("a unit variant by its path", conn("    let s = Shape::Dot;\n    s.$0"), area, true, none),
        ("a unit variant written bare", conn("    let s = Dot;\n    s.$0"), area, true, none),
        ("a prelude variant", conn("    let o = Some(3);\n    o.$0"), &["is_some"], false, none),
        ("a prelude variant by its path", conn("    let o = Option::Some(3);\n    o.$0"), &["is_some"], false, none),
        ("a variant another enum has", conn("    let b = Fault::Sq(1);\n    b.$0"), none, true, none),
        ("a variant the enum lacks", conn("    let b = Shape::Circle(1);\n    b.$0"), none, true, none),
        ("a variant the prelude enum lacks", conn("    let b = Option::Circle(1);\n    b.$0"), none, true, none),
        ("a `Box`'s content", conn("    let b: Box<Conn> = Box::new(Conn::new());\n    b.$0"), conn_fns, true, none),
        ("a `Box` written bare", conn("    Ok(0)\n}\n\nfn g(b: Box) {\n    b.$0"), none, true, none),
        ("a module alias in a written type", "use std::heap as hp;\n\nfn g(h: hp::BinaryHeap<Int>) {\n    h.$0\n}\n".into(), HEAP_METHODS, true, none),
        ("a module no `use` names", "fn main() {\n    heap::BinaryHeap::new().$0\n}\n".into(), none, true, none),
        ("a `let mut` whose `;` is missing", heap("    let mut h = BinaryHeap::new()\n    h.$0"), HEAP_METHODS, true, none),
        (
            "a written `let` whose `;` is missing",
            heap("    let h: BinaryHeap<Freq> = BinaryHeap::new()\n    h.$0"),
            HEAP_METHODS,
            true,
            none,
        ),
        (
            "a written type naming what a `use` renamed",
            conn("    Ok(0)\n}\n\nfn g(h: BinaryHeap<Int>) {\n    h.$0"),
            none,
            true,
            none,
        ),
        (
            "a `let` whose `;` is missing before another",
            heap("    let h = BinaryHeap::new()\n    let k = 1\n    h.$0"),
            HEAP_METHODS,
            true,
            none,
        ),
        (
            "a `let` after the cursor",
            heap("    let h = BinaryHeap::new()\n    h.$0\n    let h = 1"),
            HEAP_METHODS,
            true,
            none,
        ),
        (
            "a variant of an imported enum written bare",
            "use std::calendar::{Weekday};\n\nfn main() {\n    let d = Monday;\n    d.$0\n}\n".into(),
            &["number_from_monday"],
            false,
            none,
        ),
    ];
    for (what, buffer, has, whole, lacks) in &rows {
        let (src, at) = cursor(buffer);
        let items = complete(None, &src, at);
        let labels: Vec<&str> = items.iter().map(|i| i.label).collect();
        match whole {
            true => assert_eq!(&labels, has, "{what}"),
            false => assert!(has.iter().all(|l| labels.contains(l)), "{what}: {labels:?}"),
        }
        for l in *lacks {
            assert!(!labels.contains(l), "{what}: `{l}` in {labels:?}");
        }
    }
    // The members of the module declaring a type come before those other modules add.
    let (src, at) = cursor(
        "use std::string::{String};\n\nfn main() {\n    let s = String::new();\n    s.$0\n}\n",
    );
    let labels: Vec<&str> = complete(None, &src, at).iter().map(|i| i.label).collect();
    let at = |l: &str| {
        labels
            .iter()
            .position(|x| *x == l)
            .unwrap_or_else(|| panic!("{l}: {labels:?}"))
    };
    assert!(at("push_str") < at("encode"), "{labels:?}");
    // A declaration's detail is its text on one line, without its comments.
    let (src, at) = cursor(&conn("    Conn::new().$0"));
    let items = complete(None, &src, at);
    let send = items.iter().find(|i| i.label == "send").expect("send");
    assert_eq!(send.detail, "fn send(&self) -> Int");
    let id = items.iter().find(|i| i.label == "id").expect("id");
    assert_eq!(id.detail, "fn id(&self) -> Int");
}

/// A local the check typed with the buffer's type parameter (`let w = v;`, `v: Buf<T>`) has
/// `Buf<T>`'s members, never those of an impl for `Buf<u8>`: the check's `T` is the parameter
/// in scope, which matches no concrete type.
#[test]
fn completion_reads_a_checked_type_parameter_as_the_one_in_scope() {
    use lsp::completion::{Checked, complete};
    let src = "\
use std::buf::{Buf};

fn f<T>(v: Buf<T>) -> Int with Free {
    let w = v;
    w.len().wrap::<Int>()
}

fn main() -> Int with Alloc {
    let b: Buf<Int> = Buf::new();
    f(b)
}
";
    let an = Analysis::load("checked_param.weir", src, &FsLoader, Default::default());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (buf, at) = cursor(&src.replace("w.len()", "w.$0"));
    let labels: Vec<&str> = (complete(Some(&checked), &buf, at).iter())
        .map(|i| i.label)
        .collect();
    assert!(labels.contains(&"push"), "{labels:?}");
    assert!(!labels.contains(&"as_bytes"), "{labels:?}");
}

/// A string or byte-string literal starts a chain as a local bound to it does (`b"hi".` as
/// `let b = b"hi"; b.`), and a `.` inside a literal or a comment completes nothing.
#[test]
fn completion_after_a_literal_is_its_type() {
    use lsp::completion::complete;
    let labels = |buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        (complete(None, &src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    let in_main = |body: &str| format!("fn f() {{\n    {body}\n}}\n");
    for (lit, bound) in [
        ("b\"hello\".$0", "let b = b\"hello\";\n    b.$0"),
        (
            "b\"hello\".trim().$0",
            "let b = b\"hello\";\n    b.trim().$0",
        ),
        ("\"hi\".$0", "let s = \"hi\";\n    s.$0"),
    ] {
        let got = labels(&in_main(lit));
        assert!(!got.is_empty(), "{lit}");
        assert_eq!(got, labels(&in_main(bound)), "{lit}");
    }
    for quiet in ["let s = \"a.$0b\";", "let b = b\"a.$0\";", "// b\"a\".$0"] {
        assert_eq!(labels(&in_main(quiet)), Vec::<String>::new(), "{quiet}");
    }
}

/// A method of `impl Tr for T` in another module is the buffer's to call when `Tr` is `pub`,
/// whatever the method's own `pub` (as `weir check` accepts `x.m()` there).
#[test]
fn completion_offers_a_public_traits_methods_from_another_module() {
    use lsp::completion::{Checked, complete};
    let dir = Scratch::new("lsp-trait-impl-vis");
    let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).expect(path);
    write("weir.pkg", "package demo\n");
    write(
        "kinds.weir",
        "\
pub trait Tr {
    fn m(&self) -> Int;
}

pub struct Item {
    pub id: Int,
}

impl Tr for Item {
    fn m(&self) -> Int {
        self.id
    }
}
",
    );
    let main =
        "use kinds::{Item};\n\nfn main() -> Int {\n    let x = Item { id: 1 };\n    x.m()\n}\n";
    let main_path = dir.join("main.weir");
    write("main.weir", main);
    let opts = weir::surface::LoadOptions {
        headers: true,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    };
    let an = Analysis::load(main_path.to_str().expect("a path"), main, &FsLoader, opts);
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (src, at) = cursor(&main.replace("x.m()", "x.$0"));
    let labels: Vec<&str> = (complete(Some(&checked), &src, at).iter())
        .map(|i| i.label)
        .collect();
    assert_eq!(labels, ["id", "m"]);
}

/// An `impl Tr for T` whose trait does not resolve, or names a struct, gives `T` no method, as
/// the check refuses a call of one (`unknown method`), whatever the method's own `pub`.
#[test]
fn completion_offers_no_method_of_an_impl_of_an_unknown_trait() {
    use lsp::completion::complete;
    let src = "\
struct Item {
    id: Int,
}

impl Nope for Item {
    pub fn a(&self) -> Int {
        self.id
    }
}

fn f(x: Item) {
    x.$0
}
";
    for src in [
        src.to_string(),
        src.replace("impl Nope", "struct Nope {}\n\nimpl Nope"),
    ] {
        let (buf, at) = cursor(&src);
        let labels: Vec<&str> = (complete(None, &buf, at).iter()).map(|i| i.label).collect();
        assert_eq!(labels, ["id"], "{src}");
    }
}

/// A local the check typed `&T`, `T` a type whose name begins with `mut` (`&mutt`), is a shared
/// borrow of `T` and has `T`'s members: `mut` is the borrow's only as a whole word. The
/// initializer is an `if`, which only the check types.
#[test]
fn completion_reads_a_checked_borrow_of_a_type_named_mut_something() {
    use lsp::completion::{Checked, complete};
    let src = "\
struct mutt {
    x: Int,
}

fn f(m: &mutt, c: Bool) -> Int {
    let a = if c { m } else { m };
    a.x
}

fn main() {}
";
    let an = Analysis::load("mutt.weir", src, &FsLoader, Default::default());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (buf, at) = cursor(&src.replace("a.x", "a.$0"));
    let labels: Vec<&str> = (complete(Some(&checked), &buf, at).iter())
        .map(|i| i.label)
        .collect();
    assert_eq!(labels, ["x"]);
}

/// Derived trait impls (`impl Tr for T = H;`) and provided trait methods (both user-defined and
/// std's `Iterator` / `LendMut`) show up on values and type paths and type-check across chains.
#[test]
fn completion_offers_derived_and_provided_trait_methods() {
    use lsp::completion::complete;
    let labels = |buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        complete(None, &src, at)
            .into_iter()
            .map(|i| i.label.to_string())
            .collect()
    };

    // Derived impls on a user struct (`Eq`, `Clone`) and chaining through `.clone()`.
    let derived = "\
use std::clone::{Clone, CopyClone};
use std::cmp::{DeriveEq, Eq};

struct Point: copy {
    x: Int,
    y: Int,
}

impl Eq for Point = DeriveEq;
impl Clone for Point = CopyClone;

fn f(p: Point) {
    p.$0
}
";
    assert_eq!(labels(derived), vec!["x", "y", "eq", "clone"]);
    assert_eq!(
        labels(&derived.replace("p.$0", "p.clone().$0")),
        vec!["x", "y", "eq", "clone"]
    );

    // Derived impls in std modules (including qualified `impl debug::Debug for Level = DeriveDebug;`)
    // and on built-in scalars (`impl Clone for Int = CopyClone;`).
    let std_derived = "\
use std::log::{Level};

fn f(l: Level) {
    l.$0
}
";
    let lvl = labels(std_derived);
    for m in ["as_str", "eq", "cmp", "debug"] {
        assert!(lvl.iter().any(|l| l == m), "missing `{m}` in {lvl:?}");
    }
    let int_labels = labels("fn f(n: Int) {\n    n.$0\n}\n");
    assert!(
        int_labels.iter().any(|l| l == "clone"),
        "missing `clone` in {int_labels:?}"
    );

    // Derived impl with a receiver-less method (`std::codec::Decode::decode` for `std::error::ErrorKind`).
    let decode_path = "\
use std::error::{ErrorKind};

fn f() {
    ErrorKind::$0
}
";
    let ek = labels(decode_path);
    assert!(
        ek.iter().any(|l| l == "decode"),
        "missing `decode` in {ek:?}"
    );

    // Provided methods (with and without receiver), default associated consts, and chaining
    // through a static provided method (`Gauge::unit().`).
    let provided = "\
trait Metric {
    const SCALE: Int = 10;
    fn raw(&self) -> Int;
    fn scaled(&self) -> Int {
        self.raw()
    }
    fn zero() -> Self;
    fn unit() -> Self {
        Self::zero()
    }
}

struct Gauge {
    v: Int,
}

impl Metric for Gauge {
    fn raw(&self) -> Int {
        self.v
    }
    fn zero() -> Self {
        Gauge { v: 0 }
    }
}

fn f(g: Gauge) {
    g.$0
}
";
    assert_eq!(labels(provided), vec!["v", "raw", "scaled"]);
    assert_eq!(
        labels(&provided.replace("g.$0", "Gauge::$0")),
        vec!["zero", "unit", "SCALE"]
    );
    assert_eq!(
        labels(&provided.replace("g.$0", "Gauge::unit().$0")),
        vec!["v", "raw", "scaled"]
    );
    // `Self::` inside the trait is its implementor: the trait's own associated items.
    assert_eq!(
        labels(&(provided.replace("g.$0", "g.raw()")).replace("Self::zero()", "Self::$0")),
        vec!["zero", "unit", "SCALE"]
    );

    // A named generic impl (`impl H<T> Tr for T`) is a template, not an impl for a struct `T`.
    let named_template = "\
trait Ping {
    fn ping(&self) -> Int;
}

impl AutoPing<T> Ping for T {
    fn ping(&self) -> Int {
        0
    }
}

struct T {
    a: Int,
}

fn f(x: T) {
    x.$0
}
";
    assert_eq!(labels(named_template), vec!["a"]);

    // `std::iter::Iterator` provided adapters and consumers, including chaining `.map(...)` and
    // `.collect()` into `Buf`.
    let iter_chain = "\
use std::buf::{Buf};

fn f(v: Buf<Int>) {
    v.iter().$0
}
";
    let it = labels(iter_chain);
    for m in [
        "next",
        "next_back",
        "len",
        "map",
        "filter",
        "copied",
        "fold",
        "collect",
        "sum",
        "rev",
    ] {
        assert!(it.iter().any(|l| l == m), "missing `{m}` in {it:?}");
    }
    let mapped = labels(&iter_chain.replace("v.iter().$0", "v.iter().map(|x| x).$0"));
    for m in ["next", "filter", "collect", "sum"] {
        assert!(mapped.iter().any(|l| l == m), "missing `{m}` in {mapped:?}");
    }
    let collected = labels(&iter_chain.replace("v.iter().$0", "v.iter().collect().$0"));
    for m in ["push", "pop", "iter"] {
        assert!(
            collected.iter().any(|l| l == m),
            "missing `{m}` in {collected:?}"
        );
    }

    // A private trait of another module (`std::bytes::Width` for `f64`) does not leak.
    let f64_path = labels("fn f() {\n    f64::$0\n}\n");
    assert!(
        !f64_path.iter().any(|l| l == "format"),
        "private trait method `format` leaked into {f64_path:?}"
    );

    // Across modules: a private trait in another module does not leak required or provided
    // methods, while a derived impl naming its trait through a module alias (`use std::debug as
    // dbg;`) does resolve.
    let dir = Scratch::new("lsp-trait-vis-alias");
    let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).expect(path);
    write("weir.pkg", "package demo\n");
    write(
        "kinds.weir",
        "\
use std::debug as dbg;
use std::debug::{DeriveDebug};

trait Hidden {
    fn secret(&self) -> Int;
    fn sneaky(&self) -> Int {
        self.secret()
    }
}

pub struct Item {
    pub id: Int,
}

impl Hidden for Item {
    fn secret(&self) -> Int {
        self.id
    }
}

impl dbg::Debug for Item = DeriveDebug;
",
    );
    let main =
        "use kinds::{Item};\n\nfn main() -> Int {\n    let x = Item { id: 1 };\n    x.id\n}\n";
    let main_path = dir.join("main.weir");
    write("main.weir", main);
    let opts = weir::surface::LoadOptions {
        headers: true,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    };
    let an = Analysis::load(main_path.to_str().expect("a path"), main, &FsLoader, opts);
    let checked = lsp::completion::Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (src, at) = cursor(&main.replace("x.id", "x.$0"));
    let item_labels: Vec<String> = complete(Some(&checked), &src, at)
        .into_iter()
        .map(|i| i.label.to_string())
        .collect();
    assert_eq!(item_labels, vec!["id", "debug"]);
}

/// Completion recognizes bracket types (`&[u8]`, `[u8; N]`, `&[T]`, `[T; N]`), borrowed-view
/// trait impls (`impl Eq for &[u8]`, `impl Debug for &[T]`), specialized impls (`Buf<u8>` vs
/// `Buf<Int>`, `Option<&T>` vs `Option<Int>`), `Rc`/`Arc` auto-deref, checked types with generic
/// arguments, and mid-edit CST expressions (`b"…"`, `&e`, `*e`, `[a, b]`, `v[i]`, `&v[lo..hi]`,
/// `a..b`).
#[test]
fn completion_recognizes_views_arrays_smart_pointers_and_specialized_impls() {
    use lsp::completion::{Checked, complete};
    let labels = |checked: Option<&Checked<'_>>, buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        complete(checked, &src, at)
            .into_iter()
            .map(|i| i.label.to_string())
            .collect()
    };
    let has = |got: &[String], want: &[&str], ctx: &str| {
        for m in want {
            assert!(
                got.iter().any(|l| l == m),
                "{ctx}: missing `{m}` in {got:?}"
            );
        }
    };
    let lacks = |got: &[String], bad: &[&str], ctx: &str| {
        for m in bad {
            assert!(
                !got.iter().any(|l| l == m),
                "{ctx}: unexpected `{m}` in {got:?}"
            );
        }
    };

    // `&[u8]` gets `impl [u8]` and `&[u8]` trait impls (`Eq`, `Ord`, `Hash`, `Display`, `Debug`, `Encode`).
    let byte_view = labels(None, "fn f(b: &[u8]) {\n    b.$0\n}\n");
    has(
        &byte_view,
        &[
            "len",
            "get",
            "set",
            "copy_from_slice",
            "eq",
            "cmp",
            "hash",
            "debug",
            "fmt",
            "encode",
        ],
        "&[u8]",
    );

    // `[u8; N]` gets `impl [u8]`, but NOT `&[u8]`-only trait impls (`Eq`, `Ord`, `Display`, `Encode`).
    let byte_arr = labels(None, "fn f(a: [u8; 4]) {\n    a.$0\n}\n");
    has(
        &byte_arr,
        &["len", "get", "set", "copy_from_slice"],
        "[u8; 4]",
    );
    lacks(&byte_arr, &["eq", "cmp", "fmt", "encode"], "[u8; 4]");

    let byte_repeat = labels(None, "fn f() {\n    let a = [0u8; 4];\n    a.$0\n}\n");
    has(&byte_repeat, &["len", "get", "set"], "[0u8; 4]");
    lacks(&byte_repeat, &["eq", "cmp"], "[0u8; 4]");

    // `&[T]` and `&[T]` match `impl<T: Debug> Debug for &[T]`.
    has(
        &labels(None, "fn f(s: &[Int]) {\n    s.$0\n}\n"),
        &["debug"],
        "&[Int]",
    );
    has(
        &labels(None, "fn f(s: &[Int]) {\n    s.$0\n}\n"),
        &["debug"],
        "&[Int]",
    );

    // Specialized impls: `Buf<u8>` vs `Buf<Int>` vs `Buf<u32>`.
    let buf_u8 = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<u8>) {\n    v.$0\n}\n",
    );
    has(
        &buf_u8,
        &["push", "as_bytes", "as_bytes_mut", "extend_from_slice"],
        "Buf<u8>",
    );
    lacks(&buf_u8, &["extend_bits"], "Buf<u8>");

    let buf_int = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    v.$0\n}\n",
    );
    has(&buf_int, &["push", "pop", "extend_from_slice"], "Buf<Int>");
    lacks(
        &buf_int,
        &["as_bytes", "as_bytes_mut", "extend_bits"],
        "Buf<Int>",
    );

    let buf_u32 = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<u32>) {\n    v.$0\n}\n",
    );
    has(&buf_u32, &["push", "extend_bits"], "Buf<u32>");
    lacks(&buf_u32, &["as_bytes"], "Buf<u32>");

    // Unchecked `Buf::from_slice(&[1, 2, 3])` binds `T = Int` through array unsizing.
    let from_slice = labels(
        None,
        "use std::buf::{Buf};\nfn f() {\n    let v = Buf::from_slice(&[1, 2, 3]);\n    v.$0\n}\n",
    );
    has(
        &from_slice,
        &["push", "pop"],
        "unchecked Buf::from_slice(&[1, 2, 3])",
    );
    lacks(
        &from_slice,
        &["as_bytes", "extend_bits"],
        "unchecked Buf::from_slice(&[1, 2, 3])",
    );

    // Generic `&[T]` instantiated with `u8` is the byte view `&[u8]`.
    let generic_u8_slice = labels(
        None,
        "fn view<T>(x: T) -> &[T] {\n    todo\n}\nfn f() {\n    view(1u8).$0\n}\n",
    );
    has(
        &generic_u8_slice,
        &["debug", "put_str", "align_offset", "iter", "contains"],
        "view(1u8)",
    );

    // Specialized `Option` impls: `Option<Int>` vs `Option<&Int>` vs `Option<Option<Int>>`.
    let opt_int = labels(None, "fn f(o: Option<Int>) {\n    o.$0\n}\n");
    has(&opt_int, &["is_some", "unwrap"], "Option<Int>");
    lacks(&opt_int, &["flatten", "copied"], "Option<Int>");

    let opt_ref = labels(None, "fn f(o: Option<&Int>) {\n    o.$0\n}\n");
    has(&opt_ref, &["is_some", "copied"], "Option<&Int>");
    lacks(&opt_ref, &["flatten"], "Option<&Int>");

    let opt_opt = labels(None, "fn f(o: Option<Option<Int>>) {\n    o.$0\n}\n");
    has(&opt_opt, &["is_some", "flatten"], "Option<Option<Int>>");
    lacks(&opt_opt, &["copied"], "Option<Option<Int>>");

    // `Rc<T>` and `Arc<T>` auto-deref, plus `&e` and `*e`.
    let ptrs = "\
struct Point { x: Int, y: Int }
impl Point { fn norm(&self) -> Int { self.x } }
fn f(r: Rc<Point>, a: Arc<Point>, p: Point) {
    r.$0
}
";
    assert_eq!(labels(None, ptrs), vec!["x", "y", "norm"]);
    assert_eq!(
        labels(None, &ptrs.replace("r.$0", "a.$0")),
        vec!["x", "y", "norm"]
    );
    assert_eq!(
        labels(None, &ptrs.replace("r.$0", "(*r).$0")),
        vec!["x", "y", "norm"]
    );
    assert_eq!(
        labels(None, &ptrs.replace("r.$0", "let q = &p;\n    q.$0")),
        vec!["x", "y", "norm"]
    );
    assert_eq!(
        labels(
            None,
            &ptrs.replace("r.$0", "let q = &p;\n    let v = *q;\n    v.$0")
        ),
        vec!["x", "y", "norm"]
    );

    // Mid-edit expressions: `b"…"`, `s.as_bytes()`, `[Point { … }]`, `v[0]`, `b[0]`, `&b[1..3]`, `&v[1..3]`, `0..10`.
    let byte_lit = labels(None, "fn f() {\n    let b = b\"hello\";\n    b.$0\n}\n");
    has(&byte_lit, &["len", "get", "eq", "cmp"], "b\"hello\"");

    let str_bytes = labels(None, "fn f(s: Str) {\n    s.as_bytes().$0\n}\n");
    has(&str_bytes, &["len", "get", "eq", "cmp"], "s.as_bytes()");

    let arr_elem = labels(
        None,
        "struct Pt { x: Int }\nfn f() {\n    let a = [Pt { x: 1 }];\n    a[0].$0\n}\n",
    );
    assert_eq!(arr_elem, vec!["x"]);

    let buf_elem = labels(
        None,
        "use std::buf::{Buf};\nstruct Pt { x: Int }\nfn f(v: Buf<Pt>) {\n    v[0].$0\n}\n",
    );
    assert_eq!(buf_elem, vec!["x"]);

    let byte_elem = labels(None, "fn f(b: &[u8]) {\n    b[0].$0\n}\n");
    has(&byte_elem, &["count_ones", "leading_zeros"], "b[0]");

    let byte_sub = labels(
        None,
        "fn f(b: [u8; 8]) {\n    let s = &b[1..3];\n    s.$0\n}\n",
    );
    has(&byte_sub, &["len", "eq", "cmp"], "&b[1..3]");

    let buf_sub = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    let s = &v[1..3];\n    s.$0\n}\n",
    );
    has(&buf_sub, &["debug"], "&v[1..3]");

    let range = labels(None, "fn f() {\n    (0..10).$0\n}\n");
    has(&range, &["start", "end", "iter", "debug"], "(0..10).");
    let range_iter = labels(None, "fn f() {\n    (0..=10).iter().$0\n}\n");
    has(
        &range_iter,
        &["next", "map", "filter", "sum", "collect"],
        "(0..=10).iter().",
    );

    // Checked analysis preserves `&[u8]`, `Buf<u8>` vs `Buf<Int>`, and `Rc<Point>` types.
    let checked_src = "\
use std::buf::{Buf};

struct Point: copy { x: Int }
impl Point { fn norm(&self) -> Int { self.x } }

fn main() -> Int with Alloc, Panic {
    let b = b\"hi\";
    let vu = b.to_buf();
    let vi = Buf::from_slice(&[1]);
    let r = rc(Point { x: 1 });
    let a = b.len();
    let c = vu.len();
    let d = vi.len();
    r.norm() + (a + c + d).wrap::<Int>()
}
";
    let an = Analysis::load(
        "checked_views.weir",
        checked_src,
        &FsLoader,
        Default::default(),
    );
    assert!(
        an.report().is_ok(),
        "checked_src must elaborate and check: {:?}",
        an.program().err()
    );
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let checked_b = labels(
        Some(&checked),
        &checked_src.replace("let a = b.len();", "let a = b.$0"),
    );
    has(&checked_b, &["len", "get", "eq", "cmp"], "checked &[u8]");

    let checked_vu = labels(
        Some(&checked),
        &checked_src.replace("let c = vu.len();", "let c = vu.$0"),
    );
    has(&checked_vu, &["push", "as_bytes"], "checked Buf<u8>");
    lacks(&checked_vu, &["extend_bits"], "checked Buf<u8>");

    let checked_vi = labels(
        Some(&checked),
        &checked_src.replace("let d = vi.len();", "let d = vi.$0"),
    );
    has(&checked_vi, &["push", "pop"], "checked Buf<Int>");
    lacks(
        &checked_vi,
        &["as_bytes", "extend_bits"],
        "checked Buf<Int>",
    );

    let checked_r = labels(Some(&checked), &checked_src.replace("r.norm()", "r.$0"));
    assert_eq!(checked_r, vec!["x", "norm"]);
}

/// Routed std methods (`std::slice`, `std::bytes`, `std::iter`) and compiler-wired view methods
/// (`len`, `as_slice`, `as_mut_slice`) appear on `[T]`, `Buf<T>`, `[T; N]`, `&[u8]`,
/// `[u8; N]`, and `Iterator`s, respect exclusions (`index`, `range`, `*_checked`),
/// narrow `concat`/`join` to `Buf` elements, and type-check across method chains.
#[test]
fn completion_offers_routed_slice_bytes_array_and_iter_methods() {
    use lsp::completion::{Checked, Kind, complete};
    let items_of = |checked: Option<&Checked<'_>>, buf: &str| {
        let (src, at) = cursor(buf);
        complete(checked, &src, at)
            .into_iter()
            .map(|i| (i.label.to_string(), i.kind))
            .collect::<Vec<_>>()
    };
    let labels = |checked: Option<&Checked<'_>>, buf: &str| -> Vec<String> {
        items_of(checked, buf).into_iter().map(|(l, _)| l).collect()
    };
    let has = |got: &[String], want: &[&str], ctx: &str| {
        for m in want {
            assert!(
                got.iter().any(|l| l == m),
                "{ctx}: missing `{m}` in {got:?}"
            );
        }
    };
    let lacks = |got: &[String], bad: &[&str], ctx: &str| {
        for m in bad {
            assert!(
                !got.iter().any(|l| l == m),
                "{ctx}: unexpected `{m}` in {got:?}"
            );
        }
    };

    // Both a written and an inferred slice offer generic methods but not byte methods.
    for (ctx, buf) in [
        ("&[Int]", "fn f(s: &[Int]) {\n    s.$0\n}\n"),
        (
            "array view",
            "fn f(a: [Int; 3]) {\n    a.as_slice().$0\n}\n",
        ),
    ] {
        let got = items_of(None, buf);
        let names: Vec<String> = got.iter().map(|(l, _)| l.clone()).collect();
        has(
            &names,
            &[
                "len",
                "iter",
                "iter_mut",
                "first",
                "last",
                "split_at",
                "sort",
                "sort_by",
                "chunks",
                "windows",
                "contains",
                "binary_search",
                "reverse",
                "rotate_left",
                "fill",
                "copy_from_slice",
                "get",
                "get_mut",
                "debug",
            ],
            ctx,
        );
        lacks(
            &names,
            &[
                "index",
                "index_ref",
                "index_mut",
                "replace_at",
                "range",
                "range_mut",
                "chunks_checked",
                "split_at_checked",
                "concat",
                "join",
                "lines",
                "trim",
                "parse_int",
            ],
            ctx,
        );
        // Routed functions are presented as `Kind::Method`.
        assert!(
            got.iter().any(|(l, k)| l == "sort" && *k == Kind::Method),
            "{ctx}: `sort` should have Kind::Method"
        );
    }

    // `&[Buf<Int>]` includes `concat` and `join`.
    let nested_slice = labels(
        None,
        "use std::buf::{Buf};\nfn f(s: &[Buf<Int>]) {\n    s.$0\n}\n",
    );
    has(&nested_slice, &["concat", "join", "sort"], "&[Buf<Int>]");

    // `&[u8]` gets both `std::slice` and `std::bytes` routed methods.
    let u8_slice = labels(None, "fn f(s: &[u8]) {\n    s.$0\n}\n");
    has(
        &u8_slice,
        &[
            "len",
            "sort",
            "chunks",
            "contains",
            "find",
            "trim",
            "lines",
            "parse_int",
            "to_buf",
        ],
        "&[u8]",
    );
    lacks(&u8_slice, &["range", "index", "digit_pair_byte"], "&[u8]");

    // `Buf<Int>` inherits `std::slice` routed methods (`sort`, `chunks`, `windows`, `split_at`,
    // `iter_mut`, etc.) but not `std::bytes` or `concat`/`join`.
    let buf_int = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    v.$0\n}\n",
    );
    has(
        &buf_int,
        &[
            "push",
            "pop",
            "sort",
            "sort_by",
            "sort_unstable",
            "chunks",
            "chunks_exact",
            "windows",
            "split_at",
            "split_first",
            "iter_mut",
            "copy_within",
            "partition_point",
            "select_nth_unstable",
        ],
        "Buf<Int>",
    );
    lacks(
        &buf_int,
        &[
            "copy_from_slice",
            "lines",
            "trim",
            "parse_int",
            "concat",
            "join",
            "chunks_checked",
        ],
        "Buf<Int>",
    );

    // `Buf<u8>` gets `Buf` methods + `std::slice` + `std::bytes`.
    let buf_u8 = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<u8>) {\n    v.$0\n}\n",
    );
    has(
        &buf_u8,
        &[
            "push",
            "as_bytes",
            "sort",
            "chunks",
            "contains",
            "find",
            "trim",
            "lines",
            "parse_int",
        ],
        "Buf<u8>",
    );
    lacks(&buf_u8, &["range", "digit_pair_byte", "put_int"], "Buf<u8>");

    // Routed methods are dot-methods only, never `T::` associated functions.
    let buf_path = labels(None, "use std::buf::{Buf};\nfn f() {\n    Buf::$0\n}\n");
    lacks(&buf_path, &["sort", "chunks", "windows"], "Buf::");
    let slice_path = labels(None, "fn f() {\n    Slice::$0\n}\n");
    lacks(&slice_path, &["len", "sort", "chunks"], "Slice::");

    // `[T; N]` gets `len`, `as_slice`, `as_mut_slice` + `std::slice` routed methods.
    let arr_int = labels(None, "fn f(a: [Int; 4]) {\n    a.$0\n}\n");
    has(
        &arr_int,
        &[
            "len",
            "as_slice",
            "as_mut_slice",
            "iter",
            "iter_mut",
            "sort",
            "chunks",
            "first",
            "copy_from_slice",
        ],
        "[Int; 4]",
    );
    lacks(&arr_int, &["index", "range", "lines", "trim"], "[Int; 4]");

    // Literal and array get slice methods and byte operations through the same receiver.
    let bytes_view = labels(None, "fn f() {\n    b\"abc\".$0\n}\n");
    has(
        &bytes_view,
        &[
            "len",
            "get",
            "get_mut",
            "contains",
            "sort",
            "iter",
            "find",
            "find_byte",
            "trim",
            "lines",
            "split",
            "starts_with",
            "parse_int",
            "to_buf",
            "eq",
            "cmp",
        ],
        "&[u8]",
    );
    lacks(
        &bytes_view,
        &["range", "digit_pair_byte", "decimal_tail", "put_int"],
        "&[u8]",
    );

    let bytes_arr = labels(None, "fn f(a: [u8; 4]) {\n    a.$0\n}\n");
    has(
        &bytes_arr,
        &[
            "len",
            "get",
            "find",
            "trim",
            "lines",
            "parse_int",
            "contains",
            "iter",
            "as_slice",
            "sort",
        ],
        "[u8; 4]",
    );
    lacks(&bytes_arr, &["range", "eq", "index"], "[u8; 4]");

    // `Iterator`s get `std::iter` routed methods (`rposition`, `unzip`, `try_collect`).
    let it = labels(
        None,
        "use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    v.iter().$0\n}\n",
    );
    has(&it, &["rposition", "unzip", "try_collect"], "BufIter");
    lacks(&it, &["range", "range_inclusive"], "BufIter");

    // Chaining through routed and view methods mid-edit.
    let chain = "\
use std::buf::{Buf};
struct Pt { x: Int }
fn f(s: &[Pt], a: [Pt; 2], v: Buf<Pt>, b: &[u8], nested: &[Buf<Int>]) {
    s.first()?.$0
}
";
    assert_eq!(labels(None, chain), vec!["x"]);
    assert_eq!(
        labels(
            None,
            &chain.replace("s.first()?.$0", "a.as_slice().first()?.$0")
        ),
        vec!["x"]
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "s.iter().$0")),
        &[
            "next",
            "map",
            "collect",
            "rposition",
            "unzip",
            "try_collect",
        ],
        "s.iter().",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "s.iter_mut().$0")),
        &["next", "filter", "take", "map", "for_each"],
        "s.iter_mut().",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "v.chunks(2).$0")),
        &["next", "map", "collect"],
        "v.chunks(2).",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "a.iter().$0")),
        &["next", "map", "collect"],
        "a.iter().",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "b.lines().$0")),
        &[
            "next",
            "filter",
            "take",
            "map",
            "for_each",
            "enumerate",
            "zip",
            "collect",
        ],
        "b.lines().",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "b.to_buf().$0")),
        &["push", "as_bytes", "sort", "trim"],
        "b.to_buf().",
    );
    has(
        &labels(None, &chain.replace("s.first()?.$0", "b.trim().$0")),
        &["len", "find", "lines", "eq"],
        "b.trim().",
    );
    let concat = labels(None, &chain.replace("s.first()?.$0", "nested.concat().$0"));
    has(&concat, &["push", "sort"], "nested.concat().");
    lacks(&concat, &["as_bytes"], "nested.concat().");

    // Checked analysis on `&[Int]` and `Buf<Int>`.
    let checked_src = "\
use std::buf::{Buf};

fn take(s: &[Int]) -> usize {
    s.len()
}

fn main() -> usize with Alloc, Panic {
    let v = Buf::from_slice(&[3, 1, 2]);
    let s = &v[..];
    take(s)
}
";
    let an = Analysis::load(
        "checked_slice.weir",
        checked_src,
        &FsLoader,
        Default::default(),
    );
    assert!(
        an.report().is_ok(),
        "checked_slice must check: {:?}",
        an.program().err()
    );
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let checked_s = labels(Some(&checked), &checked_src.replace("take(s)", "s.$0"));
    has(
        &checked_s,
        &["len", "iter", "sort", "chunks", "windows", "first"],
        "checked &[Int]",
    );
    lacks(&checked_s, &["index", "range", "lines"], "checked &[Int]");
    let checked_v = labels(Some(&checked), &checked_src.replace("take(s)", "v.$0"));
    has(
        &checked_v,
        &["push", "sort", "chunks", "windows", "split_at", "iter_mut"],
        "checked Buf<Int>",
    );
}

/// The six methods the lowering takes before any routed function (`len`, `iter`, `iter_mut`,
/// `as_slice`, `as_mut_slice`, `copy_from_slice`, each with its own receiver rule) are offered
/// on each kind of receiver exactly where `weir check` accepts the call on a receiver of that
/// kind that can be written through: a `Buf` has no `copy_from_slice` (its range has).
/// `v.len()` on a `Buf` types as `usize`. Each one's detail is its signature, taking `&mut self`
/// exactly where it writes through the receiver.
#[test]
fn completion_offers_a_view_method_where_the_check_accepts_it() {
    use lsp::completion::complete;
    let labels = |buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        (complete(None, &src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    let names = [
        "copy_from_slice",
        "len",
        "iter",
        "iter_mut",
        "as_slice",
        "as_mut_slice",
    ];
    let accepted: [(&str, &[&str]); 5] = [
        ("Buf<Int>", &names[1..]),
        ("&[Int]", &["copy_from_slice", "len", "iter", "iter_mut"]),
        ("[Int; 4]", &names),
        ("&[u8]", &["copy_from_slice", "len", "iter", "iter_mut"]),
        ("[u8; 4]", &names),
    ];
    for (ty, want) in accepted {
        let got = labels(&format!(
            "use std::buf::{{Buf}};\nfn f(x: {ty}) {{\n    x.$0\n}}\n"
        ));
        let offered: Vec<&str> = (names.iter().copied())
            .filter(|m| got.iter().any(|l| l == m))
            .collect();
        assert_eq!(offered, want, "{ty}: {got:?}");
    }
    let (src, at) = cursor("fn f(x: [Int; 4]) {\n    x.$0\n}\n");
    let items = complete(None, &src, at);
    for name in names {
        let item = (items.iter()).find(|i| i.label == name).expect(name);
        let writes = matches!(name, "iter_mut" | "as_mut_slice" | "copy_from_slice");
        let recv = if writes { "(&mut self" } else { "(&self)" };
        assert!(
            item.detail.starts_with(&format!("fn {name}{recv}")),
            "{name}: {}",
            item.detail
        );
    }
    let ranged = labels("use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    v[..].$0\n}\n");
    assert!(ranged.iter().any(|l| l == "copy_from_slice"), "{ranged:?}");
    let usize_members = labels("fn f(n: usize) {\n    n.$0\n}\n");
    assert!(!usize_members.is_empty());
    assert_eq!(
        labels("use std::buf::{Buf};\nfn f(v: Buf<Int>) {\n    v.len().$0\n}\n"),
        usize_members
    );
}

/// A trait's method reached through an `impl` of it reads the trait's type parameters as that
/// impl's arguments and `Self::Name` as its `type Name`: `Iterator::last` of a `BufIter<Pt>`
/// gives `Option<&Pt>`, a user trait's default the type its impl names.
#[test]
fn completion_reads_a_trait_method_through_the_impl_it_reaches() {
    use lsp::completion::complete;
    let labels = |buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        (complete(None, &src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    let iter = "use std::buf::{Buf};\nstruct Pt { x: Int }\nfn f(v: Buf<Pt>) {\n    v.iter().last()?.$0\n}\n";
    assert_eq!(labels(iter), ["x"]);
    let user = "\
struct Pt { x: Int }
struct W { p: Pt }
trait Boxed<T> {
    fn get(&self) -> T;
    fn inner(&self) -> Option<T> { Some(self.get()) }
}
impl Boxed<Pt> for W {
    fn get(&self) -> Pt { todo }
}
trait Out {
    type Item;
    fn one(&self) -> Self::Item;
    fn again(&self) -> Self::Item { self.one() }
}
impl Out for W {
    type Item = Pt;
    fn one(&self) -> Pt { todo }
}
fn f(w: W) {
    w.inner()?.$0
}
";
    assert_eq!(labels(user), ["x"]);
    assert_eq!(
        labels(&user.replace("w.inner()?.$0", "w.again().$0")),
        ["x"]
    );
}

/// A chain of locals each initialized by the one before is followed a bounded number of links:
/// a long one neither overflows the stack nor completes, a short one completes.
#[test]
fn completion_follows_a_bounded_chain_of_locals() {
    use lsp::completion::complete;
    let chain = |n: usize| {
        let mut src =
            String::from("struct P { x: Int }\n\nfn main() {\n    let a0 = P { x: 0 };\n");
        for i in 1..n {
            src.push_str(&format!("    let a{i} = a{};\n", i - 1));
        }
        src.push_str(&format!("    a{}.", n - 1));
        let at = src.len() as u32;
        src.push_str("\n}\n");
        let labels: Vec<String> = complete(None, &src, at)
            .iter()
            .map(|i| i.label.to_string())
            .collect();
        labels
    };
    assert_eq!(chain(10), ["x"]);
    assert!(chain(50_000).is_empty());
}

/// Completing a `pub` item of a std module the buffer does not import offers it with the `use`
/// that imports it: merged into the buffer's `use` of that module when that lists names, else a
/// `use` of its own on the line after the buffer's last one, else before its first item. An
/// item the buffer imports, by its name or an alias, is offered with no edit, and none where a
/// name is being declared.
#[test]
fn completion_imports_an_item_the_buffer_does_not() {
    use lsp::completion::complete;
    // The buffer once the client accepts `label`: the name written over its begun prefix, the
    // import's text inserted before it.
    let accept = |buffer: &str, label: &str| -> Option<String> {
        let (src, at) = cursor(buffer);
        let items = complete(None, &src, at);
        let item = items.iter().find(|i| i.label == label).expect(label);
        let import = item.import?;
        let begun = src[..at as usize]
            .bytes()
            .rev()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let mut out = src.clone();
        out.replace_range(at as usize - begun..at as usize, label);
        out.insert_str(import.at as usize, &import.text(label));
        Some(out)
    };
    let main = "fn main() {\n    let h = BinaryHeap\n}\n";
    let cases = [
        (
            "use std::cmp::{Ord};\n\nfn main() {\n    let h = BinaryH$0\n}\n",
            format!("use std::cmp::{{Ord}};\nuse std::heap::{{BinaryHeap}};\n\n{main}"),
        ),
        (
            "use std::heap::{HeapDrain};\n\nfn main() {\n    let h = binaryh$0\n}\n",
            format!("use std::heap::{{HeapDrain, BinaryHeap}};\n\n{main}"),
        ),
        (
            "use std::heap::{HeapDrain,};\n\nfn main() {\n    let h = BinaryH$0\n}\n",
            format!("use std::heap::{{HeapDrain, BinaryHeap,}};\n\n{main}"),
        ),
        (
            "use std::heap::{};\n\nfn main() {\n    let h = BinaryH$0\n}\n",
            format!("use std::heap::{{BinaryHeap}};\n\n{main}"),
        ),
        (
            "use std::cmp::{Ord}; // ordering\n\nfn main() {\n    let h = BinaryH$0\n}\n",
            format!("use std::cmp::{{Ord}}; // ordering\nuse std::heap::{{BinaryHeap}};\n\n{main}"),
        ),
        (
            "/// The entry.\nfn main() {\n    let h = BinaryH$0\n}\n",
            format!("use std::heap::{{BinaryHeap}};\n\n/// The entry.\n{main}"),
        ),
    ];
    for (buffer, accepted) in cases {
        assert_eq!(
            accept(buffer, "BinaryHeap").as_deref(),
            Some(&*accepted),
            "{buffer}"
        );
    }
    let imported = "use std::heap::{BinaryHeap};\n\nfn main() {\n    let h = BinaryH$0\n}\n";
    assert_eq!(accept(imported, "BinaryHeap"), None, "an imported item");
    let (src, at) = cursor("fn main() {\n    let h = $0\n}\n");
    let items = complete(None, &src, at);
    assert!(items.iter().all(|i| i.import.is_none()), "no name begun");
    for buffer in [
        "use std::heap::{BinaryHeap as BH};\n\nfn main() {\n    let h = BinaryH$0\n}\n",
        "fn BinaryH$0",
        "struct S {}\n\nfn BinaryH$0",
        "fn main() {\n    let BinaryH$0 = 1;\n}\n",
        "struct S { BinaryH$0 }\n",
    ] {
        let (src, at) = cursor(buffer);
        let items = complete(None, &src, at);
        let offered = items.iter().find(|i| i.import.is_some());
        assert!(offered.is_none(), "{buffer}: {offered:?}");
    }
}

/// Over the protocol, a buffer whose program never elaborated still completes `h.` to the
/// heap's methods, an item it does not import comes with its `use` as an additional edit, and
/// hovering `h` shows the type its initializer's declaration gives.
#[test]
fn completion_and_hover_read_declarations_over_the_protocol() {
    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    let uri = "file:///tmp/lsp-heap-unannotated.weir";
    let src = format!("{HEAP_HEAD}    let h = BinaryHeap::new();\n    h.\n    HeapDr\n}}\n");
    client.open(uri, &src);
    assert!(
        !publish_diags(&client.next_publish()).is_empty(),
        "it does not elaborate"
    );
    let items = completions(&mut client, uri, needle_pos(&src, "    h.", 0, 6));
    let labels: Vec<&str> = items.iter().map(|(l, ..)| l.as_str()).collect();
    assert_eq!(labels, HEAP_METHODS);

    let (line, character) = needle_pos(&src, "HeapDr", 0, 6);
    let res = client.request("textDocument/completion", doc_pos(uri, line, character));
    let drain = (result_arr(&res).iter())
        .find(|i| i.get("label").and_then(Json::as_str) == Some("HeapDrain"))
        .expect("HeapDrain");
    let edit = obj([
        (
            "range",
            obj([("start", lsp_pos(1, 26)), ("end", lsp_pos(1, 26))]),
        ),
        ("newText", text(", HeapDrain")),
    ]);
    assert_eq!(
        drain.get("additionalTextEdits"),
        Some(&Json::Arr(vec![edit]))
    );

    let (line, character) = needle_pos(&src, "let h", 0, 4);
    let hover = client.request("textDocument/hover", doc_pos(uri, line, character));
    assert_eq!(hover_value(&hover), "```weir\nh: BinaryHeap<_>\n```");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Hover on a local no check typed (the buffer does not elaborate) shows the type inference had
/// settled for it (surface.md §8 "Partial types"), else the type the declarations its
/// initializer reaches give: a literal's, a struct literal's (`Self` too), a variant's enum
/// (bare, qualified, the prelude's), a `const`'s, a function's result through a module path and
/// through an import, `?` on a nested generic `Result`, `Self::new()`, a callee's parameters as
/// `_`; nothing for a variant no enum of that name has.
#[test]
fn hover_types_a_local_by_its_declarations_over_the_protocol() {
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/lsp-hover-declared.weir";
    let src = r#"use std::debug::{debug_str};

const LIMIT: Int = 3;

enum Shape { Dot, Sq(Int) }

struct Fault { code: Int }

struct Pair<A, B> { a: A, b: B }

struct Conn { fd: Int }

impl Conn {
    fn new() -> Self {
        Conn { fd: 0 }
    }
    fn pair() -> Result<Pair<Int, Int>, Fault> {
        Ok(Pair { a: 1, b: 2 })
    }
    fn twin(&self) -> Conn {
        let me = Self { fd: self.fd };
        let you = Self::new();
        me
    }
}

fn first<T>(v: T) -> T {
    v
}

fn main() -> Result<Int, Fault> {
    let n = 5;
    let w = 5u8;
    let x = 1.5f32;
    let c = 'c';
    let s = "s";
    let b = true;
    let q = (7);
    let o = Some(3);
    let qo = Option::Some(3);
    let sq = Shape::Sq(2);
    let dot = Sq(2);
    let f = Fault { code: 1 };
    let lim = LIMIT;
    let class = std::ucd::perl_word();
    let shown = debug_str(b"x");
    let pr = Conn::pair()?;
    let fc = first(Conn::new());
    let un = first(nowhere());
    let bad = Fault::Sq(1);
    let nope = Shape::Circle(1);
    let pn = Option::Circle(1);
    Ok(0)
}
"#;
    client.open(uri, src);
    assert!(
        !publish_diags(&client.next_publish()).is_empty(),
        "it does not elaborate"
    );
    let mut hover = |name: &str| {
        let (line, character) = needle_pos(src, &format!("let {name} "), 0, 4);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        hover_value(&res).to_string()
    };
    let want = [
        ("n", "Int"),
        ("w", "u8"),
        ("x", "f32"),
        ("c", "char"),
        ("s", "Str"),
        ("b", "Bool"),
        ("q", "Int"),
        ("o", "Option<Int>"),
        ("qo", "Option<Int>"),
        ("sq", "Shape"),
        ("dot", "Shape"),
        ("f", "Fault"),
        ("lim", "Int"),
        ("class", "std::ucd::Class"),
        ("shown", "std::debug::DebugStr"),
        ("pr", "Pair<Int, Int>"),
        ("fc", "Conn"),
        ("me", "Conn"),
        ("you", "Conn"),
    ];
    let got: Vec<(&str, String)> = (want.iter())
        .map(|&(name, _)| (name, hover(name)))
        .collect();
    let want: Vec<(&str, String)> = (want.iter())
        .map(|&(name, ty)| (name, format!("```weir\n{name}: {ty}\n```")))
        .collect();
    assert_eq!(got, want);
    for name in ["un", "bad", "nope", "pn"] {
        let shown = hover(name);
        assert!(!shown.contains(&format!("{name}: ")), "{name}: {shown}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// With the analysis of the document's package, completion offers the `pub` items of the
/// package's other modules it does not import with the `use` a file of the package writes for
/// them (from the package's root, merged into a `use` of that module), and an item it imports
/// from a dependency as the item it is.
#[test]
fn completion_imports_from_the_documents_package() {
    use lsp::completion::{Checked, Kind, complete};
    let dir = Scratch::new("lsp-complete-package");
    for d in ["geometry", "shop/util"] {
        std::fs::create_dir_all(dir.join(d)).expect("mkdir");
    }
    let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).expect(path);
    write("geometry/weir.pkg", "package geometry\n");
    write(
        "geometry/area.weir",
        "pub fn square(side: Int) -> Int with Panic {\n    side * side\n}\n",
    );
    let iface = format!(
        "{}\npub fn square__geometry__area[Panic: Panic](side: Int) -> Int\n  bound Panic: Panic {{ panic: terminal }} any\n  scheduling point: Panic not quiet\n",
        weir::check::INTERFACE_HEADER
    );
    write("geometry/area.iface", &iface);
    write(
        "shop/weir.pkg",
        "package shop\ndep geo path ../geometry with { Panic }\n",
    );
    write(
        "shop/util/kinds.weir",
        "pub struct Pair { pub a: Int, pub b: Int }\n\npub struct Trio { pub x: Int, pub y: Int, pub z: Int }\n\npub struct Quad { pub w: Int }\n",
    );
    write(
        "shop/util/calc.weir",
        "use util::kinds::{Pair, Trio as T3};\nuse util::kinds::Quad;\n\npub fn twice(n: Int) -> Int with Panic {\n    n * 2\n}\n\npub fn half(n: Int) -> Int with Panic {\n    n / 2\n}\n\npub fn both(n: Int) -> Pair {\n    Pair { a: n, b: n }\n}\n\npub fn three(n: Int) -> T3 {\n    T3 { x: n, y: n, z: n }\n}\n\npub fn four(n: Int) -> Quad {\n    Quad { w: n }\n}\n",
    );
    let main = "use geo::area::{square};\nuse util::calc::{twice};\n\nfn main() -> Int with Panic {\n    square(twice(3))\n}\n";
    let path = dir.join("shop/main.weir");
    write("shop/main.weir", main);
    let opts = weir::surface::LoadOptions {
        headers: true,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    };
    let an = Analysis::load(path.to_str().expect("a path"), main, &FsLoader, opts);
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let edited = |prefix: &str| {
        main.replace(
            "square(twice(3))",
            &format!("square(twice(3)) + {prefix}$0"),
        )
    };
    let accept = |prefix: &str, label: &str| -> String {
        let (src, at) = cursor(&edited(prefix));
        let items = complete(Some(&checked), &src, at);
        let item = items
            .iter()
            .find(|i| i.label == label)
            .unwrap_or_else(|| panic!("{label}: {items:?}"));
        let import = item.import.unwrap_or_else(|| panic!("{label}: no import"));
        let mut out = src.clone();
        out.insert_str(import.at as usize, &import.text(label));
        out
    };
    assert!(
        accept("hal", "half")
            .starts_with("use geo::area::{square};\nuse util::calc::{twice, half};\n")
    );
    assert!(accept("Pai", "Pair").starts_with(
        "use geo::area::{square};\nuse util::calc::{twice};\nuse util::kinds::{Pair};\n"
    ));
    let (src, at) = cursor(&edited("squ"));
    let items = complete(Some(&checked), &src, at);
    let square = items.iter().find(|i| i.label == "square").expect("square");
    assert_eq!((square.kind, square.import), (Kind::Function, None));
    // A type another module names through its own `use`s: a list, an alias, a bare item.
    for (call, fields) in [
        ("util::calc::both(1)", &["a", "b"][..]),
        ("util::calc::three(1)", &["x", "y", "z"][..]),
        ("util::calc::four(1)", &["w"][..]),
    ] {
        let (src, at) = cursor(&main.replace("square(twice(3))", &format!("{call}.$0")));
        let labels: Vec<&str> = complete(Some(&checked), &src, at)
            .iter()
            .map(|i| i.label)
            .collect();
        assert_eq!(labels, fields, "{call}");
    }
}

/// The package of `completion_offers_the_whole_package_over_the_protocol`, under `dir`: `app`,
/// whose `day05.weir` imports nothing, its modules `aoc`, `grid::cells` and `notes`, and its
/// dependency `geo`; the URI of each file by its path under `dir`.
fn whole_package(dir: &Scratch) -> impl Fn(&str) -> String + '_ {
    for d in ["geometry", "app/grid"] {
        std::fs::create_dir_all(dir.join(d)).expect("mkdir");
    }
    let files = [
        ("geometry/weir.pkg", "package geometry\n"),
        (
            "geometry/area.weir",
            "pub fn square(side: Int) -> Int with Panic {\n    side * side\n}\n\nfn hidden_area() -> Int {\n    0\n}\n",
        ),
        (
            "app/weir.pkg",
            "package app\ndep geo path ../geometry with { Panic }\n",
        ),
        (
            "app/aoc.weir",
            "pub fn parse_line(n: Int) -> Int with Panic {\n    n + 1\n}\n\nfn parse_secret() -> Int {\n    0\n}\n\npub struct Grid {\n    pub w: Int,\n}\n",
        ),
        (
            "app/grid/cells.weir",
            "pub fn count_cells(n: Int) -> Int {\n    n\n}\n",
        ),
        ("app/notes.weir", "pub fn old_note() -> Int {\n    1\n}\n"),
        ("app/day05.weir", "fn main() -> Int {\n    0\n}\n"),
    ];
    for (path, text) in files {
        std::fs::write(dir.join(path), text).expect(path);
    }
    |path: &str| format!("file://{}", dir.join(path).display())
}

/// The labels of a completion response's items, in order.
fn completion_labels(client: &mut LspClient, uri: &str, at: (i64, i64)) -> Vec<String> {
    (completions(client, uri, at).into_iter())
        .map(|(label, ..)| label)
        .collect()
}

/// The item labelled `label` in the completion at `at` of `uri`, with the text and start of the
/// edit that imports it.
fn import_of(
    client: &mut LspClient,
    uri: &str,
    at: (i64, i64),
    label: &str,
) -> Option<(String, (i64, i64))> {
    let res = client.request("textDocument/completion", doc_pos(uri, at.0, at.1));
    let item =
        (result_arr(&res).iter()).find(|i| i.get("label").and_then(Json::as_str) == Some(label))?;
    let edits = item.get("additionalTextEdits").and_then(Json::as_arr);
    let [edit] = edits.expect("an import") else {
        panic!("one edit: {item:?}");
    };
    let new = edit.get("newText").and_then(Json::as_str).expect("newText");
    Some((new.to_string(), range_start(edit)))
}

/// Completion reads every module of the document's package and its dependencies, loaded or
/// not (reference.md §8.2): a begun name offers the `pub` items of a module no file imports,
/// each with the `use` its path from the package's root writes (`grid::cells` for
/// `grid/cells.weir`), and accepting one gives a program that checks; `m::` lists module `m`'s
/// `pub` items alone and `d::` a dependency's modules; `use ` lists the package's root modules,
/// its dependencies' aliases and `std`; a module open with unsaved edits is read as the editor
/// has it. A private item of another module is never offered.
#[test]
fn completion_offers_the_whole_package_over_the_protocol() {
    let dir = Scratch::new("lsp-complete-whole-package");
    let uri_of = whole_package(&dir);
    let uri = uri_of("app/day05.weir");
    let mut client = LspClient::start(&[]);
    let begun = "fn main() -> Int with Panic {\n    pars\n}\n";
    client.open(&uri, begun);
    client.next_publish();
    let at = needle_pos(begun, "pars", 0, 4);
    let (new, start) = import_of(&mut client, &uri, at, "parse_line").expect("parse_line");
    assert_eq!(
        (new.as_str(), start),
        ("use aoc::{parse_line};\n\n", (0, 0))
    );
    assert_eq!(import_of(&mut client, &uri, at, "parse_secret"), None);

    let accepted = format!("{new}{}", begun.replace("pars", "parse_line(1)"));
    client.change(&uri, 2, &accepted);
    publish_to(&mut client, &uri, <[Json]>::is_empty);

    let nested = accepted.replace("parse_line(1)", "parse_line(1) + count_c");
    client.change(&uri, 3, &nested);
    let at = needle_pos(&nested, "count_c", 0, 7);
    let (new, start) = import_of(&mut client, &uri, at, "count_cells").expect("count_cells");
    assert_eq!(
        (new.as_str(), start),
        ("\nuse grid::cells::{count_cells};", (0, 22))
    );

    for (path, want) in [
        ("aoc::", &["parse_line", "Grid"][..]),
        ("grid::", &["cells"][..]),
        ("geo::", &["area"][..]),
        ("geo::area::", &["square"][..]),
    ] {
        let src = accepted.replace("parse_line(1)", path);
        client.change(&uri, 4, &src);
        let at = needle_pos(&src, path, 0, path.len());
        assert_eq!(completion_labels(&mut client, &uri, at), want, "{path}");
    }

    let src = format!("use \n{begun}");
    client.change(&uri, 5, &src);
    assert_eq!(
        completion_labels(&mut client, &uri, (0, 4)),
        ["aoc", "grid", "notes", "geo", "std"]
    );

    let notes = uri_of("app/notes.weir");
    client.open(&notes, "pub fn old_note() -> Int {\n    1\n}\n");
    let unsaved =
        "pub fn old_note() -> Int {\n    1\n}\n\npub fn fresh_note() -> Int {\n    2\n}\n";
    client.change(&notes, 2, unsaved);
    let src = begun.replace("pars", "fresh_n");
    client.change(&uri, 6, &src);
    let at = needle_pos(&src, "fresh_n", 0, 7);
    let (new, _) = import_of(&mut client, &uri, at, "fresh_note").expect("fresh_note");
    assert_eq!(new, "use notes::{fresh_note};\n\n");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Completion keeps a package's modules as it first listed them, for a document in any of its
/// directories (docs/state-machines.md L-Cache): a module file written outside the editor is
/// offered once the manifest, or a module file the listing does not hold or that is gone, is
/// opened, saved or closed; a save of a module it holds only has that module read again. An
/// open document under the package's root that is on no disk is offered as the module its path
/// names, unless a manifest between them makes it another package's.
#[test]
fn completion_lists_a_package_again_after_an_open_save_or_close_over_the_protocol() {
    let dir = Scratch::new("lsp-complete-rescan");
    let uri_of = whole_package(&dir);
    let uri = uri_of("app/day05.weir");
    let mut client = LspClient::start(&[]);
    let src = "fn main() -> Int {\n    xtr\n}\n";
    client.open(&uri, src);
    let at = needle_pos(src, "xtr", 0, 3);
    let module = |name: &str| format!("pub fn {name}() -> Int {{\n    1\n}}\n");
    let offered = |client: &mut LspClient, label: &str| import_of(client, &uri, at, label);
    let save = |client: &mut LspClient, path: &str| {
        client.notify("textDocument/didSave", doc_uri_params(&uri_of(path)));
    };
    let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).expect(path);
    let imported =
        |module: &str, name: &str| Some((format!("use {module}::{{{name}}};\n\n"), (0, 0)));
    assert_eq!(offered(&mut client, "xtra_saved"), None);
    write("app/saved.weir", &module("xtra_saved"));
    assert_eq!(offered(&mut client, "xtra_saved"), None, "no event since");
    let cells = uri_of("app/grid/cells.weir");
    let in_cells = "pub fn count_cells(n: Int) -> Int {\n    xtr\n}\n";
    client.open(&cells, in_cells);
    let cells_at = needle_pos(in_cells, "xtr", 0, 3);
    assert_eq!(
        import_of(&mut client, &cells, cells_at, "xtra_saved"),
        None,
        "another directory of the package, first asked since"
    );
    save(&mut client, "app/day05.weir");
    assert_eq!(
        offered(&mut client, "xtra_saved"),
        None,
        "a listed module saved"
    );
    save(&mut client, "app/saved.weir");
    assert_eq!(
        offered(&mut client, "xtra_saved"),
        imported("saved", "xtra_saved")
    );

    write(
        "app/notes.weir",
        &format!("{}\n{}", module("old_note"), module("xtra_note")),
    );
    assert_eq!(
        offered(&mut client, "xtra_note"),
        None,
        "read before the write"
    );
    save(&mut client, "app/notes.weir");
    assert_eq!(
        offered(&mut client, "xtra_note"),
        imported("notes", "xtra_note")
    );

    write("app/manifested.weir", &module("xtra_manifested"));
    save(&mut client, "app/weir.pkg");
    let want = imported("manifested", "xtra_manifested");
    assert_eq!(offered(&mut client, "xtra_manifested"), want);

    let scratch = uri_of("app/scratch.weir");
    client.open(&scratch, &module("xtra_scratch"));
    assert_eq!(
        offered(&mut client, "xtra_scratch"),
        imported("scratch", "xtra_scratch")
    );
    write("app/later.weir", &module("xtra_later"));
    client.notify("textDocument/didClose", doc_uri_params(&scratch));
    assert_eq!(
        offered(&mut client, "xtra_scratch"),
        None,
        "closed, on no disk"
    );
    assert_eq!(
        offered(&mut client, "xtra_later"),
        imported("later", "xtra_later")
    );

    client.open(&uri_of("app/grid/draft.weir"), &module("xtra_draft"));
    assert_eq!(
        offered(&mut client, "xtra_draft"),
        imported("grid::draft", "xtra_draft")
    );
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("app", dir.join("alias")).expect("symlink");
        client.open(&uri_of("alias/newdir/edit.weir"), &module("xtra_edit"));
        assert_eq!(
            offered(&mut client, "xtra_edit"),
            imported("newdir::edit", "xtra_edit"),
            "an unsaved module below a symlink and a directory not on disk"
        );
    }
    std::fs::create_dir_all(dir.join("app/inner")).expect("mkdir");
    write("app/inner/weir.pkg", "package inner\n");
    client.open(&uri_of("app/inner/fresh.weir"), &module("xtra_inner"));
    assert_eq!(
        offered(&mut client, "xtra_inner"),
        None,
        "another package's"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Completion lists a package with two links of a directory to itself (`sub/l0 -> .`,
/// `sub/l1 -> .`) at once, each directory walked once, and imports its module by its real path.
#[cfg(unix)]
#[test]
fn completion_walks_a_link_cycle_once_over_the_protocol() {
    let dir = Scratch::new("lsp-complete-link-cycle");
    std::fs::create_dir(dir.join("sub")).expect("mkdir");
    std::fs::write(dir.join("weir.pkg"), "package cyc\n").expect("manifest");
    let x = "pub fn xfun() -> Int {\n    1\n}\n";
    std::fs::write(dir.join("sub/x.weir"), x).expect("x");
    for link in ["sub/l0", "sub/l1"] {
        std::os::unix::fs::symlink(".", dir.join(link)).expect("symlink");
    }
    let src = "fn main() -> Int {\n    xf\n}\n";
    std::fs::write(dir.join("main.weir"), src).expect("main");
    let uri = format!("file://{}", dir.join("main.weir").display());
    let mut client = LspClient::start(&[]);
    client.open(&uri, src);
    client.next_publish();
    let asked = Instant::now();
    let found = import_of(&mut client, &uri, needle_pos(src, "xf", 0, 2), "xfun");
    let took = asked.elapsed();
    assert_eq!(found, Some(("use sub::x::{xfun};\n\n".to_string(), (0, 0))));
    assert!(took < Duration::from_secs(10), "{took:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A begun name offers at most `IMPORTABLE_LIMIT` (100) items that need a `use`, the answer then
/// marked incomplete so the editor asks again as the name grows; the names already in scope
/// are never cut. A longer name that fewer items begin with gets the whole list.
#[test]
fn completion_caps_the_items_it_imports_over_the_protocol() {
    let dir = Scratch::new("lsp-complete-cap");
    std::fs::write(dir.join("weir.pkg"), "package many\n").expect("manifest");
    let many: String = (0..150)
        .map(|i| format!("pub fn zz_{i}() -> Int {{\n    {i}\n}}\n\n"))
        .collect();
    std::fs::write(dir.join("many.weir"), many).expect("many");
    let src = "fn zz_local() -> Int {\n    0\n}\n\nfn main() -> Int {\n    zz\n}\n";
    std::fs::write(dir.join("main.weir"), src).expect("main");
    let uri = format!("file://{}", dir.join("main.weir").display());
    let mut client = LspClient::start(&[]);
    client.open(&uri, src);
    let at = needle_pos(src, "    zz\n", 0, 6);
    let res = client.request("textDocument/completion", doc_pos(&uri, at.0, at.1));
    let list = res.get("result").expect("a result");
    assert_eq!(
        list.get("isIncomplete"),
        Some(&Json::Bool(true)),
        "{list:?}"
    );
    let items = list.get("items").and_then(Json::as_arr).expect("items");
    let imported = |i: &&Json| i.get("additionalTextEdits").is_some();
    assert_eq!(items.iter().filter(imported).count(), 100);
    let label = |i: &Json| i.get("label").and_then(Json::as_str).map(str::to_string);
    assert!(
        items
            .iter()
            .any(|i| label(i).as_deref() == Some("zz_local"))
    );

    let src = src.replace("    zz\n", "    zz_14\n");
    client.change(&uri, 2, &src);
    let at = needle_pos(&src, "    zz_14\n", 0, 9);
    let res = client.request("textDocument/completion", doc_pos(&uri, at.0, at.1));
    let mut labels: Vec<String> = (result_arr(&res).iter())
        .filter(|i| i.get("additionalTextEdits").is_some())
        .filter_map(label)
        .collect();
    labels.sort();
    let mut want: Vec<String> = (140..150).map(|i| format!("zz_{i}")).collect();
    want.insert(0, "zz_14".to_string());
    assert_eq!(labels, want);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// After an effect's name, completion offers its parents' ops, then its own; two effects that
/// name each other as parents offer each one's ops once. A parent written with its module
/// (`m1::Ping`) is that module's effect, never a same-named one of the file: its ops are offered
/// once the analysis loaded the module, and none while it has not.
#[test]
fn completion_offers_an_effects_parents_ops() {
    use lsp::completion::{Checked, complete};
    let decls = "effect Ping {\n    fn ping() -> Int;\n}\n\neffect Pong : Ping {\n    fn pong() -> Int;\n}\n\neffect Yin : Yang {\n    fn yin() -> Int;\n}\n\neffect Yang : Yin {\n    fn yang() -> Int;\n}\n\n";
    for (receiver, want) in [("Pong", ["ping", "pong"]), ("Yin", ["yin", "yang"])] {
        let (src, at) = cursor(&format!("{decls}fn main() {{\n    {receiver}.$0\n}}\n"));
        let labels: Vec<&str> = complete(None, &src, at).iter().map(|i| i.label).collect();
        assert_eq!(labels, want, "{receiver}");
    }

    let dir = Scratch::new("lsp-effect-parent");
    let m1 = "pub effect Ping {\n    fn m1_ping() -> Int;\n}\n";
    std::fs::write(dir.join("m1.weir"), m1).expect("m1");
    let main = "use m1;\n\neffect Ping {\n    fn local_ping() -> Int;\n}\n\neffect E : m1::Ping {\n    fn e_op() -> Int;\n}\n\nfn main() {\n    E.$0\n}\n";
    let (src, at) = cursor(main);
    let labels = |checked: Option<&Checked<'_>>| -> Vec<String> {
        (complete(checked, &src, at).iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    assert_eq!(labels(None), ["e_op"]);
    // The analysis is of the text before `E.` was begun, which parses.
    let path = dir.join("main.weir");
    let whole = main.replace("E.$0", "");
    let an = Analysis::load(
        path.to_str().expect("a path"),
        &whole,
        &FsLoader,
        server_load(),
    );
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    assert_eq!(labels(Some(&checked)), ["m1_ping", "e_op"]);
}

/// Completion with no analysis binds a generic function's parameter through the pointer its
/// pattern writes: `Rc<T>`, `Arc<T>`, `Option<Rc<T>>`, `Box<T>` and `&T` each fix `T` from an
/// actual of that shape, so the call's result has `Point`'s fields.
#[test]
fn completion_binds_a_type_parameter_through_a_pointer() {
    use lsp::completion::complete;
    for ptr in ["Rc<T>", "Arc<T>", "Option<Rc<T>>", "Box<T>", "&T"] {
        let actual = ptr.replace('T', "Point");
        let buf = format!(
            "struct Point {{ x: Int, y: Int }}\nfn inner<T>(r: {ptr}) -> T {{ todo }}\nfn f(r: {actual}) {{\n    inner(r).$0\n}}\n"
        );
        let (src, at) = cursor(&buf);
        let labels: Vec<String> = (complete(None, &src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect();
        assert_eq!(labels, ["x", "y"], "{ptr}");
    }
}

/// A type parameter in scope is rigid: `Buf<T>`, `Option<T>` and `&[T]` offer their generic
/// methods and none of an impl or routed function for one element type (`weir check` rejects
/// `as_bytes` on a `&Buf<T>`, `flatten` on an `Option<T>`, `concat` on a `&[T]`). A type
/// inference would tell (`Buf::new()`, `None`) may be any, and offers them all. A `&mut` view
/// has no `impl … for &[u8]`/`&[T]` method (the compiler looks those up at a shared borrow only)
/// and keeps its own and the routed ones; a shared view behind a `Box`, `Rc` or `Arc` has them,
/// as the compiler dereferences the pointer; `Self::` inside such an impl reaches its functions.
#[test]
fn completion_tells_a_type_parameter_from_an_unknown_and_a_shared_view_from_a_mut_one() {
    use lsp::completion::complete;
    let labels = |buf: &str| -> Vec<String> {
        let (src, at) = cursor(buf);
        (complete(None, &src, at).into_iter())
            .map(|i| i.label.to_string())
            .collect()
    };
    let check = |buf: &str, has: &[&str], lacks: &[&str]| {
        let got = labels(buf);
        for m in has {
            assert!(
                got.iter().any(|l| l == m),
                "{buf}: missing `{m}` in {got:?}"
            );
        }
        for m in lacks {
            assert!(
                !got.iter().any(|l| l == m),
                "{buf}: unexpected `{m}` in {got:?}"
            );
        }
    };
    let buf_only = ["as_bytes", "extend_bits", "concat", "join"];
    let option_only = ["flatten", "transpose", "copied", "cloned"];
    check(
        "use std::buf::{Buf};\nfn f<T>(v: Buf<T>) {\n    v.$0\n}\n",
        &["push", "len"],
        &buf_only,
    );
    check(
        "fn f<T>(o: Option<T>) {\n    o.$0\n}\n",
        &["is_some", "map", "unwrap"],
        &option_only,
    );
    check(
        "fn f<T>(s: &[T]) {\n    s.$0\n}\n",
        &["sort", "iter", "len"],
        &["concat", "join"],
    );
    check(
        "use std::buf::{Buf};\nfn f() {\n    let v = Buf::new();\n    v.$0\n}\n",
        &["push", "sort"],
        &[],
    );
    check(
        "use std::buf::{Buf};\nfn f() {\n    let v = Buf::new();\n    v.$0\n}\n",
        &buf_only,
        &[],
    );
    check(
        "fn f() {\n    let o = None;\n    o.$0\n}\n",
        &["is_some"],
        &[],
    );
    check(
        "fn f() {\n    let o = None;\n    o.$0\n}\n",
        &option_only,
        &[],
    );
    let shared_view = ["eq", "cmp", "hash", "encode", "debug", "fmt"];
    check("fn f(b: &[u8]) {\n    b.$0\n}\n", &shared_view, &[]);
    check(
        "fn f(b: &mut [u8]) {\n    b.$0\n}\n",
        &["len", "get", "set", "find_byte", "trim"],
        &shared_view,
    );
    check("fn f(b: &mut &[u8]) {\n    b.$0\n}\n", &shared_view, &[]);
    // An `impl … for &mut [u8]` is none of a shared view's.
    check(
        "trait Tr { fn m(&self) -> Int; }\nimpl Tr for &mut [u8] {\n    fn m(&self) -> Int { 1 }\n}\nfn f(b: &[u8]) {\n    b.$0\n}\n",
        &["len"],
        &["m"],
    );
    check(
        "fn f(s: &mut [Int]) {\n    s.$0\n}\n",
        &["len", "iter", "sort", "swap"],
        &["debug"],
    );
    for recv in ["Rc<&[u8]>", "&Rc<&[u8]>", "Box<&[u8]>"] {
        check(
            &format!("fn f(b: {recv}) {{\n    b.$0\n}}\n"),
            &shared_view,
            &[],
        );
    }
    check("fn f(s: Arc<&[Int]>) {\n    s.$0\n}\n", &["debug"], &[]);
    check(
        "fn f(b: Rc<&mut [u8]>) {\n    b.$0\n}\n",
        &["len"],
        &shared_view,
    );
    // `Eq`'s function of slices takes no receiver either, and `&[u8]` is `Eq`.
    check(
        "trait Mk { fn empty() -> Self; fn width(&self) -> usize; }\nimpl Mk for &[u8] {\n    fn empty() -> Self { b\"\" }\n    fn width(&self) -> usize { Self::$0 }\n}\n",
        &["empty", "eq_slice"],
        &["width", "eq", "len"],
    );
}

/// At every `.` after a receiver, and at every seventh identifier's end, of each prefix of each
/// `examples/*.weir`, completion with no analysis does not panic, and after `e.` it offers only
/// the members of one type (fields, methods, an effect's or a trait's methods): the receiver's
/// as its declarations give it, never members of several types mixed, two types of one name in
/// two modules being two types.
#[test]
fn completion_over_example_prefixes_offers_one_type() {
    use std::collections::HashSet;
    use weir::surface::read::cst::{Child, Node, SyntaxKind as K};
    use weir::surface::read::lex::TokenKind;
    // Members by the module declaring their type ("" for a built-in or prelude one) and its name.
    type Members = HashMap<(String, String), HashSet<String>>;
    fn idents<'s>(n: &Node, src: &'s str) -> Vec<&'s str> {
        let tokens = n.tokens().filter(|t| t.kind == TokenKind::Ident);
        tokens.map(|t| t.text(src)).collect()
    }
    // Each type's, effect's and trait's members as file `src` of module `module` declares them,
    // and each `(type, trait)` edge from its trait impls so derived and provided trait methods
    // count as members of the implementing type.
    type ImplEdges = Vec<((String, String), (String, String))>;
    fn declared(module: &str, src: &str, into: &mut Members, impls: &mut ImplEdges) {
        let (root, _) = weir::surface::read::parse::parse(weir::syntax::FileId::ENTRY, src);
        let own: HashSet<&str> = (root.child_nodes())
            .filter(|n| matches!(n.kind, K::Struct | K::Enum | K::Trait | K::Effect))
            .filter_map(|n| idents(n, src).first().copied())
            .collect();
        // Each name a `use` binds, with the module and the item it names.
        let mut imports: HashMap<&str, (String, &str)> = HashMap::new();
        for u in root.child_nodes().filter(|n| n.kind == K::Use) {
            let mut path = idents(u, src);
            let names: Vec<(&str, &str)> = match u.child_node(K::UseList) {
                Some(list) => {
                    let mut names: Vec<(&str, &str)> = Vec::new();
                    for c in &list.children {
                        match c {
                            Child::Token(t) if t.kind == TokenKind::Ident => {
                                names.push((t.text(src), t.text(src)))
                            }
                            Child::Node(a) => {
                                if let (Some(last), Some(b)) =
                                    (names.last_mut(), idents(a, src).pop())
                                {
                                    last.1 = b;
                                }
                            }
                            _ => {}
                        }
                    }
                    names
                }
                None => path.pop().map(|n| (n, n)).into_iter().collect(),
            };
            // A std module's paths start at std's root.
            if module.starts_with("std::") && path.first() != Some(&"std") {
                path.insert(0, "std");
            }
            for (item, bound) in names {
                imports.insert(bound, (path.join("::"), item));
            }
        }
        let key = |name: &str| match imports.get(name) {
            _ if own.contains(name) => (module.to_string(), name.to_string()),
            Some((m, item)) => (m.clone(), item.to_string()),
            None => (String::new(), name.to_string()),
        };
        let path_key = |segs: &[&str]| -> Option<(String, String)> {
            let (&last, head) = segs.split_last()?;
            if head.is_empty() {
                return Some(key(last));
            }
            let m = match imports.get(head[0]) {
                Some((base, item)) => {
                    let mut out = if base.is_empty() {
                        item.to_string()
                    } else {
                        format!("{base}::{item}")
                    };
                    for seg in &head[1..] {
                        out.push_str("::");
                        out.push_str(seg);
                    }
                    out
                }
                None => {
                    let mut m: Vec<&str> = head.to_vec();
                    if module.starts_with("std::") && m.first() != Some(&"std") {
                        m.insert(0, "std");
                    }
                    m.join("::")
                }
            };
            Some((m, last.to_string()))
        };
        for n in root.child_nodes() {
            let (owner, kinds): ((String, String), &[K]) = match n.kind {
                K::Struct | K::Effect => {
                    let Some(name) = idents(n, src).first().copied() else {
                        continue;
                    };
                    (key(name), &[K::Param, K::Op])
                }
                K::Trait => {
                    let Some(name) = idents(n, src).first().copied() else {
                        continue;
                    };
                    (key(name), &[K::TraitMethod, K::ImplMethod])
                }
                K::Impl => {
                    if n.child_node(K::ImplName).is_some() {
                        continue;
                    }
                    let Some(ty) = n.child_node(K::Ty) else {
                        continue;
                    };
                    let owner = if ty.tokens().next().is_some_and(|t| t.text(src) == "&") {
                        let Some(inner) = ty.child_node(K::Ty) else {
                            continue;
                        };
                        if !inner.tokens().next().is_some_and(|t| t.text(src) == "[") {
                            continue;
                        }
                        (String::new(), "Slice".to_string())
                    } else if ty.tokens().next().is_some_and(|t| t.text(src) == "[") {
                        // Arrays expose the inherent methods of the slice of their elements.
                        let array = into
                            .entry((String::new(), "Array".to_string()))
                            .or_default();
                        for m in n.child_nodes_of(K::ImplMethod) {
                            if let Some(name) = idents(m, src).first() {
                                array.insert(name.to_string());
                            }
                        }
                        (String::new(), "Slice".to_string())
                    } else {
                        let Some(name) = idents(ty, src).last().copied() else {
                            continue;
                        };
                        let tparams = n
                            .child_node(K::TParams)
                            .map(|t| t.text(src))
                            .unwrap_or_default();
                        if tparams
                            .split(|c: char| !c.is_alphanumeric())
                            .any(|p| p == name)
                        {
                            continue;
                        }
                        key(name)
                    };
                    if let Some(qn) = n
                        .child_node(K::ImplTrait)
                        .and_then(|t| t.child_node(K::QualName))
                        && let Some(tr) = path_key(&idents(qn, src))
                    {
                        impls.push((owner.clone(), tr));
                    }
                    (owner, &[K::ImplMethod])
                }
                _ => continue,
            };
            let names = (n.child_nodes())
                .filter(|m| kinds.contains(&m.kind))
                .filter_map(|m| idents(m, src).first().map(|s| s.to_string()));
            into.entry(owner).or_default().extend(names);
        }
    }
    let mut std_members = Members::new();
    let mut std_impls = ImplEdges::new();
    for (file, text) in weir::stdlib::FILES {
        if let Some(m) = file.strip_suffix(".weir") {
            declared(&format!("std::{m}"), text, &mut std_members, &mut std_impls);
            // Routed std functions (surface.md §10 "A view's methods"), modelled here apart from
            // `src/surface/lower/expr/route.rs`: a `pub fn` whose first parameter takes the
            // row's receiver (`&[T]`, `&[u8]`, `&mut I` for its own `I`), no `_checked`
            // name and none of the row's exceptions.
            if matches!(m, "slice" | "bytes" | "iter") {
                let (root, _) =
                    weir::surface::read::parse::parse(weir::syntax::FileId::ENTRY, text);
                let excepted: &[&str] = match m {
                    "slice" => &[
                        "index",
                        "index_ref",
                        "index_mut",
                        "replace_at",
                        "range",
                        "range_mut",
                    ],
                    "bytes" => &["contains", "range"],
                    _ => &[],
                };
                let takes = |f: &Node| {
                    let Some(ty) =
                        (f.child_nodes_of(K::Param).next()).and_then(|p| p.child_node(K::Ty))
                    else {
                        return false;
                    };
                    let written: String = ty.text(text).split_whitespace().collect();
                    let (mutable, rest) = match written.strip_prefix("&mut") {
                        Some(rest) => (true, rest),
                        None => (false, written.strip_prefix('&').unwrap_or("")),
                    };
                    let rest = match rest.strip_prefix('{') {
                        Some(r) => r.split_once('}').map_or("", |(_, r)| r),
                        None => rest,
                    };
                    match m {
                        "slice" => rest.starts_with('[') && rest.ends_with(']'),
                        "bytes" => rest == "[u8]",
                        _ => {
                            let tparams = (f.child_node(K::TParams))
                                .map(|t| t.text(text))
                                .unwrap_or_default();
                            mutable
                                && (tparams.split(|c: char| !c.is_alphanumeric()))
                                    .any(|p| !p.is_empty() && p == rest)
                        }
                    }
                };
                let fns: Vec<String> = (root.child_nodes())
                    .filter(|n| {
                        n.kind == K::Fn
                            && n.tokens().next().is_some_and(|t| t.text(text) == "pub")
                            && takes(n)
                    })
                    .filter_map(|n| idents(n, text).first().map(|s| s.to_string()))
                    .filter(|f| !f.ends_with("_checked") && !excepted.contains(&f.as_str()))
                    .collect();
                match m {
                    "slice" => {
                        for k in [
                            (String::new(), "Slice".to_string()),
                            (String::new(), "Array".to_string()),
                            ("std::buf".to_string(), "Buf".to_string()),
                        ] {
                            std_members
                                .entry(k)
                                .or_default()
                                .extend(fns.iter().cloned());
                        }
                    }
                    "bytes" => {
                        for k in [
                            (String::new(), "Array".to_string()),
                            (String::new(), "Slice".to_string()),
                            ("std::buf".to_string(), "Buf".to_string()),
                        ] {
                            std_members
                                .entry(k)
                                .or_default()
                                .extend(fns.iter().cloned());
                        }
                    }
                    "iter" => {
                        std_members
                            .entry(("std::iter".to_string(), "Iterator".to_string()))
                            .or_default()
                            .extend(fns);
                    }
                    _ => {}
                }
            }
        }
    }
    std_members
        .entry((String::new(), "Slice".to_string()))
        .or_default()
        .insert("len".to_string());
    std_members
        .entry((String::new(), "Array".to_string()))
        .or_default()
        .extend(
            ["len", "as_slice", "as_mut_slice"]
                .into_iter()
                .map(str::to_string),
        );
    let prelude = Analysis::new("prelude.w", "");
    for e in &prelude.program().expect("the prelude parses").effects {
        let ops = e.ops.iter().map(|o| o.name.clone());
        std_members
            .entry((String::new(), e.name.clone()))
            .or_default()
            .extend(ops);
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("examples/")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "weir"))
        .collect();
    files.sort();
    let mut typed = 0;
    for path in &files {
        let src = std::fs::read_to_string(path).expect("an example");
        let mut members = std_members.clone();
        let mut impls = std_impls.clone();
        declared("self", &src, &mut members, &mut impls);
        for (owner, tr) in &impls {
            if let Some(ms) = members.get(tr).cloned() {
                members.entry(owner.clone()).or_default().extend(ms);
            }
        }
        let b = src.as_bytes();
        let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        let mut idents = 0;
        for at in 1..b.len() {
            let member =
                b[at - 1] == b'.' && at >= 2 && (word(b[at - 2]) || b")]?".contains(&b[at - 2]));
            let ends = word(b[at - 1]) && !word(b[at]);
            if ends {
                idents += 1;
            }
            if !(member || (ends && idents % 7 == 0)) || !src.is_char_boundary(at) {
                continue;
            }
            let items = lsp::completion::complete(None, &src[..at], at as u32);
            if !member || items.is_empty() {
                continue;
            }
            typed += 1;
            let one = members
                .values()
                .any(|of| items.iter().all(|i| of.contains(i.label)));
            let labels: Vec<&str> = items.iter().map(|i| i.label).collect();
            let line = src[..at].lines().count();
            assert!(one, "{}:{line}: {labels:?}", path.display());
        }
    }
    assert!(typed > 50, "only {typed} receivers typed");
}

const SHARED_VARIANTS_SRC: &str = r#"enum Ty { Unit, Named(Int) }
enum Expr { Unit, Lit(Int) }
fn size(t: Ty) -> Int {
    match t {
        Ty::Unit => 0,
        Named(n) => n,
    }
}
fn eval(e: Expr) -> Int {
    match e {
        Expr::Unit => 0,
        Lit(n) => n,
    }
}
fn main() -> Int {
    size(Ty::Unit) +% eval(Expr::Unit)
}
"#;

/// Variants of two enums with one name (surface.md §11 "Variant names", decision 8800):
/// go-to-definition from `Ty::Unit` lands on `Ty`'s `Unit` and from `Expr::Unit` on `Expr`'s,
/// renaming `Ty`'s rewrites its occurrences and no other, and completion after `Ty::` lists
/// `Ty`'s variants.
#[test]
fn shared_variant_names_navigate_rename_and_complete_over_the_protocol() {
    let src = SHARED_VARIANTS_SRC;
    definitions_land(
        "file:///tmp/weir_lsp_shared_variants.weir",
        src,
        &[
            ("Ty::Unit", "Ty::Unit =>", 4, "Unit, Named", 0),
            ("Expr::Unit", "Expr::Unit =>", 6, "Unit, Lit", 0),
            ("Ty::Unit argument", "Ty::Unit) +%", 4, "Unit, Named", 0),
        ],
    );

    let prepare = obj([("prepareProvider", Json::Bool(true))]);
    let mut client = LspClient::start(&[("renameProvider", prepare)]);
    let want = (src.replace("Ty { Unit", "Ty { Void")).replace("Ty::Unit", "Ty::Void");
    assert_renames(
        &mut client,
        "file:///tmp/weir_lsp_shared_variants_rename.weir",
        src,
        ("Unit, Named", 0),
        "Void",
        &want,
        "Void, Named",
    );
    assert_eq!(client.shutdown_and_exit(), 0);

    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    let uri = "file:///tmp/weir_lsp_shared_variants_complete.weir";
    client.open(uri, src);
    let at = needle_pos(src, "Ty::Unit) +%", 0, 4);
    let labels: Vec<String> = (completions(&mut client, uri, at).into_iter())
        .map(|(l, ..)| l)
        .collect();
    assert_eq!(labels, ["Unit", "Named"]);
    assert_eq!(client.shutdown_and_exit(), 0);
}

const VARIANT_FIELDS_SRC: &str = r#"enum Shape: copy {
    Rect { w: Int, height: Int = 2 },
    Dot,
}
struct Style: copy { line: Int, fill: Int }
fn area(s: Shape) -> Int {
    match s {
        Rect { w, height: h } => w *% h,
        Dot => 0,
    }
}
fn thick(s: Style) -> Style {
    Style { line: 9, ..s }
}
fn main() -> Int {
    let k = thick(Style { line: 1, fill: 2 }).fill;
    area(Shape::Rect { height: 2, w: 1 }) +% k
}
"#;

/// A named variant's field is a declaration its literals and patterns name, a shorthand spelled
/// out by a rename; the braces of either, and of a struct update, complete the fields they do not
/// name yet.
#[test]
fn variant_fields_navigate_rename_and_complete_over_the_protocol() {
    let src = VARIANT_FIELDS_SRC;
    definitions_land(
        "file:///tmp/weir_lsp_variant_fields.weir",
        src,
        &[
            ("in a literal", "height: 2, w", 0, "height: Int", 0),
            ("in a pattern", "height: h", 0, "height: Int", 0),
            ("by shorthand", "w, height: h", 0, "w: Int", 0),
            ("beside a base", "line: 9", 0, "line: Int", 0),
        ],
    );

    let prepare = obj([("prepareProvider", Json::Bool(true))]);
    let mut client = LspClient::start(&[("renameProvider", prepare)]);
    let want = src.replace("height", "tall");
    assert_renames(
        &mut client,
        "file:///tmp/weir_lsp_variant_fields_rename.weir",
        src,
        ("height: Int", 0),
        "tall",
        &want,
        "tall: Int",
    );
    let want = (src.replace("{ w: Int", "{ wide: Int"))
        .replace("{ w, ", "{ wide: w, ")
        .replace("w: 1", "wide: 1");
    assert_renames(
        &mut client,
        "file:///tmp/weir_lsp_variant_fields_shorthand.weir",
        src,
        ("w: Int", 0),
        "wide",
        &want,
        "wide: Int",
    );
    assert_eq!(client.shutdown_and_exit(), 0);

    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    for (stem, had, now, want) in [
        ("literal", "height: 2, w: 1 }", "w: 1,  }", "height"),
        ("pattern", "w, height: h }", "height: h,  }", "w"),
        ("base", "line: 9, ..s", "line: 9,  ..s", "fill"),
    ] {
        let uri = format!("file:///tmp/weir_lsp_variant_fields_{stem}.weir");
        client.open(&uri, src);
        let edited = src.replacen(had, now, 1);
        client.change(&uri, 2, &edited);
        let at = needle_pos(&edited, now, 0, now.find("  ").expect("a gap") + 1);
        let offered: Vec<String> = (completions(&mut client, &uri, at).into_iter())
            .map(|(l, ..)| l)
            .collect();
        assert_eq!(offered, [want], "{stem}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The first diagnostics published for `uri`, once opened with `src`, name no missing `main`
/// exactly when `needs_main` is false.
fn assert_needs_main(client: &mut LspClient, uri: &str, src: &str, needs_main: bool) {
    client.open(uri, src);
    let published = publish_to(client, uri, |_| true);
    let no_main = (publish_diags(&published).iter())
        .any(|d| d.get("message").and_then(Json::as_str) == Some("no `main` function"));
    assert_eq!(no_main, needs_main, "{uri}: {published:?}");
}

/// A file of a package with a `pub` item (std's or any other package's) is a library module and a
/// file with a `#[test]` a test file: the server checks each as `weir check --lib` does, needing
/// no `main`. A package file with neither is a binary entry, and a file in no package a program
/// of its own: each needs one, as `weir check` says (decision 11765).
#[test]
fn only_a_library_or_test_file_of_a_package_needs_no_main_over_the_protocol() {
    let pkg = Scratch::new("lsp-role-package");
    std::fs::write(pkg.join("weir.pkg"), "package demo\n").expect("write manifest");
    let lib_src = "pub fn helper() -> Int {\n    1\n}\n";
    let test_src = "#[test]\nfn one() {\n}\n";
    let app_src = "fn helper() -> Int {\n    1\n}\n";
    for (stem, src) in [("lib", lib_src), ("checks", test_src), ("app", app_src)] {
        std::fs::write(pkg.join(format!("{stem}.weir")), src).expect("write module");
        std::fs::write(pkg.join(format!("{stem}.iface")), "").expect("write iface");
    }
    let script = Scratch::new("lsp-role-script");
    std::fs::write(script.join("lib.weir"), lib_src).expect("write script");

    let mut client = LspClient::start(&[]);
    let uri = |dir: &Scratch, stem: &str| format!("file://{}", dir.join(stem).display());
    assert_needs_main(&mut client, &uri(&pkg, "lib.weir"), lib_src, false);
    assert_needs_main(&mut client, &uri(&pkg, "checks.weir"), test_src, false);
    assert_needs_main(&mut client, &uri(&pkg, "app.weir"), app_src, true);
    assert_needs_main(&mut client, &uri(&script, "lib.weir"), lib_src, true);
    assert_eq!(client.shutdown_and_exit(), 0);
}

const LABELS_SRC: &str = r#"fn main() -> Int {
    let n = 0;
    'outer: loop {
        'inner: while n < 10 {
            n = n +% 1;
            if n > 3 {
                break 'outer;
            }
            continue 'outer;
        }
        break 'outer;
    }
    n
}
"#;

/// A loop label is a declaration its `break`s and `continue`s use: references, highlights and
/// rename resolve it, from its name or its `'`, and a rename that would make a `continue` leave
/// another loop is refused.
#[test]
fn loop_labels_navigate_and_rename_over_the_protocol() {
    let prepare = obj([("prepareProvider", Json::Bool(true))]);
    let mut client = LspClient::start(&[("renameProvider", prepare)]);
    let uri = "file:///tmp/weir_lsp_labels.weir";
    client.open(uri, LABELS_SRC);
    let outer: Vec<(i64, i64)> = (0..4)
        .map(|n| needle_pos(LABELS_SRC, "'outer", n, 1))
        .collect();
    let quote = needle_pos(LABELS_SRC, "'outer", 2, 0);
    for at in [outer[2], quote] {
        let refs = references_params(uri, at.0, at.1, true);
        let refs = client.request("textDocument/references", refs);
        assert_eq!(starts(&refs), outer, "{at:?}: {refs:?}");
    }
    let highlights = client.request(
        "textDocument/documentHighlight",
        doc_pos(uri, outer[0].0, outer[0].1),
    );
    assert_eq!(starts(&highlights), outer, "{highlights:?}");
    let prepared = client.request("textDocument/prepareRename", doc_pos(uri, quote.0, quote.1));
    let placeholder =
        (prepared.get("result").and_then(|r| r.get("placeholder"))).and_then(Json::as_str);
    assert_eq!(placeholder, Some("outer"), "{prepared:?}");

    let captured = client.request("textDocument/rename", rename_params(uri, outer[2], "inner"));
    let why = refusal(&captured);
    assert!(
        why.starts_with("renaming `outer` to `inner` would"),
        "{why}"
    );
    client.notify("textDocument/didClose", doc_uri_params(uri));
    let want = LABELS_SRC.replace("'outer", "'top");
    assert_renames(
        &mut client,
        uri,
        LABELS_SRC,
        ("break 'outer", 7),
        "top",
        &want,
        "top: loop",
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The `(uri, start)` of each location `textDocument/references` lists from `at` in `uri`, the
/// declaration included, in order.
fn reference_sites(client: &mut LspClient, uri: &str, at: (i64, i64)) -> Vec<(String, (i64, i64))> {
    let refs = client.request(
        "textDocument/references",
        references_params(uri, at.0, at.1, true),
    );
    let mut sites: Vec<(String, (i64, i64))> = (result_arr(&refs).iter())
        .map(|l| {
            let uri = l.get("uri").and_then(Json::as_str).expect("uri");
            (uri.to_string(), range_start(l))
        })
        .collect();
    sites.sort_unstable();
    sites
}

/// References from a module file list what each open document importing it resolves to the
/// same declaration, not only what the module's own program does, each place once and by the
/// module's own URI though it is opened through a symlink the importer does not load it by;
/// also while an edit of the module has the importer re-analysed; a closed importer's are not
/// listed.
#[test]
fn references_from_a_module_reach_its_open_importers_over_the_protocol() {
    let dir = Scratch::new("lsp-importers");
    let util_src = "pub fn double(x: Int) -> Int { x +% x }\n";
    let main_src = "use util::double;\n\nfn main() -> Int { double(double(21)) }\n";
    std::fs::write(dir.join("util.weir"), util_src).expect("write util");
    std::fs::write(dir.join("main.weir"), main_src).expect("write main");
    std::os::unix::fs::symlink(dir.path(), dir.join("link")).expect("symlink");
    let main_uri = format!("file://{}", dir.join("main.weir").display());
    let util_uri = format!("file://{}", dir.join("link/util.weir").display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&main_uri, main_src);
    publish_to(&mut client, &main_uri, <[Json]>::is_empty);
    // Opening the module re-analyses its importer, which publishes again.
    client.open(&util_uri, util_src);
    publish_to(&mut client, &util_uri, |_| true);
    publish_to(&mut client, &main_uri, <[Json]>::is_empty);

    let decl = needle_pos(util_src, "double", 0, 0);
    let mut want: Vec<(String, (i64, i64))> = (0..3)
        .map(|n| (main_uri.clone(), needle_pos(main_src, "double", n, 0)))
        .collect();
    want.push((util_uri.clone(), decl));
    want.sort_unstable();
    assert_eq!(reference_sites(&mut client, &util_uri, decl), want);
    // Each edit of the module or of its importer has the importer analysed again: asked at once,
    // from the module whose own analysis is current or not, the answer waits for that analysis
    // rather than leaving the importer out.
    for round in 0..20 {
        let version = 2 + round / 2;
        match round % 2 {
            0 => client.change(&util_uri, version, &format!("{util_src}// {round}\n")),
            _ => client.change(&main_uri, version, &format!("{main_src}// {round}\n")),
        }
        let sites = reference_sites(&mut client, &util_uri, decl);
        assert_eq!(sites, want, "round {round}");
    }

    client.notify("textDocument/didClose", doc_uri_params(&main_uri));
    let own = vec![(util_uri.clone(), decl)];
    assert_eq!(reference_sites(&mut client, &util_uri, decl), own);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// References from any file list the uses of every open document importing the file that
/// declares the name, whichever file the position is in: from one importer, the other
/// importers' too, through an alias or a module path, whether the declaring file is open or
/// read from disk.
#[test]
fn references_reach_the_importers_of_the_declaring_file_over_the_protocol() {
    let dir = Scratch::new("lsp-declaring-importers");
    let files = [
        ("util", "pub fn double(x: Int) -> Int { x +% x }\n"),
        (
            "m1",
            "use util::double;\n\nfn main() -> Int { double(double(21)) }\n",
        ),
        (
            "m2",
            "use util::double as dbl;\n\nfn main() -> Int { dbl(1) }\n",
        ),
        ("m3", "use util;\n\nfn main() -> Int { util::double(3) }\n"),
    ];
    let uri = |stem: &str| format!("file://{}", dir.join(format!("{stem}.weir")).display());
    let mut client = LspClient::start(&NAV_CAPS);
    for (stem, src) in files {
        std::fs::write(dir.join(format!("{stem}.weir")), src).expect("write file");
    }
    for (stem, src) in &files[1..] {
        client.open(&uri(stem), src);
        publish_to(&mut client, &uri(stem), |_| true);
    }
    for round in ["util on disk", "util open"] {
        if round == "util open" {
            client.open(&uri("util"), files[0].1);
        }
        let sites = reference_sites(
            &mut client,
            &uri("m1"),
            needle_pos(files[1].1, "double(", 0, 0),
        );
        for (stem, needle) in [("m2", "dbl(1)"), ("m3", "double(3)")] {
            let src = files.iter().find(|f| f.0 == stem).expect("file").1;
            let site = (uri(stem), needle_pos(src, needle, 0, 0));
            assert!(sites.contains(&site), "{round}: {site:?} in {sites:?}");
        }
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A file that the document's program and an importer's name by two paths, one through a
/// symlink, is listed once, by the document's own path for it.
#[test]
fn references_name_each_file_once_across_a_symlink_over_the_protocol() {
    let dir = Scratch::new("lsp-symlink-names");
    let helper_src = "pub fn h() -> Int { 1 }\n";
    let util_src = "use helper::h;\n\npub fn double(x: Int) -> Int { x +% h() }\n";
    let main_src = "use util::double;\n\nfn main() -> Int { double(21) }\n";
    for (name, src) in [
        ("helper", helper_src),
        ("util", util_src),
        ("main", main_src),
    ] {
        std::fs::write(dir.join(format!("{name}.weir")), src).expect("write file");
    }
    std::os::unix::fs::symlink(dir.path(), dir.join("link")).expect("symlink");
    let linked = |name: &str| format!("file://{}", dir.join(format!("link/{name}.weir")).display());
    let main_uri = format!("file://{}", dir.join("main.weir").display());

    let mut client = LspClient::start(&NAV_CAPS);
    client.open(&linked("helper"), helper_src);
    client.open(&linked("util"), util_src);
    client.open(&main_uri, main_src);
    publish_to(&mut client, &main_uri, <[Json]>::is_empty);
    let call = needle_pos(util_src, "h()", 0, 0);
    let mut want = vec![
        (linked("helper"), needle_pos(helper_src, "h(", 0, 0)),
        (linked("util"), needle_pos(util_src, "h;", 0, 0)),
        (linked("util"), call),
    ];
    want.sort_unstable();
    assert_eq!(reference_sites(&mut client, &linked("util"), call), want);
    assert_eq!(client.shutdown_and_exit(), 0);
}

// ---------------------------------------------------------------- inlay hints, signature help

/// The `textDocument/inlayHint` params over the whole of `src`.
fn inlay_params(uri: &str, src: &str) -> Json {
    let end = lsp_pos(src.lines().count() as i64 + 1, 0);
    obj([
        ("textDocument", obj([("uri", text(uri))])),
        ("range", obj([("start", lsp_pos(0, 0)), ("end", end)])),
    ])
}

/// The hints of an inlay hint response, each as its position, label and left padding.
fn hints(res: &Json) -> Vec<((i64, i64), String, bool)> {
    let hint = |h: &Json| {
        let p = h.get("position").expect("position");
        let at = |k| p.get(k).and_then(Json::as_i64).expect("coordinate");
        let label = h.get("label").and_then(Json::as_str).expect("label");
        let pad = h.get("paddingLeft") == Some(&Json::Bool(true));
        ((at("line"), at("character")), label.to_string(), pad)
    };
    result_arr(res).iter().map(hint).collect()
}

/// A `let` written without a type shows its type after its name, one written with one shows
/// nothing; a closure passed for an `Fn` bound shows the row elaboration inferred for it where
/// a row is written, after its parameters; a closure that performs nothing shows none.
#[test]
fn inlay_hints_show_a_lets_type_and_a_closures_row_over_the_protocol() {
    let src = "fn apply<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E {\n    f.call(x)\n}\n\nfn main() with Panic {\n    let k = 3;\n    let y = apply(|x| x + k, 2);\n    let z: Int = apply(|x| x +% 1, y);\n}\n";
    let mut client = LspClient::start(&[("inlayHintProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_inlay.weir";
    client.open(uri, src);
    let res = client.request("textDocument/inlayHint", inlay_params(uri, src));
    let want = [
        (needle_pos(src, "k = 3", 0, 1), ": Int".to_string(), false),
        (
            needle_pos(src, "y = apply", 0, 1),
            ": Int".to_string(),
            false,
        ),
        (
            needle_pos(src, "|x| x + k", 0, 3),
            "with Panic".to_string(),
            true,
        ),
    ];
    assert_eq!(hints(&res), want, "{res:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The `textDocument/signatureHelp` answer at `at` of `uri`: its one signature's label, the
/// text of each parameter's label range in it, and the active parameter; `None` for `null`.
fn signature_at(
    client: &mut LspClient,
    uri: &str,
    at: (i64, i64),
) -> Option<(String, Vec<String>, i64)> {
    let res = client.request("textDocument/signatureHelp", doc_pos(uri, at.0, at.1));
    let result = res.get("result").expect("a result");
    if *result == Json::Null {
        return None;
    }
    let sigs = result
        .get("signatures")
        .and_then(Json::as_arr)
        .expect("signatures");
    let [sig] = sigs else {
        panic!("one signature: {res:?}")
    };
    let label = sig.get("label").and_then(Json::as_str).expect("label");
    let params = (sig
        .get("parameters")
        .and_then(Json::as_arr)
        .expect("parameters")
        .iter())
    .map(|p| {
        let range = p
            .get("label")
            .and_then(Json::as_arr)
            .expect("label offsets");
        let at = |i: usize| range[i].as_i64().expect("offset") as usize;
        label[at(0)..at(1)].to_string()
    })
    .collect();
    let active = result
        .get("activeParameter")
        .and_then(Json::as_i64)
        .expect("active");
    Some((label.to_string(), params, active))
}

/// Inside a call's argument list the callee's declaration with its row and `requires` and the
/// argument at the position, counted by the call's own commas; a nested call's own; a method
/// as its receiver's type declares it, the receiver counted; nothing outside a call.
#[test]
fn signature_help_follows_the_argument_over_the_protocol() {
    let src = "struct P { n: Int }\nstruct Q { n: Int }\n\nimpl P {\n    fn go(&self, by: Int) -> Int { self.n +% by }\n}\n\nimpl Q {\n    fn go(&self, a: Int, b: Int) -> Int { self.n +% a +% b }\n}\n\n/// Adds two numbers.\nfn add(a: Int, b: Int) -> Int with Panic requires a > 0 {\n    a + b\n}\n\nfn main() with Panic {\n    let p = P { n: 1 };\n    let q = Q { n: 2 };\n    let s = add(1, add(2, p.go(3)));\n    let t = q.go(4, 5);\n}\n";
    let triggers = Json::Arr(vec![text("("), text(",")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("signatureHelpProvider", provider)]);
    let uri = "file:///tmp/weir_lsp_signature.weir";
    client.open(uri, src);
    let add = "fn add(a: Int, b: Int) -> Int with Panic requires a > 0".to_string();
    let add_params = vec!["a: Int".to_string(), "b: Int".to_string()];
    let at = |needle, delta| needle_pos(src, needle, 0, delta);
    let first = signature_at(&mut client, uri, at("add(1", 4));
    assert_eq!(first, Some((add.clone(), add_params.clone(), 0)));
    let second = signature_at(&mut client, uri, at("add(2", 0));
    assert_eq!(second, Some((add.clone(), add_params.clone(), 1)));
    let nested = signature_at(&mut client, uri, at("add(2", 4));
    assert_eq!(nested, Some((add, add_params, 0)));
    let p_go = signature_at(&mut client, uri, at("p.go(3", 5));
    let p_params = vec!["&self".to_string(), "by: Int".to_string()];
    assert_eq!(
        p_go,
        Some(("fn go(&self, by: Int) -> Int".to_string(), p_params, 1))
    );
    let q_go = signature_at(&mut client, uri, at("q.go(4, 5", 8));
    let q_label = "fn go(&self, a: Int, b: Int) -> Int".to_string();
    assert_eq!(q_go.map(|(l, _, a)| (l, a)), Some((q_label, 2)));
    assert_eq!(signature_at(&mut client, uri, at("let t", 0)), None);
    assert_eq!(signature_at(&mut client, uri, at("add(1", 3)), None);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The `textDocument/inlayHint` params over lines `first..=last` of `uri`.
fn inlay_lines(uri: &str, first: i64, last: i64) -> Json {
    obj([
        ("textDocument", obj([("uri", text(uri))])),
        (
            "range",
            obj([("start", lsp_pos(first, 0)), ("end", lsp_pos(last + 1, 0))]),
        ),
    ])
}

/// While a buffer does not elaborate, a hint is kept only where the edit left its whole `let`
/// unchanged: renaming the binder and replacing the head of its initializer in one edit leaves
/// no hint on the new binder, though the old `let`'s initializer ends where the new one does.
#[test]
fn a_stale_inlay_hint_needs_its_whole_let_unchanged() {
    let old = "fn main() with Panic {\n    let k = 3;\n    let x = k > 2;\n    let w = x;\n}\n";
    let mut client = LspClient::start(&[("inlayHintProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_inlay_stale.weir";
    client.open(uri, old);
    let res = client.request("textDocument/inlayHint", inlay_params(uri, old));
    let types: Vec<((i64, i64), String)> = (hints(&res).into_iter())
        .map(|(at, label, _)| (at, label))
        .collect();
    let want = |v: &[((i64, i64), &str)]| -> Vec<((i64, i64), String)> {
        v.iter().map(|(at, l)| (*at, l.to_string())).collect()
    };
    assert_eq!(
        types,
        want(&[((1, 9), ": Int"), ((2, 9), ": Bool"), ((3, 9), ": Bool")])
    );
    let new = old.replace("let x = k > 2;", "let y = 2;");
    client.change(uri, 2, &new);
    let res = client.request("textDocument/inlayHint", inlay_params(uri, &new));
    let types: Vec<((i64, i64), String)> = (hints(&res).into_iter())
        .map(|(at, label, _)| (at, label))
        .collect();
    assert_eq!(types, want(&[((1, 9), ": Int"), ((3, 9), ": Bool")]));
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Inlay hint requests for different ranges of one document are each answered: a client asks
/// for every range it shows at once.
#[test]
fn inlay_hints_for_two_ranges_are_both_answered() {
    let src = "fn main() with Panic {\n    let a = 1;\n    let b = 2;\n    let c = 3;\n    let d = 4;\n}\n";
    let mut client = LspClient::start(&[("inlayHintProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_inlay_ranges.weir";
    client.open(uri, src);
    let first = client.send_request("textDocument/inlayHint", inlay_lines(uri, 1, 2));
    let second = client.send_request("textDocument/inlayHint", inlay_lines(uri, 3, 4));
    let mut answers: HashMap<i64, Json> = HashMap::new();
    while answers.len() < 2 {
        let msg = client.recv();
        if let Some(id) = msg.get("id").and_then(Json::as_i64)
            && msg.get("method").is_none()
        {
            answers.insert(id, msg);
        }
    }
    let lines = |id: &Json| -> Vec<i64> {
        let res = &answers[&id.as_i64().expect("id")];
        hints(res).into_iter().map(|((l, _), ..)| l).collect()
    };
    assert_eq!(lines(&first), [1, 2]);
    assert_eq!(lines(&second), [3, 4]);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// While a buffer does not elaborate: a hint and a callee the edit left unchanged are read off
/// the last text that did, a changed closure or `let` has none, a range keeps out what is
/// outside it, and a closure in a row-generic function shows its row once, the function's row
/// stand-in by the name it is written with.
#[test]
fn inlay_hints_and_signature_help_follow_an_edit_over_the_protocol() {
    let src = "fn apply<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E {\n    f.call(x)\n}\n\nfn outer<G: Fn(Int) -> Int>(g: G) -> Int with G::E, Panic {\n    apply(|x| g.call(x) + 1, 2)\n}\n\nfn main() with Panic {\n    let k = apply(|x| x + 1, 3);\n    let a = apply(|x| x + k, 1);\n    let b = apply(|x| x * k, 2);\n}\n";
    let mut client = LspClient::start(&[("inlayHintProvider", Json::Bool(true))]);
    let uri = "file:///tmp/weir_lsp_inlay_edit.weir";
    client.open(uri, src);
    let res = client.request("textDocument/inlayHint", inlay_lines(uri, 5, 5));
    let at = |src: &str, needle, delta| needle_pos(src, needle, 0, delta);
    let outer = vec![(
        at(src, "|x| g.call", 3),
        "with Panic, G::E".to_string(),
        true,
    )];
    assert_eq!(hints(&res), outer, "{res:?}");

    let broken = src.replace("x * k, 2", "x * k +, 2");
    client.change(uri, 2, &broken);
    let res = client.request("textDocument/inlayHint", inlay_lines(uri, 10, 11));
    let want = vec![
        (at(&broken, "a = ", 1), ": Int".to_string(), false),
        (at(&broken, "|x| x + k", 3), "with Panic".to_string(), true),
    ];
    assert_eq!(hints(&res), want, "{res:?}");
    let apply = "fn apply<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E".to_string();
    let sig = signature_at(&mut client, uri, at(&broken, "apply(|x| x + k", 6));
    assert_eq!(sig.map(|(l, _, a)| (l, a)), Some((apply, 0)));
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Typing a new call into a buffer that no longer parses: the callee, which the last text that
/// elaborated does not have at its place, is found by its name there, a method among those of
/// its receiver's type.
#[test]
fn signature_help_while_typing_a_call_over_the_protocol() {
    let base = "/// Adds.\nfn add(a: Int, b: Int) -> Int { a +% b }\n\nstruct P { n: Int }\nstruct Q { n: Int }\n\nimpl P {\n    fn go(&self, by: Int, k: Int) -> Int { self.n +% by +% k }\n}\n\nimpl Q {\n    fn go(&self, a: Int) -> Int { self.n +% a }\n}\n\nfn main() {\n    let p = P { n: 1 };\n    let q = Q { n: 2 };\n    let z = 0;\n    TYPED\n    let y = z;\n}\n";
    let mut client = LspClient::start(&[]);
    let uri = "file:///tmp/weir_lsp_signature_typing.weir";
    client.open(uri, &base.replace("TYPED", ""));
    client.next_publish();
    let add = "fn add(a: Int, b: Int) -> Int";
    let p_go = "fn go(&self, by: Int, k: Int) -> Int";
    let q_go = "fn go(&self, a: Int) -> Int";
    let typing = [
        ("add(", add, 0),
        ("add(1, ", add, 1),
        ("p.go(", p_go, 1),
        ("p.go(1, ", p_go, 2),
        ("q.go(", q_go, 1),
        ("add(1, p.go(2, ", p_go, 2),
    ];
    for (version, (typed, label, active)) in (2..).zip(typing) {
        let src = base.replace("TYPED", typed);
        client.change(uri, version, &src);
        // The typed line's call, not `fn add(`.
        let at = needle_pos(&src, &format!("    {typed}\n"), 0, 4 + typed.len());
        let sig = signature_at(&mut client, uri, at).map(|(l, _, a)| (l, a));
        assert_eq!(sig, Some((label.to_string(), active)), "{typed:?}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A client that takes `workspace/inlayHint/refresh` is told to ask again once a module's edit
/// re-checks a document that loads it.
#[test]
fn a_modules_edit_refreshes_its_importers_inlay_hints() {
    let dir = Scratch::new("lsp-inlay-refresh");
    let util_src = "pub fn double(x: Int) -> Int { x +% x }\n";
    let util_path = dir.join("util.weir");
    std::fs::write(&util_path, util_src).expect("write util");
    let main_src = "use util::double;\n\nfn main() -> Int {\n    let n = double(21);\n    n\n}\n";
    let main_path = dir.join("main.weir");
    std::fs::write(&main_path, main_src).expect("write main");
    let main_uri = format!("file://{}", main_path.display());
    let util_uri = format!("file://{}", util_path.display());
    let refresh = obj([("refreshSupport", Json::Bool(true))]);
    let caps = obj([("workspace", obj([("inlayHint", refresh)]))]);
    let mut client = LspClient::start_with(obj([("capabilities", caps)]), &[]);
    client.open(&main_uri, main_src);
    client.next_publish();
    let refreshed = |client: &mut LspClient| loop {
        let msg = client.recv();
        if msg.get("method").and_then(Json::as_str) == Some("workspace/inlayHint/refresh") {
            break msg.get("id").cloned().expect("a request's id");
        }
    };
    client.open(&util_uri, &util_src.replace("x +% x", "x +% x +% 0"));
    let first = refreshed(&mut client);
    client.change(&util_uri, 2, &util_src.replace("x +% x", "x +% x +% 1"));
    let second = refreshed(&mut client);
    assert_ne!(first, second);
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A buffer no text of which has elaborated has no hints and no signature, and says so: an
/// empty list and `null`, not an error.
#[test]
fn a_buffer_that_never_elaborated_answers_empty() {
    let src = "fn add(a: Int, b: Int) -> Int { a +% b }\n\nfn main() {\n    let k = add(1, \n";
    let mut client = LspClient::start(&[]);
    let uri = "file:///tmp/weir_lsp_never_elaborated.weir";
    client.open(uri, src);
    let res = client.request("textDocument/inlayHint", inlay_params(uri, src));
    assert_eq!(res.get("result"), Some(&Json::Arr(Vec::new())), "{res:?}");
    let at = needle_pos(src, "add(1, ", 0, 7);
    let res = client.request("textDocument/signatureHelp", doc_pos(uri, at.0, at.1));
    assert_eq!(res.get("result"), Some(&Json::Null), "{res:?}");
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A function whose elaboration fails on a type inference left unsettled (`S-Type`): a heap
/// whose element type no use fixes; beside it a handler that lowers clean.
const UNSETTLED_SRC: &str = r#"use std::heap::BinaryHeap;

effect Count {
    fn bump() -> Int;
}

handler Counter(n: Int) for Count {
    fn bump() {
        self.n
    }
}

fn id<T>(x: T) -> T {
    x
}

fn pass<T>(f: fn(T) -> T) -> fn(T) -> T {
    f
}

fn thr<E>(e: E) -> Int with Throw<E> {
    throw(e)
}

fn keep<T, E>(f: fn(T) -> Int with Throw<E>) -> fn(T) -> Int with Throw<E> {
    f
}

fn main() with Alloc {
    let h = BinaryHeap::new();
    let n = Some(h.len());
h.len();
    let f = pass(id);
    let t = keep(thr);
    if h.is_empty() {
        // nothing to pop yet
        let m = 1;
    }
    let c = with Counter(0) { bump() };
    let g = id(BinaryHeap::new());
    g.len();
    let k = match 1 {
        _ => BinaryHeap::new(),
    };
    k.len();
}
"#;

/// While a function does not elaborate, hover shows each local the type its inference had
/// settled, `_` for what it had not (surface.md §8 "Partial types"), and nothing where the
/// program, once it elaborates, shows nothing; the diagnostic is unchanged.
#[test]
fn hover_shows_partial_types_of_a_failing_function_over_the_protocol() {
    let uri = "file:///tmp/lsp-partial-hover.weir";
    let mut client = LspClient::start(&NAV_CAPS);
    client.open(uri, UNSETTLED_SRC);
    let published = client.next_publish();
    let codes: Vec<_> = publish_diags(&published)
        .iter()
        .filter_map(code_of)
        .collect();
    assert!(codes.contains(&"S-Type"), "{published:?}");
    let mut hover = |needle: &str, delta: usize| {
        let (line, character) = needle_pos(UNSETTLED_SRC, needle, 0, delta);
        let res = client.request("textDocument/hover", doc_pos(uri, line, character));
        hover_value(&res).to_string()
    };
    let block = |code: &str| format!("```weir\n{code}\n```");
    assert_eq!(hover("let h", 4), block("h: BinaryHeap<_>"), "its binder");
    assert_eq!(hover("h.len", 0), block("h: BinaryHeap<_>"), "a use");
    assert_eq!(
        hover("let n", 4),
        block("n: Option<usize>"),
        "a whole initializer"
    );
    assert_eq!(
        hover("len())", 4),
        block("usize"),
        "the innermost expression"
    );
    assert_eq!(
        hover("len())", 5),
        block("Option<usize>"),
        "past the inner expression's end"
    );
    assert_eq!(
        hover("\nh.len()", 7),
        block("usize"),
        "at the line's first byte"
    );
    assert_eq!(hover("let f", 4), block("f: fn(_) -> _"), "in a `fn` type");
    assert_eq!(
        hover("let t", 4),
        block("t: fn(_) -> Int with Throw<_>"),
        "in a row"
    );
    assert_eq!(
        hover("h.is_empty", 0),
        block("h: BinaryHeap<_>"),
        "in a condition"
    );
    assert_eq!(hover("nothing to pop", 2), "", "a comment in a block");
    assert_eq!(hover("let m", 1), "", "a `let` in a block");
    assert_eq!(hover("self.n", 0), block("Int"), "a clean clause's `self`");
    assert_eq!(
        hover("let g", 4),
        block("g: BinaryHeap<_>"),
        "through a generic call"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// Completion after `k.` in a buffer that does not parse lists the methods of the type the last
/// text's inference had settled for `k`, though that text did not elaborate: `k`'s initializer
/// is a `match` whose type only inference knows, which the declarations alone do not give.
#[test]
fn completion_reads_partial_types_of_a_failing_function_over_the_protocol() {
    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    let uri = "file:///tmp/lsp-partial-completion.weir";
    client.open(uri, UNSETTLED_SRC);
    let published = client.next_publish();
    assert!(!publish_diags(&published).is_empty(), "{published:?}");
    let src = UNSETTLED_SRC.replace("    k.len();", "    k.");
    client.change(uri, 2, &src);
    let members = completions(&mut client, uri, needle_pos(&src, "    k.", 0, 6));
    assert_eq!(
        labelled(&members, "len"),
        (2, "pub fn len(&self) -> usize"),
        "{members:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A text whose program fails after lowering (here in drop elaboration, `S-Unwind`) has no
/// types at all, partial or checked: completion in it reads the last text that had them, as in
/// a text that does not parse.
#[test]
fn completion_falls_back_past_a_program_failing_after_lowering_over_the_protocol() {
    let triggers = Json::Arr(vec![text("."), text(":")]);
    let provider = obj([("triggerCharacters", triggers)]);
    let mut client = LspClient::start(&[("completionProvider", provider)]);
    let uri = "file:///tmp/lsp-typed-fallback.weir";
    let checked = "use std::heap::BinaryHeap;\n\nfn main() with Alloc {\n    let k = match 1 {\n        _ => BinaryHeap::new(),\n    };\n    k.push(1);\n}\n";
    client.open(uri, checked);
    let published = client.next_publish();
    assert!(publish_diags(&published).is_empty(), "{published:?}");
    let unwinds = "\nstruct S { v: Int } drop { event(\"drop\") }\nfn consume(s: S) -> Int { s.v }\nfn take_fn(f: fn() -> Int, x: Int) -> Int { f() +% x }\nfn fail() -> Int with Throw { throw(\"err\") }\nfn run() -> Int with Throw {\n    let a = S { v: 1 };\n    take_fn(|| -> Int { consume(a) }, fail())\n}\n";
    let src = format!("{checked}{unwinds}");
    client.change(uri, 2, &src);
    let published = client.next_publish();
    let codes: Vec<_> = (publish_diags(&published).iter())
        .filter_map(code_of)
        .collect();
    assert_eq!(codes, ["S-Unwind"], "{published:?}");
    let members = completions(&mut client, uri, needle_pos(&src, "k.push", 0, 2));
    assert_eq!(
        labelled(&members, "len"),
        (2, "pub fn len(&self) -> usize"),
        "{members:?}"
    );
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// The type `query::editor_type` gives the span `text` (its `nth` occurrence in `src`) in `an`.
fn type_of_span(an: &Analysis, src: &str, text: &str, nth: usize) -> Option<String> {
    let lo = src.match_indices(text).nth(nth).expect(text).0 as u32;
    let hi = lo + text.len() as u32;
    weir::query::editor_type(an, an.entry_file(), lo, Some(hi), None).flatten()
}

/// What an editor shows at a `let`'s initializer is the value of the expression written there
/// (`surface::Values`), never another Core W expression elaboration made at its span: a `?`'s
/// error arm (`!`), its conversion, a slice's synthesized bounds (`usize`).
#[test]
fn editor_type_of_a_span_is_the_written_expressions_value() {
    let opt = "\
use std::env::{arg};

fn port() -> Option<Int> with Alloc, Env {
    let a = arg(0)?;
    let p = a.parse_int().ok()?;
    Some(p)
}

fn main() with Alloc, Env { port(); }
";
    let an = Analysis::load("values_option.weir", opt, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(
        type_of_span(&an, opt, "arg(0)?", 0).as_deref(),
        Some("std::buf::Buf<u8>")
    );
    assert_eq!(
        type_of_span(&an, opt, "a.parse_int().ok()?", 0).as_deref(),
        Some("Int")
    );

    let res = "\
struct E {}
enum F { from Wrap(E) }

fn g() -> Result<Int, E> { Ok(1) }
fn h() -> Result<Bool, F> {
    let x = g()?;
    Ok(x > 0)
}
fn k() -> Result<Bool, E> {
    let y = g()?;
    Ok(y > 0)
}

fn main() { h(); k(); }
";
    let an = Analysis::load("values_result.weir", res, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(type_of_span(&an, res, "g()?", 0).as_deref(), Some("Int"));
    assert_eq!(type_of_span(&an, res, "g()?", 1).as_deref(), Some("Int"));

    let slice = "\
use std::buf::{Buf};

fn main() with Alloc {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    let s = &v[..];
    let n = s.len();
}
";
    let an = Analysis::load("values_slice.weir", slice, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(
        type_of_span(&an, slice, "&v[..]", 0).as_deref(),
        Some("&{self[lo..hi]} [Int]")
    );
}

/// A discarded value's implicit drop (`Destroy`, `()`) and the adapter a method call wraps its
/// receiver in (`&mut it`) share the span of the expression written there, whose type an
/// editor shows and completes from.
#[test]
fn editor_type_skips_drops_and_receiver_adapters_at_a_span() {
    use lsp::completion::{Checked, complete};
    let src = "\
use std::buf::{Buf};

fn main() with Alloc {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    v.clone();
    let n = v.iter().count();
}
";
    let an = Analysis::load("values_drop.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(
        type_of_span(&an, src, "v.clone()", 0).as_deref(),
        Some("Buf<Int> in heap")
    );
    assert_eq!(
        type_of_span(&an, src, "v.iter()", 0).as_deref(),
        Some("std::buf::BufIter<Int> in heap")
    );
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (buf, at) = cursor(&src.replace("    v.clone();", "    v.clone().$0"));
    let labels: Vec<String> = complete(Some(&checked), &buf, at)
        .into_iter()
        .map(|i| i.label.to_string())
        .collect();
    for m in ["push", "pop", "len"] {
        assert!(labels.iter().any(|l| l == m), "missing `{m}` in {labels:?}");
    }
}

/// A buffer whose lowering failed elsewhere answers at a span what the clean buffer answers,
/// as far as inference settled it (`surface::PartialTypes`, regions unspelled): the slice, not
/// its synthesized bounds; the cloned buffer, not its drop.
#[test]
fn editor_type_of_a_span_in_a_failed_buffer_is_the_clean_ones() {
    let clean = "\
use std::buf::{Buf};

fn main() with Alloc {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    let s = &v[..];
    v.clone();
    let n = s.len();
}
";
    let failed = clean.replace(
        "    let n = s.len();\n",
        "    let n = s.len();\n    let z = nosuch;\n",
    );
    let an = Analysis::load("values_clean.weir", clean, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let bad = Analysis::load("values_failed.weir", &failed, &FsLoader, server_load());
    assert!(bad.program().is_err());
    for text in ["&v[..]", "v.clone()"] {
        let want = type_of_span(&an, clean, text, 0).map(|t| t.replace(" in heap", ""));
        assert!(want.is_some(), "{text}");
        assert_eq!(type_of_span(&bad, &failed, text, 0), want, "{text}");
    }
}

/// In a buffer that does not elaborate, a function that lowered whole answers at a
/// comparison's operands their own types, never the borrows `t == *s` elaborates to at their
/// spans (`Eq::eq(&t, &*s)`): what lowering marked a surface expression's value ranks first in
/// the inference's types as in the check's (`surface::PartialTypes`).
#[test]
fn editor_type_of_a_compared_operand_in_a_failed_buffer_is_its_own() {
    let src = "\
use std::string::{String};

fn show(n: Int, s: &String) -> Bool with Alloc {
    let t = String::from_fmt(f\"{n}\");
    t == *s
}

fn main() -> Bool with Alloc {
    let z = nosuch;
    show(1, &String::new())
}
";
    let bad = Analysis::load("values_compare.weir", src, &FsLoader, server_load());
    assert!(bad.program().is_err());
    assert_eq!(type_of_span(&bad, src, "*s", 0).as_deref(), Some("String"));
}

/// A row-generic function's copy is relocated to the call instantiating it, every span of it
/// that call's (`SourceMap::copy_note`), its expressions typed over the generic function's own
/// parameters. In a buffer refused after the copies were made (a prelude name declared again),
/// the call answers its own type, `Int`, never the copy's `R` (`surface::PartialTypes`).
#[test]
fn editor_type_at_a_row_copys_call_in_a_failed_buffer_is_the_calls() {
    let src = "\
struct Layout {
    x: Int,
}

fn main() -> Int with Panic {
    let n = call(|| Panic.panic(\"x\"));
    n
}

fn call<R, F: Fn() -> R>(f: F) -> R with F::E {
    f()
}
";
    let bad = Analysis::load("values_copy.weir", src, &FsLoader, server_load());
    assert!(bad.program().is_err());
    assert_eq!(
        type_of_span(&bad, src, "call(|| Panic.panic(\"x\"))", 0).as_deref(),
        Some("Int")
    );
}

/// A `return` that leaves a live buffer binds its value before the buffer's drop, at the
/// `return`'s span: an editor shows that value's type there, never the `return`'s own `!`
/// (`surface::value_rank`, a type that is not `!` first).
#[test]
fn editor_type_at_a_return_past_a_drop_is_the_returned_values() {
    let src = "\
use std::buf::{Buf};

fn count(n: usize) -> usize with Alloc {
    let v: Buf<Int> = Buf::new();
    if n < 1 { return 0 };
    v.push(1);
    v.len()
}

fn main() -> usize with Alloc { count(2) }
";
    let an = Analysis::load("values_return.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(
        type_at_text(&an, src, "return 0", 0).as_deref(),
        Some("usize")
    );
}

/// The type `query::editor_type` gives a hover at the start of `text` (its `nth` occurrence in
/// `src`) in `an`.
fn type_at_text(an: &Analysis, src: &str, text: &str, nth: usize) -> Option<String> {
    let lo = src.match_indices(text).nth(nth).expect(text).0 as u32;
    weir::query::editor_type(an, an.entry_file(), lo, None, None).flatten()
}

/// A local bound by a pattern or a `for`, which declares no type, hovers as its first use; where
/// that use is an f-string hole it is the hole's expression, never the `formatted` call the
/// literal elaborates to at the hole's span.
#[test]
fn a_binder_first_used_in_an_f_string_hole_hovers_as_its_value_over_the_protocol() {
    let src = "\
use std::buf::{Buf};
use std::string::{println};

fn parse(n: Int) -> Result<Int, Int> {
    if n > 3 { Ok(n) } else { Err(n) }
}

fn main() with Alloc, Stdout {
    match parse(5) {
        Ok(v) => println(f\"value {v}\"),
        Err(e) => println(f\"error {e}\"),
    }
    let names: Buf<Int> = Buf::new();
    names.push(4);
    for x in names.iter() {
        println(f\"item {x}\");
    }
}
";
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/weir_lsp_hole_binders.weir";
    client.open(uri, src);
    let hover = |client: &mut LspClient, needle: &str| {
        let (line, col) = needle_pos(src, needle, 0, 0);
        let res = client.request("textDocument/hover", doc_pos(uri, line, col));
        hover_value(&res).to_string()
    };
    for needle in ["v)", "e)", "x in", "x}"] {
        let shown = hover(&mut client, needle);
        assert!(!shown.contains("Formatted"), "{needle}: {shown}");
        assert!(shown.contains("Int"), "{needle}: {shown}");
    }
    assert!(hover(&mut client, "x in").contains("x: &Int"));
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// What an editor shows at an expression the surface elaborates (an f-string's hole, the right
/// operand of a comparison the lowering borrows, a range receiver the lowering auto-refs, an
/// array literal's element) is the written expression's value, never the call, borrow, bound
/// or store elaboration builds at its span; completion after a range receiver offers the view's
/// members.
#[test]
fn editor_type_of_elaborated_sugar_is_the_written_expressions_value() {
    use lsp::completion::{Checked, complete};
    let src = "\
use std::buf::{Buf};

struct Node { items: Buf<u64> }

fn tail(s: &[u64]) -> usize with Panic {
    s[1..].len()
}

fn main() -> usize with Alloc, Panic {
    let names: Buf<Int> = Buf::new();
    let n = names.len();
    let msg = std::string::String::from_fmt(f\"{n} items, {n +% 1} more\");
    let name = \"abc\";
    let same = name == \"abd\";
    let b = [0u8; 6];
    let eq = &b[..] == b\"hello\\n\";
    let bytes = [1u8, 2u8];
    let a = [1u64, 2, 3, 4];
    let v: Buf<Node> = Buf::new();
    v.push(Node { items: Buf::new() });
    let m = a[1..].len();
    let k = v[0].items[1..].len();
    m +% k +% tail(&a[..]) +% msg.byte_len()
}
";
    let an = Analysis::load("values_sugar.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let hole = type_at_text(&an, src, "n} items", 0).expect("the hole is typed");
    assert!(!hole.contains("Formatted"), "{hole}");
    assert_eq!(
        type_at_text(&an, src, "n +% 1}", 0).as_deref(),
        Some("usize")
    );
    assert_eq!(type_of_span(&an, src, "\"abd\"", 0).as_deref(), Some("Str"));
    assert_eq!(
        type_of_span(&an, src, "b\"hello\\n\"", 0).as_deref(),
        Some("&[u8]")
    );
    assert_eq!(type_at_text(&an, src, "1u8", 0).as_deref(), Some("u8"));
    assert_eq!(type_at_text(&an, src, "2u8", 0).as_deref(), Some("u8"));
    for (text, want) in [
        ("s[1..]", "&{s[lo..hi]} [u64]"),
        ("a[1..]", "&{s[lo..hi]} [u64]"),
        ("v[0].items[1..]", "&{self[lo..hi]} [u64]"),
    ] {
        assert_eq!(
            type_of_span(&an, src, text, 0).as_deref(),
            Some(want),
            "{text}"
        );
    }
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let (buf, at) = cursor(&src.replace("a[1..].len()", "a[1..].$0len()"));
    let labels: Vec<String> = complete(Some(&checked), &buf, at)
        .into_iter()
        .map(|i| i.label.to_string())
        .collect();
    for m in ["len", "first", "iter"] {
        assert!(labels.iter().any(|l| l == m), "missing `{m}` in {labels:?}");
    }
    assert!(!labels.iter().any(|l| l == "checked_add"), "{labels:?}");
}

/// At a span no written expression has a value at (a pattern, an assignment's target), nothing
/// is marked, and the editor shows the first expression built there: the scrutinee's part the
/// pattern tests, the place before its old value's drop, never the match compiler's test or
/// continuation nor the drop.
#[test]
fn editor_type_at_patterns_and_assignment_targets_is_the_first_built() {
    let src = "\
struct Flags { a: Bool, b: Bool }

struct Win { n: usize, w: &[u32] }

fn classify(f: Flags) -> Int {
    match f {
        Flags { a: true, b: false } => 1,
        _ => 0,
    }
}

fn count(s: Win) -> usize {
    match s {
        Win { n, w: [_, _, ..] } => n,
        Win { n: _, w: _ } => 0,
    }
}

fn twice(f: Box<dyn Fn(Int) -> Int>) -> Box<dyn Fn(Int) -> Int> with Alloc {
    |x| f(f(x))
}

fn main() -> Int with Alloc {
    let step = dyn |x: Int| x +% 3;
    step = twice(step);
    let w = [1u32, 2];
    let c = count(Win { n: 2, w: &w[..] });
    classify(Flags { a: true, b: false }) +% step(1) +% c.wrap::<Int>()
}
";
    let an = Analysis::load("values_patterns.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(type_at_text(&an, src, "true", 0).as_deref(), Some("Bool"));
    assert_eq!(
        type_at_text(&an, src, "[_, _, ..]", 0).as_deref(),
        Some("&[u32]")
    );
    assert_eq!(
        type_at_text(&an, src, "step = twice", 0).as_deref(),
        Some("Box<dyn Fn(Int) -> Int> in heap")
    );
}

/// A call the check types more than once (`w.write_fmt(f"…")`, one expression typed as its
/// receiver's writer before its result settles) answers its last typing: completion after it
/// offers `Result`'s members, never the writer's.
#[test]
fn completion_after_a_call_typed_twice_is_its_settled_type() {
    use lsp::completion::{Checked, complete};
    let src = "\
use std::fs::{Fs, Dir};

pub fn fmt_script(dir: &Dir, a: &[u8], b: &[u8]) -> Int with Fs, Panic {
    let Ok(f) = dir.create(b\"out\") else { Panic.panic(\"create\") };
    let w = f.buffered();
    let failed = 0;
    if w.write_fmt(f\"{a}|{b}\").is_err() {
        failed += 1;
    };
    w.close().expect(\"close\");
    failed
}

fn main() -> Int {
    0
}
";
    let an = Analysis::load("values_twice.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    let call = "w.write_fmt(f\"{a}|{b}\")";
    assert_eq!(
        type_of_span(&an, src, call, 0).as_deref(),
        Some("Result<Unit, std::error::ErrorKind>")
    );
    let checked = Checked {
        an: &an,
        file: an.entry_file(),
        watch: None,
    };
    let edited = src.replace(&format!("{call}.is_err()"), &format!("{call}.$0is_err()"));
    let (buf, at) = cursor(&edited);
    let labels: Vec<String> = complete(Some(&checked), &buf, at)
        .into_iter()
        .map(|i| i.label.to_string())
        .collect();
    for m in ["is_err", "unwrap_or", "map_err"] {
        assert!(labels.iter().any(|l| l == m), "missing `{m}` in {labels:?}");
    }
    assert!(!labels.iter().any(|l| l == "write_all"), "{labels:?}");
}

/// A `for` binding hovers as what each step binds: a pattern's (`let p = __for;`, a `match` the
/// sugar builds at the pattern's span) and a chunk loop's binder (whose first read, the loop's
/// own `c.len()` test, is at the loop's span), never the loop's `Unit`.
#[test]
fn for_bindings_hover_as_their_element_over_the_protocol() {
    let src = "\
use std::buf::{Buf};

struct Pt: copy {
    x: Int,
    y: Int,
}

fn main() -> Int with Alloc, Panic {
    let s = 0;
    let ps: Buf<Pt> = Buf::new();
    ps.push(Pt { x: 3, y: 4 });
    for Pt { x: px, y: py } in &ps { s += *px * *py; }
    let ts: Buf<(Int, Int)> = Buf::new();
    ts.push((1, 2));
    for (l, k) in ts.iter() { s += *l + *k; }
    let keys = [0u64, 1u64, 2u64, 3u64, 4u64, 5u64];
    let t = 0u64;
    for c in keys.chunks_exact(4) {
        t +%= Simd::<u64, 4>::load(c, 0).reduce_wrapping_add();
    }
    s +% t.wrap::<Int>()
}
";
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/weir_lsp_for_bindings.weir";
    client.open(uri, src);
    for (needle, want) in [
        ("Pt { x: px", "Pt { x: px, y: py }: &Pt"),
        ("(l, k)", "(l, k): &(Int, Int)"),
        ("c in", "c: &{s[lo..hi]} [u64]"),
    ] {
        let (line, col) = needle_pos(src, needle, 0, 0);
        let res = client.request("textDocument/hover", doc_pos(uri, line, col));
        let shown = hover_value(&res);
        assert!(shown.contains(want), "{needle}: {shown}");
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

#[test]
fn scoped_installs_and_lockstep_views_over_the_protocol() {
    let src = "effect Log { fn put(x: u8); }
handler Sink for Log { fn put(_x) {} }
fn emit(s: &[u8]) {
    let [tag @ ..[1], data @ ..] = s else { return };
    with log = Sink;
    for i in 0.., byte in data {
        if *byte in 0..=9 && i < tag.len() { log.put(*byte) }
    }
    with inner = Sink { inner.put(0) }
}
fn main() { emit(b\"ID\") }
";
    let mut client = LspClient::start(&NAV_CAPS);
    let uri = "file:///tmp/weir_lsp_header.weir";
    client.open(uri, src);
    for (needle, want) in [
        ("log =", "with log = Sink"),
        ("log.put", "with log = Sink"),
        ("inner.put", "with inner = Sink"),
        ("data @", "data: &[u8]"),
        ("data {", "data: &[u8]"),
        ("byte in 0", "byte: &{s[i]} u8"),
        ("tag.len", "tag: &[u8]"),
    ] {
        let (line, col) = needle_pos(src, needle, 0, 0);
        let res = client.request("textDocument/hover", doc_pos(uri, line, col));
        assert_eq!(
            hover_value(&res),
            format!("```weir\n{want}\n```"),
            "{needle}"
        );
    }
    for (i, (name, use_site)) in [
        ("log", "log.put"),
        ("inner", "inner.put"),
        ("data", "data {"),
        ("byte", "byte in 0"),
    ]
    .into_iter()
    .enumerate()
    {
        assert_renames(
            &mut client,
            &format!("file:///tmp/weir_lsp_install_{i}.weir"),
            src,
            (use_site, 0),
            "output",
            &src.replace(name, "output"),
            "output",
        );
    }
    assert_eq!(client.shutdown_and_exit(), 0);
}

/// A borrowed range scrutinee (`match &arr[1..]`) is the view the range makes, never the end
/// its lowering synthesizes.
#[test]
fn editor_type_of_a_borrowed_range_scrutinee_is_its_view() {
    let src = "\
fn main() -> Int with Panic {
    let arr = [1u32, 2, 3, 4];
    let a = match &arr[1..] {
        [x, ..] => *x,
        _ => 0,
    };
    a.wrap::<Int>()
}
";
    let an = Analysis::load("values_scrutinee.weir", src, &FsLoader, server_load());
    assert!(an.report().is_ok(), "{:?}", an.program().err());
    assert_eq!(
        type_of_span(&an, src, "arr[1..]", 0).as_deref(),
        Some("&{s[lo..hi]} [u32]")
    );
}
