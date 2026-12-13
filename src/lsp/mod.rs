//! Language Server Protocol (JSON-RPC 2.0 over stdio) for `.w` and `.weir` files.
//!
//! Threads: a reader framing stdin, a writer framing stdout, the request loop, the diagnostics
//! worker, and a query thread per request that needs an analysis built or a check run; all but
//! the first two run on `STACK_BYTES` stacks, as the CLI does. The request loop never analyses:
//! it answers lifecycle, symbols and formatting itself, navigation from an analysis already
//! built, and cancels a query when a later message makes it moot. `exit` joins no thread: the
//! process ends with them.
//!
//! This file is the request loop (L-Phase), the open documents it keeps (L-Doc, `DocEntry`, and
//! `OverlayLoader`, which loads modules from them) and the requests it hands to query threads
//! (L-Ticket). Below it: `protocol` (framing, JSON-RPC, URIs) and `text` (positions and edits);
//! `cache` (the analyses every thread shares, L-Cache) and `worker` (the diagnostics publisher,
//! L-Worker); the request families `hover`, `nav`, `symbols`, `edits`, `completion`, `rename`,
//! `inlay` and `signature`.
#![expect(
    clippy::disallowed_methods,
    reason = "the language server runs natively (`weir lsp`), never in the playground's engine"
)]

use std::collections::HashMap;
use std::io::{self, BufReader};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, mpsc};

use crate::check::Watch;
use crate::json::Json;
use crate::package;
use crate::surface::Loader;
use crate::syntax::FileId;
use crate::{Analysis, STACK_BYTES, panic_message};

mod cache;
pub mod completion;
mod decl;
mod edits;
mod hover;
mod inlay;
mod modules;
mod nav;
mod protocol;
mod reads;
mod rename;
mod signature;
mod symbols;
mod text;
mod typing;
mod units;
mod worker;

use cache::{OpenRead, Settled, Shared, analysis_of, elaborated, lock, package_modules};
use edits::{code_actions_on, formatting_on};
use hover::hover_on;
use nav::navigate;
use protocol::{
    CONTENT_MODIFIED, INTERNAL_ERROR, INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, Outbox,
    PARSE_ERROR, REQUEST_CANCELLED, REQUEST_FAILED, SERVER_NOT_INITIALIZED, internal_error,
    send_error, send_response, uri_to_path,
};
pub use protocol::{Frame, MAX_FRAME, read_message, write_message};
use symbols::document_symbols;
use text::Lines;
use worker::{WorkerMsg, WorkerState};

/// Runs the LSP server over stdin and stdout until `exit` or EOF; returns `true` on clean exit
/// (`shutdown` preceded `exit`, or the end of input). A panic of the request loop goes on
/// unwinding here, after the writer has sent everything queued before it.
pub fn serve() -> bool {
    let (in_tx, in_rx) = mpsc::channel::<InMsg>();
    let (out, out_rx) = Outbox::new();

    let reader_handle = std::thread::Builder::new()
        .name("weir-lsp-reader".into())
        .spawn(move || {
            let stdin = io::stdin();
            let mut reader = BufReader::new(stdin.lock());
            loop {
                let msg = match read_message(&mut reader) {
                    Ok(Some(Frame::Body(body))) => InMsg::Message(body),
                    Ok(Some(Frame::Rejected(why))) => InMsg::Rejected(why),
                    Ok(None) => InMsg::Eof,
                    Err(e) => InMsg::FrameError(e.to_string()),
                };
                let last = matches!(msg, InMsg::Eof | InMsg::FrameError(_));
                if in_tx.send(msg).is_err() || last {
                    break;
                }
            }
        })
        .expect("spawn lsp reader");

    let writer_handle = std::thread::Builder::new()
        .name("weir-lsp-writer".into())
        .spawn(move || {
            let stdout = io::stdout();
            let mut writer = stdout.lock();
            while let Ok(Some(msg)) = out_rx.recv() {
                write_message(&mut writer, &msg);
            }
        })
        .expect("spawn lsp writer");

    let server = {
        let out = out.clone();
        std::thread::Builder::new()
            .name("weir-lsp".into())
            .stack_size(STACK_BYTES)
            .spawn(move || run_server(in_rx, out))
            .expect("spawn lsp request loop")
    };
    let outcome = server.join();
    // The workers may still hold senders: closing the queue ends the writer after what it holds.
    out.close();
    let _ = writer_handle.join();
    drop(reader_handle);
    outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

enum InMsg {
    Message(String),
    /// A frame whose body was skipped (`Frame::Rejected`): the stream is still framed.
    Rejected(String),
    /// The stream is no longer framed, or could not be read.
    FrameError(String),
    Eof,
}

/// Spawns a thread that analyses, with the CLI's stack (`STACK_BYTES`).
fn spawn_analysis(name: &str, f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .name(name.into())
        .stack_size(STACK_BYTES)
        .spawn(f)
        .expect("spawn lsp analysis thread");
}

fn run_server(in_rx: mpsc::Receiver<InMsg>, out: Outbox) -> bool {
    let shared = Shared::default();
    let cancel = Arc::new(AtomicBool::new(false));
    let (work_tx, work_rx) = mpsc::channel::<WorkerMsg>();
    {
        let (out, cancel, shared) = (out.clone(), Arc::clone(&cancel), Arc::clone(&shared));
        spawn_analysis("weir-lsp-worker", move || {
            WorkerState::new(out).run(work_rx, cancel, shared)
        });
    }

    let mut server = Server {
        docs: Arc::default(),
        shared,
        next_seq: 0,
        work_tx,
        cancel,
        tickets: Vec::new(),
        out: out.clone(),
    };
    let mut phase = Phase::Uninitialized;

    while let Ok(in_msg) = in_rx.recv() {
        let msg = match in_msg {
            InMsg::Message(body) => body,
            InMsg::Rejected(why) => {
                send_error(&out, Json::Null, PARSE_ERROR, &why);
                continue;
            }
            InMsg::Eof => break,
            InMsg::FrameError(why) => {
                send_error(
                    &out,
                    Json::Null,
                    PARSE_ERROR,
                    &format!("invalid frame: {why}"),
                );
                break;
            }
        };
        let req = match Json::parse(&msg) {
            Ok(j) => j,
            Err(e) => {
                send_error(&out, Json::Null, PARSE_ERROR, &e.to_string());
                continue;
            }
        };
        let id = req.get("id").cloned();
        let Some(method) = req.get("method").and_then(Json::as_str) else {
            // A response to the server's own request (`window/workDoneProgress/create`): its
            // outcome changes nothing, as a client that refused a token ignores its progress.
            let response = req.get("result").is_some() || req.get("error").is_some();
            if let Some(id) = id
                && !response
            {
                send_error(&out, id, INVALID_REQUEST, "missing method");
            }
            continue;
        };
        let params = req.get("params").unwrap_or(&Json::Null);

        match (phase, method) {
            (_, "exit") => {}
            // LSP: before `initialize`, a request is an error and a notification is dropped.
            (Phase::Uninitialized, m) if m != "initialize" => {
                if let Some(id) = id {
                    send_error(
                        &out,
                        id,
                        SERVER_NOT_INITIALIZED,
                        "the server is not initialized",
                    );
                }
                continue;
            }
            (Phase::Running, "initialize") => {
                if let Some(id) = id {
                    send_error(
                        &out,
                        id,
                        INVALID_REQUEST,
                        "the server is already initialized",
                    );
                }
                continue;
            }
            // After `shutdown` only `exit` is served (requests are errors, notifications dropped).
            (Phase::ShutDown, _) => {
                if let Some(id) = id {
                    send_error(&out, id, INVALID_REQUEST, "the server is shut down");
                }
                continue;
            }
            _ => {}
        }
        match method {
            "initialize" => {
                let provides = [
                    "hoverProvider",
                    "definitionProvider",
                    "documentFormattingProvider",
                    "codeActionProvider",
                    "referencesProvider",
                    "documentSymbolProvider",
                    "documentHighlightProvider",
                ];
                let triggers = [".", ":"].map(|c| Json::Str(c.into())).to_vec();
                let completion = Json::obj([("triggerCharacters", Json::Arr(triggers))]);
                let rename = Json::obj([("prepareProvider", Json::Bool(true))]);
                let triggers = ["(", ","].map(|c| Json::Str(c.into())).to_vec();
                let signature = Json::obj([("triggerCharacters", Json::Arr(triggers))]);
                let capabilities = std::iter::once(("textDocumentSync", Json::Int(1)))
                    .chain(provides.map(|p| (p, Json::Bool(true))))
                    .chain([
                        ("completionProvider", completion),
                        ("renameProvider", rename),
                        ("inlayHintProvider", Json::Bool(true)),
                        ("signatureHelpProvider", signature),
                    ]);
                let res = Json::obj([
                    ("capabilities", Json::obj(capabilities)),
                    (
                        "serverInfo",
                        Json::obj([("name", Json::Str("weir".into()))]),
                    ),
                ]);
                if let Some(id) = id {
                    send_response(&out, id, res);
                }
                phase = Phase::Running;
                let client = ClientCaps::of(params);
                if client.progress {
                    let _ = server.work_tx.send(WorkerMsg::ShowProgress);
                }
                if client.inlay_refresh {
                    let _ = server.work_tx.send(WorkerMsg::RefreshInlayHints);
                }
                if client.related {
                    let _ = server.work_tx.send(WorkerMsg::RelatedInformation);
                }
            }
            "initialized" => {}
            "shutdown" => {
                phase = Phase::ShutDown;
                server.stop();
                if let Some(id) = id {
                    send_response(&out, id, Json::Null);
                }
            }
            "exit" => {
                server.stop();
                return phase == Phase::ShutDown;
            }
            "$/cancelRequest" => {
                if let Some(id) = params.get("id") {
                    server.moot(|t| t.id == *id, REQUEST_CANCELLED);
                }
            }
            "textDocument/didOpen" => {
                if let Some(td) = params.get("textDocument")
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                    && let Some(text) = td.get("text").and_then(Json::as_str)
                {
                    let version = td.get("version").and_then(Json::as_i64);
                    server.update_doc(uri, text.into(), version);
                    server.touched(uri);
                }
            }
            "textDocument/didChange" => {
                if let Some(td) = params.get("textDocument")
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                    && let Some(changes) = params.get("contentChanges").and_then(Json::as_arr)
                    && let Some(last) = changes.last()
                    && let Some(text) = last.get("text").and_then(Json::as_str)
                {
                    let version = td.get("version").and_then(Json::as_i64);
                    server.update_doc(uri, text.into(), version);
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = doc_uri(params) {
                    server.touched(uri);
                    let open = server.docs.get(uri);
                    let version = open.and_then(|d| d.version);
                    let text = match params.get("text").and_then(Json::as_str) {
                        Some(t) => Some(t.into()),
                        None => open.map(|d| Arc::clone(&d.text)),
                    };
                    if let Some(text) = text {
                        server.update_doc(uri, text, version);
                    }
                }
            }
            // The worker clears what the document's analysis published, in order with its own
            // publications (`WorkerState::unshow`).
            "textDocument/didClose" => {
                if let Some(uri) = doc_uri(params) {
                    server.close_doc(uri);
                }
            }
            "textDocument/hover" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::Hover(l, c));
                }
            }
            "textDocument/definition" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::Nav(NavAsk::Definition(l, c)));
                }
            }
            "textDocument/references" => {
                let include_decl = matches!(
                    (params.get("context")).and_then(|c| c.get("includeDeclaration")),
                    Some(Json::Bool(true))
                );
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    let ask = NavAsk::References(l, c, include_decl);
                    server.ask(id, uri, Ask::Nav(ask));
                }
            }
            "textDocument/documentHighlight" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::Nav(NavAsk::Highlight(l, c)));
                }
            }
            "textDocument/prepareRename" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::PrepareRename(l, c));
                }
            }
            "textDocument/rename" => {
                let new = params.get("newName").and_then(Json::as_str);
                let parsed = doc_pos(params).zip(new);
                if let Some((id, ((uri, l, c), new))) = request(&out, id, method, parsed) {
                    server.ask(id, uri, Ask::Rename(l, c, new.into()));
                }
            }
            "textDocument/documentSymbol" => {
                if let Some((id, uri)) = request(&out, id, method, doc_uri(params)) {
                    let d = server.docs.get(uri);
                    let res =
                        guarded(|| d.map_or(Json::Null, |d| document_symbols(&d.path, &d.text)));
                    answer_or_internal(&out, id, method, res);
                }
            }
            "textDocument/formatting" => {
                if let Some((id, uri)) = request(&out, id, method, doc_uri(params)) {
                    let d = server.docs.get(uri);
                    let res = guarded(|| d.map_or(Json::Null, |d| formatting_on(&d.path, &d.text)));
                    answer_or_internal(&out, id, method, res);
                }
            }
            "textDocument/codeAction" => {
                if let Some((id, (uri, s, e))) = request(&out, id, method, line_range(params)) {
                    server.ask(id, uri, Ask::CodeAction(s, e));
                }
            }
            "textDocument/completion" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::Completion(l, c));
                }
            }
            "textDocument/inlayHint" => {
                if let Some((id, (uri, s, e))) = request(&out, id, method, doc_range(params)) {
                    server.ask(id, uri, Ask::InlayHint(s, e));
                }
            }
            "textDocument/signatureHelp" => {
                if let Some((id, (uri, l, c))) = request(&out, id, method, doc_pos(params)) {
                    server.ask(id, uri, Ask::SignatureHelp(l, c));
                }
            }
            _ => {
                if let Some(id) = id {
                    send_error(
                        &out,
                        id,
                        METHOD_NOT_FOUND,
                        &format!("unknown method `{method}`"),
                    );
                }
            }
        }
    }

    // The input ended or lost its framing: clean only after `shutdown`.
    server.stop();
    phase == Phase::ShutDown
}

/// Where the protocol's lifecycle is: what the request loop serves.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    /// Before `initialize`: only `initialize` and `exit` are served.
    Uninitialized,
    Running,
    /// After `shutdown`: only `exit` is served.
    ShutDown,
}

/// Answers request `id` with `res`, or with an internal error when computing it panicked.
fn answer_or_internal(out: &Outbox, id: Json, method: &str, res: Result<Json, String>) {
    match res {
        Ok(res) => send_response(out, id, res),
        Err(panic) => {
            let msg = internal_error(&format!("answering {method}"), &panic);
            send_error(out, id, INTERNAL_ERROR, &msg);
        }
    }
}

/// The id and parsed parameters of request `id` (`None` for a notification); `None` too, after
/// answering an invalid-params error naming the request, when they did not parse.
fn request<T>(
    out: &Outbox,
    id: Option<Json>,
    method: &str,
    parsed: Option<T>,
) -> Option<(Json, T)> {
    let id = id?;
    match parsed {
        Some(p) => Some((id, p)),
        None => {
            let what = method.strip_prefix("textDocument/").unwrap_or(method);
            let msg = format!("invalid {what} params");
            send_error(out, id, INVALID_PARAMS, &msg);
            None
        }
    }
}

fn doc_uri(params: &Json) -> Option<&str> {
    params.get("textDocument")?.get("uri")?.as_str()
}

/// The document and the position (0-based line, UTF-16 column) a request names.
fn doc_pos(params: &Json) -> Option<(&str, u32, u32)> {
    let pos = params.get("position")?;
    let line = pos.get("line")?.as_u32()?;
    let col = pos.get("character")?.as_u32()?;
    Some((doc_uri(params)?, line, col))
}

/// The document and the first and last 0-based lines of the range a request names.
fn line_range(params: &Json) -> Option<(&str, u32, u32)> {
    let range = params.get("range")?;
    let start = range.get("start")?.get("line")?.as_u32()?;
    let end = range.get("end")?.get("line")?.as_u32()?;
    Some((doc_uri(params)?, start, end))
}

/// An LSP position: a 0-based line and a UTF-16 column.
type Pos = (u32, u32);

/// The document and the start and end positions of the range a request names.
fn doc_range(params: &Json) -> Option<(&str, Pos, Pos)> {
    let range = params.get("range")?;
    let at = |key| {
        let p = range.get(key)?;
        Some((p.get("line")?.as_u32()?, p.get("character")?.as_u32()?))
    };
    Some((doc_uri(params)?, at("start")?, at("end")?))
}

/// What the client says at `initialize` it supports of what the server would send unasked.
struct ClientCaps {
    /// `window.workDoneProgress`: the diagnostics worker reports its progress.
    progress: bool,
    /// `workspace.inlayHint.refreshSupport`: the worker asks for the inlay hints again once a
    /// module's edit re-checks a document that loads it.
    inlay_refresh: bool,
    /// `textDocument.publishDiagnostics.relatedInformation`: a diagnostic carries its notes and
    /// chain as related information.
    related: bool,
}

impl ClientCaps {
    fn of(params: &Json) -> ClientCaps {
        let caps = params.get("capabilities");
        let set = |path: &[&str]| {
            let at = path.iter().fold(caps, |j, k| j.and_then(|j| j.get(k)));
            at == Some(&Json::Bool(true))
        };
        ClientCaps {
            progress: set(&["window", "workDoneProgress"]),
            inlay_refresh: set(&["workspace", "inlayHint", "refreshSupport"]),
            related: set(&["textDocument", "publishDiagnostics", "relatedInformation"]),
        }
    }
}

/// `f`'s result, or the message of its panic: one analysis or query that panics is reported,
/// and the thread running it goes on serving.
fn guarded<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
        .map_err(|panic| panic_message(&*panic).to_string())
}

/// An open document: its path, canonical path (when it exists on disk), text and version, and
/// `seq`, which orders every text the server has seen.
#[derive(Clone)]
struct DocEntry {
    path: String,
    canon: Option<PathBuf>,
    text: Arc<str>,
    version: Option<i64>,
    seq: u64,
}

/// Loads module files from the open documents, else from disk; packages are found on disk, as
/// `Packages::of` finds them. It records what each load read (`Deps`).
struct OverlayLoader<'a> {
    docs: &'a HashMap<String, DocEntry>,
    read: Mutex<Vec<(PathBuf, OpenRead)>>,
}

/// The open document at `path`, named as it is or by its canonical path, with its URI.
fn open_at<'a>(
    docs: &'a HashMap<String, DocEntry>,
    path: &Path,
) -> Option<(&'a str, &'a DocEntry)> {
    let found = |(uri, d): (&'a String, &'a DocEntry)| (uri.as_str(), d);
    if let Some(open) = docs.iter().find(|(_, d)| Path::new(&d.path) == path) {
        return Some(found(open));
    }
    let canon = std::fs::canonicalize(path).ok()?;
    (docs.iter().find(|(_, d)| d.canon.as_ref() == Some(&canon))).map(found)
}

impl Loader for OverlayLoader<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        let open = open_at(self.docs, path);
        let mut read = self.read.lock().unwrap_or_else(|e| e.into_inner());
        read.push((
            path.to_path_buf(),
            open.map(|(u, d)| (u.to_string(), d.seq)),
        ));
        let open = open.map(|(_, d)| d);
        match open {
            Some(d) => Some(d.text.to_string()),
            None => std::fs::read_to_string(path).ok(),
        }
    }

    fn package(&self, dir: &Path) -> Option<crate::surface::PackageRoot> {
        package::root(dir)
    }
}

/// The user file of `an` that the document at `path` is: a surface entry or module file, or the
/// Core W file; the entry when the program loaded no file at `path`.
fn doc_file(an: &Analysis, path: &str) -> FileId {
    an.file_named(path).unwrap_or_else(|| an.entry_file())
}

/// What a request answered from an analysis asks.
#[derive(Clone)]
enum Ask {
    Hover(u32, u32),
    Completion(u32, u32),
    /// The start and end positions.
    InlayHint(Pos, Pos),
    SignatureHelp(u32, u32),
    /// The first and last line.
    CodeAction(u32, u32),
    Nav(NavAsk),
    PrepareRename(u32, u32),
    /// A position and the new name.
    Rename(u32, u32, String),
}

/// A request the navigation index answers: a position, and for references whether the
/// declaration is included.
#[derive(Clone, Copy)]
enum NavAsk {
    Definition(u32, u32),
    References(u32, u32, bool),
    Highlight(u32, u32),
}

impl Ask {
    /// The request's kind.
    fn kind(&self) -> &'static str {
        match self {
            Ask::Hover(..) => "hover",
            Ask::Completion(..) => "completion",
            Ask::InlayHint(..) => "inlayHint",
            Ask::SignatureHelp(..) => "signatureHelp",
            Ask::CodeAction(..) => "codeAction",
            Ask::Nav(NavAsk::Definition(..)) => "definition",
            Ask::Nav(NavAsk::References(..)) => "references",
            Ask::Nav(NavAsk::Highlight(..)) => "documentHighlight",
            Ask::PrepareRename(..) => "prepareRename",
            Ask::Rename(..) => "rename",
        }
    }

    /// Whether this request, made later on the same document, makes `earlier` moot: one of its
    /// kind, and for inlay hints one of the same range, since a client asks for each range it
    /// shows at once.
    fn supersedes(&self, earlier: &Ask) -> bool {
        match (self, earlier) {
            (Ask::InlayHint(s, e), Ask::InlayHint(s0, e0)) => (s, e) == (s0, e0),
            _ => self.kind() == earlier.kind(),
        }
    }
}

/// A request answered on a query thread of its own (`Server::ask`). The request loop cancels it
/// when a later message makes it moot, recording the error its answer carries; the thread drops
/// it once answered, which tells the loop it is done (`Server::moot`).
struct Ticket {
    id: Json,
    uri: String,
    ask: Ask,
    cancel: AtomicBool,
    /// The error code of the first reason it was cancelled for.
    code: AtomicI64,
}

impl Ticket {
    fn cancel(&self, code: i64) {
        let _ = (self.code).compare_exchange(0, code, Ordering::Relaxed, Ordering::Relaxed);
        self.cancel.store(true, Ordering::Release);
    }

    /// The error code answering it, once cancelled.
    fn cancelled(&self) -> Option<i64> {
        (self.cancel.load(Ordering::Acquire)).then(|| self.code.load(Ordering::Relaxed))
    }
}

/// The message of a cancelled request's error.
fn cancel_message(code: i64) -> &'static str {
    match code {
        CONTENT_MODIFIED => "the document changed",
        _ => "cancelled or superseded",
    }
}

/// The request loop's state: the open documents (shared copy-on-write with the query threads
/// reading them), what the analysis threads publish, the channel to the diagnostics worker and
/// its cancel flag, the requests still on query threads, and the writer's queue.
struct Server {
    docs: Arc<HashMap<String, DocEntry>>,
    shared: Shared,
    next_seq: u64,
    work_tx: mpsc::Sender<WorkerMsg>,
    cancel: Arc<AtomicBool>,
    tickets: Vec<Arc<Ticket>>,
    out: Outbox,
}

impl Server {
    /// Records `text` as `uri`'s latest and hands it to the worker, cancelling its current
    /// analysis and every request on `uri` (`ContentModified`).
    fn update_doc(&mut self, uri: &str, text: Arc<str>, version: Option<i64>) {
        self.next_seq += 1;
        let path = uri_to_path(uri);
        let entry = DocEntry {
            canon: std::fs::canonicalize(&path).ok(),
            path,
            text,
            version,
            seq: self.next_seq,
        };
        Arc::make_mut(&mut self.docs).insert(uri.to_string(), entry.clone());
        self.moot(|t| t.uri == uri, CONTENT_MODIFIED);
        // Sent before the cancel: the worker resets its cancel before reading its queue, so it
        // either reads this update or is cancelled after (`WorkerState::run`).
        let _ = self.work_tx.send(WorkerMsg::Update(uri.to_string(), entry));
        self.cancel.store(true, Ordering::Relaxed);
    }

    /// Tells the package listings that the file of `uri` was opened, saved or closed
    /// (`Published::touched`), its path made canonical outside the lock.
    fn touched(&self, uri: &str) {
        let path = PathBuf::from(uri_to_path(uri));
        let canon = std::fs::canonicalize(&path).ok();
        lock(&self.shared).touched(&path, canon.as_deref());
    }

    fn close_doc(&mut self, uri: &str) {
        Arc::make_mut(&mut self.docs).remove(uri);
        lock(&self.shared).close(uri);
        self.touched(uri);
        self.moot(|t| t.uri == uri, CONTENT_MODIFIED);
        let _ = self.work_tx.send(WorkerMsg::Close(uri.to_string()));
        self.cancel.store(true, Ordering::Relaxed);
    }

    /// Cancels every analysis and request; the worker stops at its next message. No thread is
    /// joined: `exit` ends the process whatever they are doing.
    fn stop(&mut self) {
        self.moot(|_| true, REQUEST_CANCELLED);
        let _ = self.work_tx.send(WorkerMsg::Stop);
        self.cancel.store(true, Ordering::Relaxed);
    }

    /// Cancels each request still on a query thread that `which` names, its answer the error
    /// `code`; forgets those already answered.
    fn moot(&mut self, which: impl Fn(&Ticket) -> bool, code: i64) {
        self.tickets.retain(|t| Arc::strong_count(t) > 1);
        for t in self.tickets.iter().filter(|t| which(t)) {
            t.cancel(code);
        }
    }

    /// Answers request `id`, `ask` on `uri`, superseding an earlier one there it makes moot
    /// (`Ask::supersedes`): navigation here when a thread has built the analysis of the
    /// document's text, else on a query thread of its own, against the documents as they are
    /// now; `null` when the document is not open.
    fn ask(&mut self, id: Json, uri: &str, ask: Ask) {
        self.moot(
            |t| t.uri == uri && ask.supersedes(&t.ask),
            REQUEST_CANCELLED,
        );
        let Some(doc) = self.docs.get(uri) else {
            return send_response(&self.out, id, Json::Null);
        };
        if let Ask::Nav(nav) = ask {
            let current = lock(&self.shared).current(uri, doc, &self.docs);
            if let Some((an, _)) = current {
                let res = guarded(|| navigate(nav, &an, doc, uri, &self.docs, &self.shared, None));
                // `None`: an importer's analysis is not built, which a query thread waits for.
                if !matches!(res, Ok(None)) {
                    let res = res.map(|r| r.map(Answer::Result));
                    return reply(&self.out, id, ask.kind(), res, None);
                }
            }
        }
        let ticket = Arc::new(Ticket {
            id,
            uri: uri.to_string(),
            ask,
            cancel: AtomicBool::new(false),
            code: AtomicI64::new(0),
        });
        self.tickets.push(Arc::clone(&ticket));
        let (docs, shared, out) = (
            Arc::clone(&self.docs),
            Arc::clone(&self.shared),
            self.out.clone(),
        );
        spawn_analysis("weir-lsp-query", move || {
            let res = guarded(|| answer(&ticket, &docs, &shared));
            let kind = ticket.ask.kind();
            reply(&out, ticket.id.clone(), kind, res, ticket.cancelled());
        });
    }
}

/// What a request is answered with: its result, or why the server refuses it, which the client
/// shows its user (`REQUEST_FAILED`).
enum Answer {
    Result(Json),
    Refused(String),
}

impl From<Result<Json, String>> for Answer {
    fn from(res: Result<Json, String>) -> Answer {
        match res {
            Ok(res) => Answer::Result(res),
            Err(why) => Answer::Refused(why),
        }
    }
}

/// Sends the answer `res` to request `id`, of kind `kind`: its result or refusal, the error
/// `cancelled` names when it was cancelled (`None`), or an internal error when it panicked.
fn reply(
    out: &Outbox,
    id: Json,
    kind: &str,
    res: Result<Option<Answer>, String>,
    cancelled: Option<i64>,
) {
    match res {
        Ok(Some(Answer::Result(res))) => send_response(out, id, res),
        Ok(Some(Answer::Refused(why))) => send_error(out, id, REQUEST_FAILED, &why),
        Ok(None) => {
            let code = cancelled.unwrap_or(REQUEST_CANCELLED);
            send_error(out, id, code, cancel_message(code));
        }
        Err(panic) => {
            let msg = internal_error(&format!("answering {kind}"), &panic);
            send_error(out, id, INTERNAL_ERROR, &msg);
        }
    }
}

/// `ticket`'s answer; `None` once it is cancelled.
fn answer(ticket: &Ticket, docs: &HashMap<String, DocEntry>, shared: &Shared) -> Option<Answer> {
    if ticket.cancelled().is_some() {
        return None;
    }
    let Some(doc) = docs.get(&ticket.uri) else {
        return Some(Answer::Result(Json::Null));
    };
    let watch = Watch {
        cancel: &ticket.cancel,
        progress: &|_| {},
    };
    let uri = ticket.uri.as_str();
    let analysis = || analysis_of(shared, uri, doc, docs, watch).map(|(an, _)| an);
    let res = match &ticket.ask {
        Ask::Hover(l, c) => hover_on(&*analysis()?, doc, *l, *c, watch)?,
        Ask::Completion(l, c) => {
            completion_on(&analysis()?, doc, docs, uri, shared, (*l, *c), watch)
        }
        Ask::InlayHint(s, e) => {
            inlay::inlay_on(&analysis()?, doc, docs, uri, shared, (*s, *e), watch)?
        }
        Ask::SignatureHelp(l, c) => {
            signature::signature_on(&analysis()?, doc, docs, uri, shared, (*l, *c), watch)?
        }
        Ask::CodeAction(s, e) => code_actions_on(&*analysis()?, doc, uri, *s, *e, watch)?,
        Ask::Nav(nav) => navigate(*nav, &*analysis()?, doc, uri, docs, shared, Some(watch))?,
        // A rename is computed in a program of its own: the document's whole package.
        Ask::PrepareRename(l, c) => {
            return rename::prepare(uri, doc, docs, shared, (*l, *c), watch).map(Answer::from);
        }
        Ask::Rename(l, c, new) => {
            return rename::rename(uri, doc, docs, shared, (*l, *c), new, watch).map(Answer::from);
        }
    };
    Some(Answer::Result(res))
}

// ---------------------------------------------------------------- completion

/// `textDocument/completion` (`completion::complete`) at a position of `doc`, `uri`'s text,
/// whose analysis is `an`: against `an` when its expressions have types (`Analysis::typed`),
/// else against the analysis of the last text of `uri` whose did (`elaborated`), else by name
/// alone: an array, or a list marked incomplete when `IMPORTABLE_LIMIT` cut it. A `.w` document
/// has no completions.
fn completion_on(
    an: &Arc<Analysis>,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    uri: &str,
    shared: &Shared,
    (line0, col0): (u32, u32),
    watch: Watch<'_>,
) -> Json {
    let lines = Lines::new(&doc.text);
    let offset = lines.lsp_offset(line0, col0);
    let Some(offset) = offset.filter(|_| doc.path.ends_with(".weir")) else {
        return Json::Arr(Vec::new());
    };
    let elaborated = match an.typed() {
        true => Some(Arc::clone(an)),
        false => elaborated(shared, uri, Settled::Types, doc, docs, watch),
    };
    let checked = elaborated.as_deref().map(|an| completion::Checked {
        an,
        file: doc_file(an, &doc.path),
        watch: Some(watch),
    });
    let dir = Path::new(&doc.path).parent().unwrap_or(Path::new(""));
    let listed = package_modules(shared, dir);
    let package = (listed.as_deref()).map(|m| modules::Package::new(m, doc, docs));
    let (items, cut) = completion::complete_in(
        checked.as_ref(),
        package.as_ref(),
        rename::in_std(&doc.path),
        &doc.text,
        offset,
    );
    let json = |(rank, item): (usize, completion::CompletionItem<'_>)| {
        let import = item.import.map(|import| {
            let edit = Json::obj([
                ("range", lines.offsets_range(import.at, import.at)),
                ("newText", Json::Str(import.text(item.label))),
            ]);
            ("additionalTextEdits", Json::Arr(vec![edit]))
        });
        let fields = [
            ("label", Json::Str(item.label.to_string())),
            ("kind", Json::Int(item.kind as i64)),
            ("detail", Json::Str(item.detail.into_owned())),
            // Clients sort by this: best first, as `complete` lists them.
            ("sortText", Json::Str(format!("{rank:05}"))),
        ];
        Json::obj(fields.into_iter().chain(import))
    };
    let items = Json::Arr(items.into_iter().enumerate().map(json).collect());
    // A list `IMPORTABLE_LIMIT` cut is incomplete: the client asks again as the name grows.
    match cut {
        true => Json::obj([("isIncomplete", Json::Bool(true)), ("items", items)]),
        false => items,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A request whose computation panicked (`guarded`'s `Err`) is answered `InternalError`
    /// (-32603) with the message the client shows; no request reaches a panic over the protocol,
    /// so tests/lsp.rs cannot pin the code.
    #[test]
    fn a_panicked_request_is_answered_internal_error() {
        let (out, rx) = Outbox::new();
        answer_or_internal(&out, Json::Int(7), "textDocument/hover", Err("boom".into()));
        let msg = rx.recv().expect("an answer").expect("the queue is open");
        let error = msg.get("error").expect("an error");
        assert_eq!(error.get("code"), Some(&Json::Int(-32603)), "{msg:?}");
        let text = error
            .get("message")
            .and_then(Json::as_str)
            .unwrap_or_default();
        assert!(
            text.contains("internal error answering textDocument/hover: boom"),
            "{text}"
        );
    }
}
