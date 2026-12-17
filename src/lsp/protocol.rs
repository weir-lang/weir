//! The wire: `Content-Length` framing of stdin and stdout, the writer's queue, the JSON-RPC
//! envelopes and error codes, the LSP message shapes the server sends (`publishDiagnostics`, a
//! `Diagnostic`, `window/showMessage`), and the `file://` URIs documents are named by.

use std::fmt::Write as _;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::mpsc;

use crate::diagnostics::{Location, Severity};
use crate::json::Json;
use crate::surface::Tag;
use crate::{BUG_NOTE, stdlib};

pub(super) const PARSE_ERROR: i64 = -32700;
pub(super) const INVALID_REQUEST: i64 = -32600;
pub(super) const SERVER_NOT_INITIALIZED: i64 = -32002;
pub(super) const METHOD_NOT_FOUND: i64 = -32601;
pub(super) const INVALID_PARAMS: i64 = -32602;
pub(super) const INTERNAL_ERROR: i64 = -32603;
pub(super) const REQUEST_CANCELLED: i64 = -32800;
pub(super) const CONTENT_MODIFIED: i64 = -32801;
pub(super) const REQUEST_FAILED: i64 = -32803;

/// The largest message body read: a longer one is skipped and answered with a parse error.
pub const MAX_FRAME: usize = 64 << 20;
/// The longest header line read; a longer one leaves the stream unframed.
const MAX_HEADER_LINE: u64 = 4096;

/// The writer thread's queue. `close` ends it even while a detached worker still holds a sender,
/// whose later messages are dropped.
#[derive(Clone)]
pub(super) struct Outbox(mpsc::Sender<Option<Json>>);

impl Outbox {
    pub(super) fn new() -> (Outbox, mpsc::Receiver<Option<Json>>) {
        let (tx, rx) = mpsc::channel();
        (Outbox(tx), rx)
    }

    pub(super) fn send(&self, msg: Json) {
        let _ = self.0.send(Some(msg));
    }

    pub(super) fn close(&self) {
        let _ = self.0.send(None);
    }
}

/// A `Content-Length`-framed message read off a stream.
#[derive(Debug)]
pub enum Frame {
    /// Its body.
    Body(String),
    /// Why its body was skipped: longer than `MAX_FRAME`, or not UTF-8. The stream is still
    /// framed: the next message starts after it.
    Rejected(String),
}

/// The next `Content-Length`-framed message on `reader`, or `None` at end of stream. `Err` when
/// the stream can no longer be framed: a header line longer than `MAX_HEADER_LINE`, no
/// `Content-Length`, a body cut short, or a failed read.
pub fn read_message<R: BufRead>(reader: &mut R) -> io::Result<Option<Frame>> {
    let invalid = |msg: String| io::Error::new(io::ErrorKind::InvalidData, msg);
    let mut content_length: Option<usize> = None;
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.by_ref().take(MAX_HEADER_LINE).read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        if !line.ends_with('\n') && n as u64 == MAX_HEADER_LINE {
            return Err(invalid(format!(
                "a header line is longer than {MAX_HEADER_LINE} bytes"
            )));
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
        {
            content_length = v.trim().parse::<usize>().ok();
        }
    }
    let len = content_length.ok_or_else(|| invalid("missing Content-Length".into()))?;
    if len > MAX_FRAME {
        let why = format!("a {len}-byte message is longer than the {MAX_FRAME}-byte limit");
        let skipped = io::copy(&mut reader.take(len as u64), &mut io::sink())?;
        if skipped < len as u64 {
            let msg = format!("{why}, and the stream ends inside it");
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, msg));
        }
        return Ok(Some(Frame::Rejected(why)));
    }
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    Ok(Some(match String::from_utf8(buf) {
        Ok(body) => Frame::Body(body),
        Err(e) => Frame::Rejected(format!("the message is not UTF-8: {e}")),
    }))
}

/// Writes `msg` to `writer` framed with its `Content-Length`; write errors are dropped, as a
/// client that stopped reading has gone away.
pub fn write_message<W: Write>(writer: &mut W, msg: &Json) {
    let body = msg.to_string();
    let _ = write!(writer, "Content-Length: {}\r\n\r\n{body}", body.len());
    let _ = writer.flush();
}

/// A JSON-RPC 2.0 message of `fields`.
pub(super) fn rpc<'k>(fields: impl IntoIterator<Item = (&'k str, Json)>) -> Json {
    Json::obj(std::iter::once(("jsonrpc", Json::Str("2.0".into()))).chain(fields))
}

pub(super) fn send_response(out: &Outbox, id: Json, result: Json) {
    out.send(rpc([("id", id), ("result", result)]));
}

pub(super) fn send_error(out: &Outbox, id: Json, code: i64, message: &str) {
    let error = Json::obj([
        ("code", Json::Int(code)),
        ("message", Json::Str(message.into())),
    ]);
    out.send(rpc([("id", id), ("error", error)]));
}

/// What the client is told of a panic while `doing` something: an internal error, which it
/// shows the user.
pub(super) fn internal_error(doing: &str, panic: &str) -> String {
    format!("weir: internal error {doing}: {panic}; {BUG_NOTE}")
}

/// `window/showMessage` of an error.
pub(super) fn show_error(message: &str) -> Json {
    let params = [
        ("type", Json::Int(1)),
        ("message", Json::Str(message.into())),
    ];
    rpc([
        ("method", Json::Str("window/showMessage".into())),
        ("params", Json::obj(params)),
    ])
}

pub(super) fn make_publish_diagnostics(
    uri: &str,
    version: Option<i64>,
    diagnostics: Vec<Json>,
) -> Json {
    let params = [
        ("uri", Json::Str(uri.into())),
        ("diagnostics", Json::Arr(diagnostics)),
    ];
    let version = version.map(|v| ("version", Json::Int(v)));
    rpc([
        (
            "method",
            Json::Str("textDocument/publishDiagnostics".into()),
        ),
        ("params", Json::obj(params.into_iter().chain(version))),
    ])
}

/// An LSP `DiagnosticSeverity`: 1 for an error, 2 for a warning, 4 for a hint.
#[derive(Clone, Copy)]
pub(super) enum Level {
    Error,
    Warning,
    Hint,
}

impl From<Severity> for Level {
    fn from(s: Severity) -> Level {
        match s {
            Severity::Error => Level::Error,
            Severity::Warning => Level::Warning,
        }
    }
}

/// An LSP `Diagnostic` at `severity`, its `tags` the `DiagnosticTag`s, 1 for code that does
/// nothing.
pub(super) fn make_lsp_diag(
    range: Json,
    severity: impl Into<Level>,
    code: &str,
    message: &str,
    related: Vec<Json>,
    tag: Option<Tag>,
) -> Json {
    let related = (!related.is_empty()).then_some(("relatedInformation", Json::Arr(related)));
    let tags = tag.map(|t| {
        let n = match t {
            Tag::Unnecessary => 1,
        };
        ("tags", Json::Arr(vec![Json::Int(n)]))
    });
    let severity = match severity.into() {
        Level::Error => 1,
        Level::Warning => 2,
        Level::Hint => 4,
    };
    let fields = [
        ("range", range),
        ("severity", Json::Int(severity)),
        ("code", Json::Str(code.into())),
        ("source", Json::Str("weir".into())),
        ("message", Json::Str(message.into())),
    ];
    Json::obj(fields.into_iter().chain(related).chain(tags))
}

/// The hint at one of a folded `S-Cap`'s other uses (surface.md §12 "One `S-Cap` per unit and
/// capability"), its note `note` at `range`, `first` the use the error is reported at: every
/// use keeps a marker, and its line offers the error's fix (`edits::code_actions_on`).
pub(super) fn make_use_hint(range: Json, note: &str, first: &Location, related: Vec<Json>) -> Json {
    let (line, col) = (first.line, first.col);
    let message = format!("{note}; the error is reported at its first use, {line}:{col}");
    make_lsp_diag(range, Level::Hint, "S-Cap", &message, related, None)
}

pub(super) fn uri_to_path(uri: &str) -> String {
    let Some(rest) = uri.strip_prefix("file://") else {
        return uri.to_string();
    };
    percent_decode(rest)
}

/// The `file://` URI of `path`: a path relative to the working directory, or a file of the
/// embedded std (under `stdlib::ROOT`), which names its read-only copy on disk
/// (`stdlib::on_disk`; decision 1530) so the client can open it.
pub(super) fn path_to_uri(path: &str) -> String {
    if path.starts_with("file://") {
        return path.to_string();
    }
    let copy = match stdlib::is_std(Path::new(path)) {
        true => stdlib::disk_path(Path::new(path))
            .inspect_err(|why| {
                static ONCE: std::sync::Once = std::sync::Once::new();
                ONCE.call_once(|| eprintln!("weir lsp: std's files have no copy to open: {why}"));
            })
            .ok(),
        false => None,
    };
    let abs = if let Some(copy) = copy {
        copy
    } else if Path::new(path).is_absolute() {
        PathBuf::from(path)
    } else {
        std::env::current_dir()
            .map(|d| d.join(path))
            .unwrap_or_else(|_| PathBuf::from(path))
    };
    let s = abs.to_string_lossy();
    let mut out = String::from("file://");
    for b in s.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' | b':' => {
                out.push(b as char)
            }
            _ => {
                let _ = write!(out, "%{b:02X}");
            }
        }
    }
    out
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let hex = |i: usize| bytes.get(i).and_then(|&b| char::from(b).to_digit(16));
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && let (Some(hi), Some(lo)) = (hex(i + 1), hex(i + 2))
        {
            out.push((hi << 4 | lo) as u8);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}
