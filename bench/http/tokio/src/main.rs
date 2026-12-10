//! Minimal HTTP/1.1 responder on tokio: the runtime side of the bench/http comparison.
//! Same routes, framing and keep-alive rules as ../../uring/server.c (see ../../README.md).
//!
//! Usage: server PORT   (127.0.0.1:PORT, `WORKERS` worker threads, default 2; one task per
//! connection)

use std::io::{ErrorKind, Write};

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

/// Request-head bytes one connection may buffer (REQ_MAX in server.c; `buf` in http.weir's `serve`).
const REQ_MAX: usize = 1024;
/// The reply buffer each connection reuses (OUT_MAX in server.c; `out` in http.weir's `serve`).
const OUT_MAX: usize = 4352;
/// Largest `/len/<n>` body; a larger n gets 404 (LEN_MAX in server.c).
const LEN_MAX: usize = 4096;
/// Digits accepted after `/len/` (LEN_DIGITS in server.c).
const LEN_DIGITS: usize = 5;

fn main() {
    let port: u16 = match std::env::args().nth(1).and_then(|p| p.parse().ok()) {
        Some(p) => p,
        None => {
            eprintln!("usage: server PORT");
            std::process::exit(2);
        }
    };
    // The 8-core configuration's worker count (README.md); 2 by default, as weir's evented server.
    let workers = std::env::var("WORKERS").ok().and_then(|w| w.parse().ok()).unwrap_or(2);
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(workers)
        .enable_all()
        .build()
        .expect("tokio runtime");
    rt.block_on(async {
        // tokio's TcpListener::bind listens with backlog 1024, as server.c does.
        let listener = TcpListener::bind(("127.0.0.1", port)).await.expect("bind");
        loop {
            match listener.accept().await {
                Ok((stream, _)) => {
                    tokio::spawn(serve(stream));
                }
                Err(e) if matches!(e.kind(), ErrorKind::ConnectionAborted | ErrorKind::Interrupted) => {}
                Err(e) => {
                    eprintln!("accept: {e}");
                    std::process::exit(1);
                }
            }
        }
    });
}

/// One connection: answers requests in order until the client closes, or asks for `close`.
async fn serve(mut stream: TcpStream) {
    let mut buf = vec![0u8; REQ_MAX];
    let mut out = vec![0u8; OUT_MAX];
    let mut len = 0;
    loop {
        if let Some(end) = head_end(&buf[..len]) {
            let (n, close) = respond(&buf[..end], &mut out);
            buf.copy_within(end..len, 0);
            len -= end;
            if stream.write_all(&out[..n]).await.is_err() || close {
                return;
            }
            continue;
        }
        if len == REQ_MAX {
            let n = bad_request(&mut out);
            let _ = stream.write_all(&out[..n]).await;
            return;
        }
        match stream.read(&mut buf[len..]).await {
            Ok(0) | Err(_) => return,
            Ok(n) => len += n,
        }
    }
}

/// Length of the request head (through its blank line), if it is complete.
fn head_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n").map(|i| i + 4)
}

/// Writes the reply to the request head `head` (through its blank line) into `out`: its length,
/// and whether to close.
fn respond(head: &[u8], out: &mut [u8]) -> (usize, bool) {
    let mut lines = head[..head.len() - 4]
        .split(|&b| b == b'\n')
        .map(|l| l.strip_suffix(b"\r").unwrap_or(l));

    // Request line: METHOD SP TARGET SP VERSION, TARGET starting with '/'.
    let request = lines.next().unwrap_or_default();
    let mut parts = request.splitn(3, |&b| b == b' ');
    let (target, version) = match (parts.next(), parts.next(), parts.next()) {
        (Some(m), Some(t), Some(v)) if !m.is_empty() && t.first() == Some(&b'/') && !v.is_empty() => (t, v),
        _ => return (bad_request(out), true),
    };

    // HTTP/1.0 closes unless the client asks for keep-alive; HTTP/1.1 keeps alive unless the
    // client asks for `close`. A Connection value is a comma-separated list of options, each
    // matched exactly after OWS, in any case (RFC 9110 §7.6.1).
    let (mut has_close, mut has_keepalive) = (false, false);
    for line in lines {
        let Some(colon) = line.iter().position(|&b| b == b':') else {
            continue;
        };
        if line[..colon].eq_ignore_ascii_case(b"connection") {
            for option in line[colon + 1..].split(|&b| b == b',') {
                let option = trim_ows(option);
                has_close |= option.eq_ignore_ascii_case(b"close");
                has_keepalive |= option.eq_ignore_ascii_case(b"keep-alive");
            }
        }
    }
    let http10 = version == b"HTTP/1.0";
    let close = has_close || (http10 && !has_keepalive);
    let conn = if close {
        "Connection: close\r\n"
    } else if http10 {
        "Connection: keep-alive\r\n"
    } else {
        ""
    };

    let hello: &[u8] = b"hello, weir\n";
    if target == b"/" {
        return (reply(out, "200 OK", hello.len(), Some(hello), conn), close);
    }
    if let Some(n) = target.strip_prefix(b"/len/").and_then(decimal) {
        return (reply(out, "200 OK", n, None, conn), close);
    }
    let missing: &[u8] = b"not found\n";
    (reply(out, "404 Not Found", missing.len(), Some(missing), conn), close)
}

/// `/len/<n>`'s n: one to LEN_DIGITS ASCII digits, at most LEN_MAX.
fn decimal(d: &[u8]) -> Option<usize> {
    if d.is_empty() || d.len() > LEN_DIGITS || !d.iter().all(u8::is_ascii_digit) {
        return None;
    }
    Some(d.iter().fold(0, |n, &b| n * 10 + (b - b'0') as usize)).filter(|&n| n <= LEN_MAX)
}

/// Writes an HTTP/1.x response into `out` and returns its length; `conn` is its Connection
/// header line ("" for none); `body` None means `len` bytes of `x`.
fn reply(out: &mut [u8], status: &str, len: usize, body: Option<&[u8]>, conn: &str) -> usize {
    let mut w = &mut out[..];
    write!(w, "HTTP/1.1 {status}\r\nContent-Length: {len}\r\n{conn}\r\n").expect("head fits OUT_MAX");
    let rest = w.len();
    let at = out.len() - rest;
    let end = at + len;
    match body {
        Some(b) => out[at..end].copy_from_slice(b),
        None => out[at..end].fill(b'x'),
    }
    end
}

fn bad_request(out: &mut [u8]) -> usize {
    let body: &[u8] = b"bad request\n";
    reply(out, "400 Bad Request", body.len(), Some(body), "Connection: close\r\n")
}

/// `v` without leading and trailing spaces and tabs.
fn trim_ows(v: &[u8]) -> &[u8] {
    let is_ows = |b: &u8| *b == b' ' || *b == b'\t';
    let start = v.iter().position(|b| !is_ows(b)).unwrap_or(v.len());
    let end = v.iter().rposition(|b| !is_ows(b)).map_or(start, |i| i + 1);
    &v[start..end]
}
