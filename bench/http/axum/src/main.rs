//! bench/http's axum comparator: the routes the other servers answer (../../README.md), written
//! as an axum user writes them. hyper parses and frames, so the replies carry the headers axum
//! adds (`content-type`, `date`) and the head and keep-alive limits are hyper's.
//!
//! Usage: server PORT   (127.0.0.1:PORT, `WORKERS` worker threads, default 2, as the tokio
//! comparator takes them)

use axum::extract::Path;
use axum::http::StatusCode;
use axum::response::{IntoResponse, Response};
use axum::routing::get;
use axum::Router;

/// Largest `/len/<n>` body; a larger n gets 404 (LEN_MAX in uring/server.c).
const LEN_MAX: usize = 4096;
/// Digits accepted after `/len/` (LEN_DIGITS in uring/server.c).
const LEN_DIGITS: usize = 5;

fn main() {
    let port: u16 = match std::env::args().nth(1).and_then(|p| p.parse().ok()) {
        Some(p) => p,
        None => {
            eprintln!("usage: server PORT");
            std::process::exit(2);
        }
    };
    let workers = std::env::var("WORKERS")
        .ok()
        .and_then(|w| w.parse().ok())
        .unwrap_or(2);
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(workers)
        .enable_all()
        .build()
        .expect("tokio runtime");
    rt.block_on(async {
        let app = Router::new()
            .route("/", get(|| async { "hello, weir\n" }))
            .route("/len/{n}", get(len))
            .fallback(not_found);
        // tokio's TcpListener::bind listens with backlog 1024, as the other servers do.
        let listener = tokio::net::TcpListener::bind(("127.0.0.1", port))
            .await
            .expect("bind");
        axum::serve(listener, app).await.expect("serve");
    });
}

/// `/len/<n>`: n `x` bytes for one to LEN_DIGITS ASCII digits at most LEN_MAX, else 404.
async fn len(Path(n): Path<String>) -> Response {
    match n.parse::<usize>() {
        Ok(k) if n.len() <= LEN_DIGITS && n.bytes().all(|b| b.is_ascii_digit()) && k <= LEN_MAX => {
            "x".repeat(k).into_response()
        }
        _ => not_found().await.into_response(),
    }
}

async fn not_found() -> (StatusCode, &'static str) {
    (StatusCode::NOT_FOUND, "not found\n")
}
