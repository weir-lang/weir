# HTTP comparators

Reference servers for the weir HTTP benchmark, built to the same behaviour as the weir demo so
their numbers are comparable:

- `weir/`: the weir demo, `examples/http/evented.weir` and `examples/http/blocking.weir`, built with their port in place of `serve_port = 0` (which takes the port from the command line). `build-weir.sh` makes them.
- `tokio/`: a tokio 1.53 server (standalone cargo project, offline build, tokio only, ThinLTO: the Makefile sets it in the environment, over any config file's profile). `WORKERS` worker threads (default 2); one task per connection.
- `axum/`: an axum 0.8 server (standalone cargo project, axum and tokio at their default features plus tokio's `rt-multi-thread` and `net`, pinned by the committed `axum/Cargo.lock`, built as `tokio/` is). The smallest idiomatic axum program for the routes below: a `Router` with `/`, `/len/{n}` and a 404 fallback, served by `axum::serve` on tokio's multi-thread runtime with `WORKERS` worker threads (default 2), as `tokio/` takes them. hyper parses and frames, so it keeps hyper's limits and headers, not the shared ones below (see "Fairness notes").
- `uring/server.c`: a liburing server. One thread by default (`server PORT`); `-t N` runs N threads, each with its own ring and an SO_REUSEPORT listener.

`run.sh` measures any server given as `NAME=COMMAND` (or `NAME@PORT=COMMAND` for a server with a
port built in) and prints a markdown report through `measure.py`; with no server named it measures
the four kinds at two workers each, `weir-evented-uring`, `tokio`, `axum` and `uring-2t`.
`results.md` holds the last run; `results-comparators.md` is the older ab run, kept as history.

## Build

    make -C bench/http            # all
    make -C bench/http uring      # uring/server
    make -C bench/http tokio      # tokio/target/release/server
    make -C bench/http axum       # axum/target/release/server
    make -C bench/http weir       # weir/bin/{evented,blocking}, via build-weir.sh

The Makefile builds C with `$(CC)`, default `cc`. If a compiler wrapper gets in the way,
use `make -C bench/http CC=/usr/bin/gcc uring`. Tokio builds offline with `RUSTC_WRAPPER=` and
the committed `tokio/Cargo.lock`; axum the same way, with `--locked`, fetching its crates on the
first build.

`build-weir.sh` builds the weir servers with `weir build -O`, from copies of the examples where
`let serve_port = 0;` is replaced by a port (`EVENTED_PORT`, default 18101; `BLOCKING_PORT`,
default 18102). `WEIR` picks the weir binary (default `target/release/weir`). Run `cargo build
--release` first. The evented binary takes its backend from `WEIR_DEVICE` (`uring` or `epoll`).
`EVENTED_WORKERS=N` builds `weir/bin/evented-wN` instead, the evented server with N worker
threads: the script replaces `evented.weir`'s `let workers = 2;`, the width std's
`Evented(slots(), workers, atomic(false))` gives its `par`.

## Run

One command measures the four kinds of server, after `make -C bench/http` (`WEIR=…` for the weir
binary build-weir.sh uses):

    bench/http/run.sh -o DIR

Naming servers instead measures those. Run from the repository root, since `NAME=COMMAND` paths
are relative to the current directory:

    bench/http/run.sh -o DIR \
        'weir-evented-uring@18101=env WEIR_DEVICE=uring bench/http/weir/bin/evented' \
        'weir-evented-epoll@18101=env WEIR_DEVICE=epoll bench/http/weir/bin/evented' \
        'weir-blocking@18102=bench/http/weir/bin/blocking' \
        'tokio=bench/http/tokio/target/release/server' \
        'axum=bench/http/axum/target/release/server' \
        'uring-1t=bench/http/uring/server' \
        'uring-2t=bench/http/uring/server -t 2'

Settings come from the environment: `REPS` (3), `WARM_S` (2), `MEAS_S` (10), `CFGS`, `CONNS`
(64), `REQ_SYS` (10000), `REQ_PERF` (200000), `SERVER_CPUS` (0-1), `LOAD_CPUS` (4-15), `QUIET`
(4: before the run and before each server's throughput runs, the script waits, at most
`QUIET_WAIT` seconds (600), for the one-minute load average to fall below it, and refuses if it
does not: it exits before the first server, and records a later server's throughput as not
measured; 0 does not wait), `LOAD_MAX` (4: the report gives no throughput or latency for a server
whose throughput runs started at this load or above, only `not measured (load N)` and the count
of oha runs that parsed; the per-request counters are reported at any load). `SMOKE=1` runs every
step briefly (`REPS=1`, `WARM_S=1`, `MEAS_S=1`, `REQ_SYS=2000`, `REQ_PERF=20000`, `QUIET=0`
unless set) to show that each server answers and each number parses; its report gives no
throughput. `-o DIR` keeps the raw output (oha JSON, strace summaries, RSS readings, perf files).
The default is a fresh temp dir. The report goes to stdout.

The 8-core configuration (decision 626) gives every multi-threaded server 8 workers on
eight physical cores, with their SMT siblings idle, and the load the other sixteen logical CPUs:

    EVENTED_WORKERS=8 bench/http/build-weir.sh
    SERVER_CPUS=0-7 LOAD_CPUS=8-15,24-31 bench/http/run.sh -o DIR \
        'weir-evented-uring@18101=env WEIR_DEVICE=uring bench/http/weir/bin/evented-w8' \
        'weir-blocking@18102=bench/http/weir/bin/blocking' \
        'tokio=env WORKERS=8 bench/http/tokio/target/release/server' \
        'axum=env WORKERS=8 bench/http/axum/target/release/server' \
        'uring-8t=bench/http/uring/server -t 8'

Requirements: `oha` (1.16.0 used), `strace`, `perf`, `taskset`, `curl`, `python3`, `pgrep`, and
`timeout`. `perf` needs `perf_event_paranoid` at 2 or lower, or the perf step fails and is recorded.

Each server runs in its own process group, pinned with `taskset` to `SERVER_CPUS`. oha and the
idle-connection holder run on `LOAD_CPUS`. A server with a free port gets it as its last argument;
`NAME@PORT` servers use the given port. A failed step is recorded in `NAME.error` and shown in the
report, and the other servers still run.

## What is measured

| column | how |
|---|---|
| req/s, p50/p99/p99.9 | `oha -z MEAS_S -c 64` (and `-c 255`), keep-alive, against a fresh server, after a `WARM_S` warm-up. Each configuration runs `REPS` times; the report gives the median, and the spread when it is over 5% |
| req/s, p50/p99/p99.9 (no keep-alive) | `oha -z MEAS_S -c 64 --disable-keepalive` |
| RSS idle, RSS 64 conns, KiB per conn | VmRSS from `/proc/PID/status` with the server idle, then with 64 idle keep-alive connections (`holdconns.py`). KiB per conn = (64-conn RSS − idle RSS) / 64 |
| syscalls per req | `strace -c -f` on the server, once for startup only and once for startup plus `oha -n 10000 -c 64` keep-alive. The difference divided by the completed requests |
| instructions, cycles per req | `perf stat -e instructions,cycles -p PID` during `oha -n 200000 -c 64` keep-alive, divided by the completed requests |
| top symbols | `perf record -F 999 -p PID` during the same keep-alive run, `perf report` flat |

oha's "aborted due to deadline" count is the requests still in flight when the timer ends. They
are reported, not counted as failures.

`instructions` counts kernel instructions too, where `perf_event_paranoid` allows it (it is -1 on this host), and they are most of a request's: in round r13701's key-value measurement the C server (`uring-kv`) ran 19,573 instructions a request, 3,173 of them in user space. `run.sh` records `instructions,cycles` only; add `instructions:u` to the `perf stat -e` list for the user-space count beside it.

## Shared behaviour (keep all servers in step)

- Listens on 127.0.0.1:PORT with backlog 1024.
- The request head is buffered up to 1024 bytes, in one buffer per connection allocated when it is accepted. A longer head gets `400` and a close.
- The request line is `METHOD SP TARGET SP VERSION`, with TARGET starting with `/`. Anything else gets `400` and a close.
- The weir server alone also takes a target `http://HOST/…`, passes over an empty line before a request, refuses a VERSION that is not `HTTP/1.` and a digit, a method or field name that is no token, a `\r` or a 0 within a head and a second `Host`, answers `HEAD` with no body, and closes after a request that announces a body. No request of the benchmark meets any of these; checking for them is about 600 instructions a request of the benchmark's, of some 20,000 with the kernel's.
- Routes: `/` → `200` `hello, weir\n`. `/len/N` (1–5 digits, N ≤ 4096) → `200` with N `x` bytes. Anything else → `404` `not found\n`.
- Keep-alive: HTTP/1.1 stays open unless `Connection` lists `close`. HTTP/1.0 closes unless `Connection` lists `keep-alive`. A keep-alive reply to HTTP/1.0 carries `Connection: keep-alive`. A `Connection` value is a comma-separated list of options, each matched exactly after trimming spaces and tabs, in any case (RFC 9110 §7.6.1).
- Replies are written into one 4352-byte buffer per connection, allocated when it is accepted and reused for every request: no allocation per request.
- Reply headers: `Content-Length`, and `Connection` where applicable. No `Content-Type`.

These are the limits of `examples/http/http.weir`'s `serve` (`[0u8; 1024]` and `[0u8; 4352]` in its task frame), which has no growable buffer yet. Every bench-path reply is byte-identical across the weir, tokio and C servers; axum's is not (below).

## Fairness notes

- Thread counts differ by design: tokio and axum run 2 worker threads; uring runs 1 thread (`uring-1t`) and 2 threads with SO_REUSEPORT (`uring-2t`). The weir blocking server runs a 256-thread `par` pool, and its 255-connection run is at the cap. Each row shows its configuration.
- Servers and load generator are pinned to disjoint CPU sets (servers 0-1, load 4-15). Those servers have two physical cores (CPUs 0 and 1, with SMT siblings 16 and 17 left idle), so each server gets two cores. The load generator gets 12 logical CPUs.
- strace and perf slow the traced server. Only syscall counts and per-request counters are taken from those runs, not timings.
- strace counts only syscalls. uring's socket I/O happens inside `io_uring_enter`, so its per-request count understates kernel work. `perf stat` counts that work.
- Connections and sockets have no TCP_NODELAY on either side.
- The spec assumes a 32-core machine. This host is a 16-core, 32-thread Ryzen 9 5950X; the report records the CPU sets used.
- axum is measured as its users run it, not held to the shared behaviour: hyper buffers heads up to its own limit (far over 1024 bytes), allocates per request, and adds `content-type: text/plain; charset=utf-8` and `date` to every reply, so its reply to `/` is 113 bytes where the other servers' is 51, and it answers HTTP/1.0 with `HTTP/1.0`. Its routes, bodies and status codes are the shared ones, and `run.sh` checks them as it checks the others'.
- HTTP/1.0 without `Connection: keep-alive` closes. Earlier builds kept those connections open, so the non-keep-alive run hung until its timeout. All servers were fixed together.
