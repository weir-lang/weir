//! A plain binary's halt waits for no other thread (decision 5720): the root `Process`'s row is
//! `{halt}`, which `realtime` admits, so an abort reached in a `realtime` extent ends the process
//! without waiting for the runtime's lock, stdout's stdio or `atexit` handlers (`rt.c`
//! `weir_rt_halt`, `halt_now`), even while another thread holds the runtime blocked writing to
//! a full pipe; with no other thread in the runtime it still writes what stdout buffered.

use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT};
use super::{Bin, O0, O2};

/// Branch 0 waits until branch 1 runs (a branch thread takes the runtime's lock as it starts, so
/// one started late would wait behind branch 0's write), then writes lines to the root `Stdout`
/// forever, counting them; branch 1 waits until the count has stood still for three rounds past
/// 64 lines (the stdio buffer written once, so branch 0 is blocked in `write` holding the
/// runtime's lock), then runs a closure from `main` whose `realtime` function panics through
/// `RtFailsafe`, which stores its signal and aborts the root `Process`. The closure is `main`'s
/// because only there are the root rows of `a` and `pr` known (R-BoundSupply); `par` is written
/// only in a handler's clause (R-Par).
const RACE: &str = r#"
effect Go { tail op go(f: fn() -> Unit portable) -> Int; }
fn stop[p: Panic]() -> Int within realtime { p.panic("stop") }
handler Race[th: Threads, o: Stdout](started: Atomic[Bool], lines: Atomic[Int], spins: Atomic[Int]) for Go shared cross {
    tail go(f: fn() -> Unit portable) {
        par[th] i in 0..2 {
            if i == 0 {
                loop { if atomic_load(&self.started, SeqCst) { break } else { spin_loop() } };
                loop {
                    o.write("0123456789012345678901234567890123456789012345678901234567890123\n");
                    let x = fetch_add(&self.lines, 1, SeqCst);
                    ()
                }
            } else {
                atomic_store(&self.started, true, SeqCst);
                let last = 0;
                let still = 0;
                loop {
                    let k = 0;
                    loop {
                        if k == 1000000 { break } else { let s = fetch_add(&self.spins, 1, Relaxed); k = k +% 1 }
                    };
                    let now = atomic_load(&self.lines, SeqCst);
                    if now == last { still = still +% 1 } else { still = 0 };
                    if still >= 3 { if now > 64 { break } else { () } } else { () };
                    last = now
                };
                f()
            }
        };
        0
    }
}
fn main[th: Threads, o: Stdout, a: Signal, pr: Process]() -> Int {
    with g = Race[th, o](atomic(false), atomic(0), atomic(0)) {
        g.go(|| -> Unit { with fp = RtFailsafe[a, pr] { let v = stop[fp](); () } })
    }
}
"#;

/// How long the run may take: branch 1 waits a few rounds of a million atomic adds, well under
/// a second on an idle core. Before decision 5720 the abort waited for the runtime's lock
/// forever, and the run was killed here.
const LIMIT: Duration = Duration::from_secs(20);

/// The abort ends the process promptly with a halt's status and line, at -O0 and -O2, its
/// stdout a pipe nothing reads: what the program printed stays in the pipe (the full pipe's
/// worth) or in stdio's buffer, which the halt leaves, branch 0 holding the runtime's lock.
#[test]
fn realtime_abort_ends_while_another_thread_blocks_in_the_runtime() {
    for opts in [O0, O2] {
        let bin = Bin::build(RACE, opts);
        let start = Instant::now();
        let mut child = Command::new(&bin.path)
            .env("WEIR_DEVICE", "sim")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("run");
        // Held unread until the process ends, so branch 0's writes fill it and block.
        let out = child.stdout.take().expect("piped stdout");
        let status = loop {
            if let Some(status) = child.try_wait().expect("wait") {
                break status;
            }
            if start.elapsed() >= LIMIT {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "{:?}: the abort did not end the process within {LIMIT:?}",
                    opts.opt
                );
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        drop(out);
        let mut stderr = String::new();
        (child.stderr.take().expect("piped stderr"))
            .read_to_string(&mut stderr)
            .expect("read stderr");
        assert_eq!(
            (status.code(), stderr.as_str()),
            (
                Some(i32::from(weir::exit::Exit::Failed.code())),
                "halt \"abort\"\n"
            ),
            "{:?}",
            opts.opt
        );
    }
}

/// With no other thread in the runtime, the halt writes what the root `Stdout` buffered before
/// its line, at -O0 and -O2: `examples/durable/threads.weir`'s crash run prints what it did
/// before `Process.abort` cuts it short.
#[test]
fn plain_abort_writes_what_stdout_buffered() {
    let src = "fn main[o: Stdout, pr: Process]() -> Int { o.write(\"before\\n\"); o.write(\"the abort\"); pr.abort() }";
    for opts in [O0, O2] {
        let bin = Bin::build(src, opts);
        let out = (Command::new(&bin.path).env("WEIR_DEVICE", "sim"))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            (
                out.status.code(),
                String::from_utf8_lossy(&out.stdout).as_ref(),
                String::from_utf8_lossy(&out.stderr).as_ref()
            ),
            (
                Some(i32::from(weir::exit::Exit::Failed.code())),
                "before\nthe abort",
                "halt \"abort\"\n"
            ),
            "{:?}",
            opts.opt
        );
    }
}
