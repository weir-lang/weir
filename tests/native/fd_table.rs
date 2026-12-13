//! A program that starts many threads grows its descriptor table before they start (decision
//! 14280): Linux grows a table threads share only after an RCU grace period, which stalled every
//! thread that opened meanwhile (bench/grep's `-j16` walk of the Linux tree, 12–19 ms against 6),
//! while a table past the 64 slots `files_struct` embeds costs threads that open and close at a
//! high rate about 1–4% CPU, so only a `par` of `FDS_THREADS` threads or more grows it, to the
//! power of two covering `FDS_PER_THREAD` slots a thread, and only while no other thread (a file
//! pool's) shares the table, when growing would wait the grace period itself. A process starts
//! with the table its parent's highest open descriptor sized (64 slots from most launchers, 256
//! under bash, more under this suite's own threads), so each program here is run by `FRESH`,
//! which hands it a copy of the table cut to descriptors 0–2 (64 slots) and a soft descriptor
//! limit of at least min(hard, 1,024). The table never shrinks, so `/proc/<pid>/status`'s
//! `FDSize`, read while the program waits for its input to end, shows what it was grown to; no
//! descriptor the growth made is left open. Run plain, as a user runs a binary, on the real
//! device.

use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::{Bin, O2, file_analysis};

/// src/native/rt.c's `FDS_THREADS` and `FDS_PER_THREAD`.
const FDS_THREADS: u64 = 14;
const FDS_PER_THREAD: u64 = 8;

/// `fresh PROG`: runs PROG with a descriptor table of its own holding descriptors 0–2 alone, 64
/// slots, whatever this process inherited, and a soft descriptor limit of at least min(hard,
/// 1,024), so the growth is seen on a host whose soft limit is lower. A process sharing the table
/// (`CLONE_FILES`) is made first, so that `close_range` with `CLOSE_RANGE_UNSHARE` copies the
/// table, cut to 0–2, as an unshared table it would only close in place, keeping its size.
const FRESH: &str = r#"
#define _GNU_SOURCE
#include <sched.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  struct rlimit rl;
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0) return 124;
  rlim_t floor = rl.rlim_max < 1024 ? rl.rlim_max : 1024;
  if (rl.rlim_cur < floor) {
    rl.rlim_cur = floor;
    if (setrlimit(RLIMIT_NOFILE, &rl) != 0) return 124;
  }
  long pid = syscall(SYS_clone, CLONE_FILES | SIGCHLD, 0, 0, 0, 0);
  if (pid < 0) return 125;
  if (pid == 0) {
    for (;;) pause();
  }
  long r = syscall(SYS_close_range, 3, ~0U, 2 /* CLOSE_RANGE_UNSHARE */);
  kill((pid_t)pid, SIGKILL);
  waitpid((pid_t)pid, 0, 0);
  if (r != 0) return 126;
  execv(argv[1], argv + 1);
  return 127;
}
"#;

/// `FRESH`, compiled in `dir` by the clang `weir build` runs.
fn fresh(dir: &Scratch) -> PathBuf {
    let (c, bin) = (dir.join("fresh.c"), dir.join("fresh"));
    std::fs::write(&c, FRESH).expect("write C source");
    let out = Command::new(weir::native::clang())
        .args(["-O2", "-o"])
        .arg(&bin)
        .arg(&c)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    bin
}

/// Pools of `pools` threads, one after the other, each ending before the next, after a read of
/// `data` through the evented `Fs` (which starts the file pool's threads) when `read_first`; then
/// the program says so and waits for its input to end.
fn threaded(pools: &[u64], read_first: bool) -> String {
    let read = if read_first {
        "with Blocking {
        if let Ok(dir) = cwd() {
            with Evented(slots()) {
                if let Ok(f) = dir.open(b\"data\") {
                    let chunk = [0u8; 16];
                    if let Ok(n) = f.read_at(&mut chunk, 0usize) { read = n }
                }
            }
        }
    };"
    } else {
        "read = 4usize;"
    };
    let pools: String = (pools.iter())
        .map(|n| format!("    with Pool(slots(), {n}, atomic(false)) {{ spawn(|| ()) }};\n"))
        .collect();
    format!(
        "use std::buf::{{Buf}};
use std::fs::{{Blocking, Evented, cwd}};
use std::io::{{read_line}};
use std::task::{{Pool}};

fn main() -> Int with Alloc, Reactor, Sys, Threads, Stdin, Stdout {{
    let read = 0usize;
    {read}
{pools}    Stdout.write_bytes(b\"ready\\n\");
    let line: Buf<u8> = Buf::new();
    let _ = read_line(&mut line);
    if read == 4usize {{ 0 }} else {{ 1 }}
}}
"
    )
}

/// The same with no thread.
const SINGLE: &str = "use std::buf::{Buf};
use std::io::{read_line};

fn main() -> Int with Alloc, Stdin, Stdout {
    Stdout.write_bytes(b\"ready\\n\");
    let line: Buf<u8> = Buf::new();
    let _ = read_line(&mut line);
    0
}
";

/// The `FDSize` of `bin`, run by `fresh`, once it has printed `ready`, and the descriptors it
/// holds then; it then sees its input end and exits 0.
fn fd_size(fresh: &Path, bin: &Path, dir: &Path) -> (u64, Vec<u64>) {
    let mut child = Command::new(fresh)
        .arg(bin)
        .current_dir(dir)
        .env_remove("WEIR_RT")
        .env_remove("WEIR_DEVICE")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("run");
    let out = child.stdout.take().expect("its output");
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut line = String::new();
        let _ = BufReader::new(out).read_line(&mut line);
        let _ = tx.send(line);
    });
    let line = rx.recv_timeout(RUN_LIMIT);
    let status = std::fs::read_to_string(format!("/proc/{}/status", child.id()));
    let fds: Vec<u64> = std::fs::read_dir(format!("/proc/{}/fd", child.id()))
        .map(|d| {
            d.filter_map(|e| e.ok()?.file_name().to_str()?.parse().ok())
                .collect()
        })
        .unwrap_or_default();
    drop(child.stdin.take());
    let start = Instant::now();
    let exit = loop {
        if let Some(st) = child.try_wait().expect("wait") {
            break Some(st);
        }
        if start.elapsed() > RUN_LIMIT {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    assert_eq!(
        line.as_deref(),
        Ok("ready\n"),
        "{}: its first line",
        bin.display()
    );
    assert!(
        exit.is_some_and(|st| st.success()),
        "{}: ended {exit:?}",
        bin.display()
    );
    let status = status.expect("/proc/<pid>/status");
    let size = (status.lines())
        .find_map(|l| l.strip_prefix("FDSize:"))
        .expect("an FDSize line")
        .trim()
        .parse()
        .expect("a count");
    (size, fds)
}

/// The soft descriptor limit each program runs under: this process's, raised by `FRESH` to
/// min(hard, 1,024) where it is lower.
fn soft_limit() -> u64 {
    let limits = std::fs::read_to_string("/proc/self/limits").expect("/proc/self/limits");
    let words: Vec<u64> = (limits.lines())
        .find_map(|l| l.strip_prefix("Max open files"))
        .expect("the descriptor limit's line")
        .split_whitespace()
        .take(2)
        .map(|w| {
            if w == "unlimited" {
                u64::MAX
            } else {
                w.parse().expect("a limit")
            }
        })
        .collect();
    words[0].max(words[1].min(1024))
}

/// The table a `par` of `n` threads leaves: the power of two covering `FDS_PER_THREAD` slots a
/// thread, at most min(soft limit, 1,024), when `n` is `FDS_THREADS` or more; else 64 slots.
fn grown(n: u64, soft: u64) -> u64 {
    if n < FDS_THREADS {
        return 64;
    }
    let want = (n * FDS_PER_THREAD).next_power_of_two().min(1024).min(soft);
    want.max(64).next_power_of_two()
}

/// A pool of `FDS_THREADS` threads grows the table to the power of two covering `FDS_PER_THREAD`
/// slots a thread (within the soft limit), one thread fewer and no thread leave it at 64 slots, a
/// wider pool after a first one grows it further, a pool after the file pool's threads started
/// leaves it as it was; each holds the descriptors its twin below the threshold holds (the
/// program with no thread, or the file pool's twin with its device's descriptors).
#[test]
fn many_threads_grow_the_descriptor_table_before_they_start() {
    let soft = soft_limit();
    let dir = Scratch::new("fd-table");
    std::fs::write(dir.join("data"), "data").expect("write data");
    let fresh = fresh(&dir);
    let run = |name: &str, src: &str| {
        let bin = Bin::of(&file_analysis(Path::new(&format!("{name}.weir")), src), O2);
        fd_size(&fresh, &bin.path, dir.path())
    };
    let (size, alone) = run("single", SINGLE);
    assert_eq!(size, 64, "single: its descriptor table");
    let (size, pool_alone) = run("pooled_fewer", &threaded(&[FDS_THREADS - 1], true));
    assert_eq!(size, 64, "pooled_fewer: its descriptor table");
    let cases = [
        (
            "many",
            threaded(&[FDS_THREADS], false),
            grown(FDS_THREADS, soft),
            &alone,
        ),
        ("fewer", threaded(&[FDS_THREADS - 1], false), 64, &alone),
        (
            "wider",
            threaded(&[FDS_THREADS, 128], false),
            grown(128, soft),
            &alone,
        ),
        ("pooled", threaded(&[FDS_THREADS], true), 64, &pool_alone),
    ];
    for (name, src, want, twin) in &cases {
        let (size, fds) = run(name, src);
        assert_eq!(size, *want, "{name}: its descriptor table");
        assert_eq!(&fds, *twin, "{name}: its descriptors");
    }
}
