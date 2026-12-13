//! `weir run`'s `Dir::map` of host files (R-Path clauses 6 to 8, decisions 14227, 14231-14234,
//! 14250, 14251): the interpreter, the oracle, holds a snapshot as the native runtime does and
//! refuses what it refuses, so the mutation pass, which runs no tests/native.rs, sees every
//! branch of `files::lease` and `mapped` here. A module of tests/cli.rs.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch};

/// Maps `f` 300 deep, each held while the deeper ones are taken, then a FIFO, a file open for
/// writing, a 64 MiB file and a 6 GiB one, saying what each map answered.
const LIMITS: &str = r#"use std::fs::{Blocking, Dir, Fs, cwd};
use std::string::{print};

// Maps `f` `n` more times, each mapping held while the deeper ones are taken: how many held
// `f`'s bytes.
fn deep(dir: &Dir, n: Int) -> Int with Fs, Stdout, Alloc {
    if n == 0 { return 0 };
    match dir.map(b"f") {
        Ok(m) => {
            let k = deep(dir, n -% 1);
            let b = m.bytes();
            if b.len() == 3 && b[0] == 97 && b[2] == 99 { k +% 1 } else { k }
        },
        Err(e) => {
            print(&f"refused at depth {n}: {e}\n");
            0
        },
    }
}

// What `map` answers for `path`.
fn said(dir: &Dir, what: Str, path: &[u8]) with Fs, Stdout {
    match dir.map(path) {
        Ok(_) => print(&f"{what}: mapped\n"),
        Err(e) => print(&f"{what}: {e}\n"),
    }
}

fn main() -> Int with Sys, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                print(&f"mapped {deep(&dir, 300)}\n");
                said(&dir, "a FIFO", b"q");
                match dir.create(b"w") {
                    Ok(w) => {
                        said(&dir, "open for writing", b"w");
                        let _ = w.close();
                    },
                    Err(_) => print(&f"no w\n"),
                };
                said(&dir, "64 MiB", b"mid");
                said(&dir, "6 GiB", b"big");
                0
            },
            Err(_) => 1,
        }
    }
}
"#;

/// What `LIMITS` prints confined to room for the 64 MiB file's mapping and copy, not the
/// 6 GiB one's.
const LIMITS_OUT: &str = "refused at depth 44: Too many open files\nmapped 256\n\
                          a FIFO: Operation not supported\n\
                          open for writing: Resource temporarily unavailable\n\
                          64 MiB: mapped\n6 GiB: Cannot allocate memory\n\
                          outcome: value 0\ntrace: \n";

/// A scratch directory holding `LIMITS` and the files it maps.
fn limits_dir() -> Scratch {
    let dir = Scratch::new("cli-host-map");
    std::fs::write(dir.join("limits.weir"), LIMITS).expect("write limits.weir");
    std::fs::write(dir.join("f"), "abc").expect("write f");
    let st = (Command::new("mkfifo").arg(dir.join("q")))
        .output_within(RUN_LIMIT)
        .expect("mkfifo");
    assert!(st.status.success(), "mkfifo");
    for (name, len) in [("mid", 64u64 << 20), ("big", 6 << 30)] {
        (std::fs::File::create(dir.join(name)).and_then(|f| f.set_len(len))).expect("sparse file");
    }
    dir
}

/// `sh -c script weir run limits.weir` in `dir`, by `launcher` (none, or `systemd-run` with its
/// arguments): its stdout.
fn run_limits(dir: &Path, launcher: &[&str], script: &str) -> String {
    let (first, rest) = launcher.split_first().unwrap_or((&"sh", &[]));
    let mut c = Command::new(first);
    c.args(rest);
    if !launcher.is_empty() {
        c.arg("sh");
    }
    let out = (c
        .arg("-c")
        .arg(format!("{script}exec \"$0\" run limits.weir")))
    .arg(env!("CARGO_BIN_EXE_weir"))
    .current_dir(dir)
    .output_within(RUN_LIMIT)
    .expect("run");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Decisions 14232, 14250, 14251 and 14227: under an 8 GiB `RLIMIT_AS` the 257th live mapping
/// is `EMFILE`, a FIFO is refused without waiting for a writer, a file open for writing is
/// `EAGAIN` (its lease refused), a 64 MiB file maps and a 6 GiB one is `ENOMEM` (its mapping
/// and copy past the limit), each mapping holding the file's bytes.
#[test]
fn host_map_refusals_under_an_address_space_limit() {
    let dir = limits_dir();
    let out = run_limits(dir.path(), &[], &format!("ulimit -v {} && ", 8u64 << 20));
    assert_eq!(out, LIMITS_OUT);
}

/// Decision 14232: in a 512 MiB cgroup, the limit set on the scope and the program run in a
/// child cgroup of it with none, the 6 GiB file is `ENOMEM` (the walk up the hierarchy reaches
/// the scope) while the rest is as under an address-space limit. A host whose user manager
/// makes no delegated scope (a container, no user session) skips, saying so.
#[test]
fn host_map_refusals_under_an_ancestor_cgroup_limit() {
    let scope = [
        "systemd-run",
        "--user",
        "--scope",
        "-q",
        "-p",
        "Delegate=yes",
        "-p",
        "MemorySwapMax=0",
        "-p",
        "MemoryMax=512M",
    ];
    let probe = (Command::new(scope[0]).args(&scope[1..]).arg("true")).output_within(RUN_LIMIT);
    if !probe.is_ok_and(|o| o.status.success()) {
        eprintln!("skipped: systemd-run --user makes no memory-limited scope here");
        return;
    }
    let dir = limits_dir();
    let leaf = "cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup) && mkdir \"$cg/leaf\" && \
                echo 0 > \"$cg/leaf/cgroup.procs\" && ";
    assert_eq!(run_limits(dir.path(), &scope, leaf), LIMITS_OUT);
}

/// Maps `g` and prints its length.
const ONE: &str = r#"use std::fs::{Blocking, cwd};
use std::string::{print};

fn main() -> Int with Sys, Stdout {
    with Blocking {
        match cwd() {
            Ok(dir) => match dir.map(b"g") {
                Ok(m) => print(&f"mapped {m.bytes().len()}\n"),
                Err(e) => print(&f"refused: {e}\n"),
            },
            Err(_) => print(&f"no cwd\n"),
        };
        0
    }
}
"#;

/// A host map whose copy would pass the interpreter's memory limit (`MAX_MEMORY`, 256 MiB) is
/// refused `ENOMEM`, R-Path clause 8's refusal, for the program to read the file instead, and the
/// run goes on (decision 14303; it ended `inconclusive (memory limit exhausted)` before, where a
/// native binary maps the file and finishes).
#[test]
fn host_map_past_the_interpreters_memory_is_refused() {
    let dir = Scratch::new("cli-host-map-memory");
    std::fs::write(dir.join("one.weir"), ONE).expect("write one.weir");
    (std::fs::File::create(dir.join("g")).and_then(|f| f.set_len(300 << 20))).expect("sparse g");
    let (_, out, _) = super::weir_in(dir.path(), &["run", "one.weir"]);
    assert_eq!(
        out,
        "refused: Cannot allocate memory\noutcome: value 0\ntrace: \n"
    );
}

/// The refusal is of a copy past the interpreter's memory, not at it: `ONE` has 48 bytes charged
/// when it maps, so a file of `MAX_MEMORY` (256 MiB) less 48 bytes brings the run to the limit
/// exactly and is copied (the run then ends as its view's object passes the limit), and one byte
/// more is `ENOMEM`.
#[test]
fn host_map_is_refused_only_past_the_interpreters_memory() {
    let dir = Scratch::new("cli-host-map-at-memory");
    std::fs::write(dir.join("one.weir"), ONE).expect("write one.weir");
    let at = |len: u64| {
        (std::fs::File::create(dir.join("g")).and_then(|f| f.set_len(len))).expect("sparse g");
        super::weir_in(dir.path(), &["run", "one.weir"]).1
    };
    let limit: u64 = 256 << 20;
    let out = at(limit - 48);
    assert!(
        out.starts_with("outcome: inconclusive (memory limit exhausted"),
        "{out}"
    );
    assert_eq!(
        at(limit - 47),
        "refused: Cannot allocate memory\noutcome: value 0\ntrace: \n"
    );
}

/// A host map pays fuel for its copy as a read of the file does (`pay_bytes`): under 10000
/// fuel a 3-byte file maps and a 128 MiB one, 16384 fuel's worth, exhausts it.
#[test]
fn host_map_pays_fuel_for_its_copy() {
    let dir = Scratch::new("cli-host-map-fuel");
    std::fs::write(dir.join("one.weir"), ONE).expect("write one.weir");
    let g = dir.join("g");
    std::fs::write(&g, "abc").expect("write g");
    let run = || {
        let (_, out, _) = super::weir_in(dir.path(), &["run", "--max-fuel", "10000", "one.weir"]);
        out
    };
    assert_eq!(run(), "mapped 3\noutcome: value 0\ntrace: \n");
    (std::fs::File::options()
        .write(true)
        .open(&g)
        .and_then(|f| f.set_len(128 << 20)))
    .expect("grow g");
    assert!(run().starts_with("outcome: inconclusive (fuel limit exhausted"));
}

/// Makes `ready`, waits for a line, then maps `g` and says what the map answered.
const LATER: &str = r#"use std::buf::{Buf};
use std::fs::{Blocking, cwd};
use std::io::{read_line};
use std::string::{print};

fn main() -> Int with Sys, Stdin, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                let _ = dir.write_all(b"ready", b"");
                let line: Buf<u8> = Buf::new();
                let _ = read_line(&mut line);
                match dir.map(b"g") {
                    Ok(m) => print(&f"mapped {m.bytes().len()}\n"),
                    Err(e) => print(&f"refused: {e}\n"),
                };
                0
            },
            Err(_) => 1,
        }
    }
}
"#;

/// Decision 14232 for `weir run` under an address-space limit set once the interpreter runs
/// (`prlimit` on its pid at `ready`): its own size and 64 MiB, so a 100 MiB file, under
/// `MAX_MEMORY` and below every other limit, is `ENOMEM` for its mapping and copy. Without the
/// limit read (the room taken as no limit) the copy is made and its allocation fails.
#[test]
fn host_map_refused_by_the_address_space_left() {
    let dir = Scratch::new("cli-host-map-later");
    std::fs::write(dir.join("later.weir"), LATER).expect("write later.weir");
    (std::fs::File::create(dir.join("g")).and_then(|f| f.set_len(100 << 20))).expect("sparse g");
    let mut child = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["run", "later.weir"]))
        .current_dir(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn weir");
    let started = Instant::now();
    while !dir.join("ready").exists() {
        assert!(started.elapsed() < Duration::from_secs(30), "no ready");
        std::thread::sleep(Duration::from_millis(5));
    }
    let status = std::fs::read_to_string(format!("/proc/{}/status", child.id())).expect("status");
    let kib: u64 = (status.lines())
        .find_map(|l| l.strip_prefix("VmSize:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
        .expect("VmSize");
    let limit = (kib << 10) + (64 << 20);
    let set = (Command::new("prlimit"))
        .args([format!("--pid={}", child.id()), format!("--as={limit}")])
        .output_within(RUN_LIMIT)
        .expect("prlimit");
    assert!(set.status.success(), "prlimit: {set:?}");
    let mut stdin = child.stdin.take().expect("piped stdin");
    stdin.write_all(b"go\n").expect("write go");
    drop(stdin);
    let out = child.wait_with_output().expect("wait");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "refused: Cannot allocate memory\noutcome: value 0\ntrace: \n"
    );
}

/// Maps `f.txt`, makes `ready` and waits for a line; then prints the view.
const KEPT: &str = r#"use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Blocking, Dir, Fs, cwd};
use std::io::{read_line};

// Maps `f.txt`, makes `ready`, waits for a line and prints the view.
fn kept(dir: &Dir) -> Result<Unit, ErrorKind> with Fs, Stdin, Stdout, Alloc {
    let m = dir.map(b"f.txt")?;
    dir.write_all(b"ready", b"")?;
    let line: Buf<u8> = Buf::new();
    let _ = read_line(&mut line);
    Stdout.write_bytes(m.bytes());
    Ok(())
}

fn main() -> Int with Sys, Stdin, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                let _ = kept(&dir);
                0
            },
            Err(_) => 1,
        }
    }
}
"#;

/// Decision 14227: the interpreter's lease lasts only its copy, so a writer of the mapped file
/// opens it at once (with the lease kept it would wait the kernel's `lease-break-time`, 45 s by
/// default), and the view keeps the bytes of the map.
#[test]
fn host_map_lets_a_writer_through_after_its_copy() {
    let dir = Scratch::new("cli-host-map-kept");
    std::fs::write(dir.join("kept.weir"), KEPT).expect("write kept.weir");
    std::fs::write(dir.join("f.txt"), "old\n").expect("write f.txt");
    let mut child = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["run", "kept.weir"]))
        .current_dir(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn weir");
    let started = Instant::now();
    while !dir.join("ready").exists() {
        assert!(started.elapsed() < Duration::from_secs(30), "no ready");
        std::thread::sleep(Duration::from_millis(5));
    }
    let writing = Instant::now();
    std::fs::write(dir.join("f.txt"), "new\n").expect("rewrite f.txt");
    let waited = writing.elapsed();
    let mut stdin = child.stdin.take().expect("piped stdin");
    stdin.write_all(b"go\n").expect("write go");
    drop(stdin);
    let out = child.wait_with_output().expect("wait");
    assert!(
        waited < Duration::from_secs(10),
        "the writer waited {waited:?}"
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "old\noutcome: value 0\ntrace: \n"
    );
}
