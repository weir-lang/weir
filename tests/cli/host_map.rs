//! `weir run`'s `Dir::map` of host files (R-Path clauses 6 to 8, decisions 14227, 14231-14234,
//! 14250, 14251): the interpreter, the oracle, holds a snapshot as the native runtime does and
//! refuses what it refuses, so the mutation pass, which runs no tests/native.rs, sees every
//! branch of `files::lease` and `mapped` here. A module of tests/cli.rs.

use std::path::Path;
use std::process::Command;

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
            print(f"refused at depth {n}: {e}\n");
            0
        },
    }
}

// What `map` answers for `path`.
fn said(dir: &Dir, what: Str, path: &[u8]) with Fs, Stdout {
    match dir.map(path) {
        Ok(_) => print(f"{what}: mapped\n"),
        Err(e) => print(f"{what}: {e}\n"),
    }
}

fn main() -> Int with Sys, Stdout, Alloc {
    with Blocking {
        match cwd() {
            Ok(dir) => {
                print(f"mapped {deep(&dir, 300)}\n");
                said(&dir, "a FIFO", b"q");
                match dir.create(b"w") {
                    Ok(w) => {
                        said(&dir, "open for writing", b"w");
                        let _ = w.close();
                    },
                    Err(_) => print(f"no w\n"),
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
