//! The runtime written in Weir (`selfhost/rt/`, docs/research/selfhost-rt.md), with no C and no clang
//! anywhere: `selfhost/asm.weir` compiles its parts to objects and links programs with them alone, and
//! each ends and traces as `weir run` says.
//!
//! As the other suites of selfhost/, in no landing that leaves selfhost/ as it is. The runtime from Weir is Linux's on
//! x86-64, so elsewhere there is nothing here to run.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use common::{OutputWithin, Scratch, par_map};
use selfhost::ASM;

/// The libraries the runtime is made of, each a file of `selfhost/rt`.
const PARTS: [&str; 15] = [
    "alone", "arena", "files", "handles", "heap", "lock", "malloc", "math", "mem", "reactor",
    "report", "resolve", "sched", "sim", "trace",
];

/// Programs that together call every part: tasks and their device ops, files and sockets of the
/// simulator, groups, cancels, threads, owners, floats, halts, handles.
const PROGRAMS: [&str; 15] = [
    "examples/hello.weir",
    "examples/forkjoin.weir",
    "examples/raft/find_ack.weir",
    "examples/raft/wal_search.weir",
    "examples/http/blocking_selftest.weir",
    "tests/corpus/accept/A-answer-copy.w",
    "tests/corpus/accept/A-export-handle.w",
    "tests/corpus/accept/A-fs-symlink-long-sim.w",
    "tests/corpus/accept/A-group-cancel-submit-after.w",
    "tests/corpus/accept/A-io-listen-any-serves-loopback.w",
    "tests/corpus/accept/A-io-loopback-reap-earliest.w",
    "tests/corpus/accept/A-io-sys-run-sleepers-wake-in-deadline-order.w",
    "tests/corpus/accept/A-reap-sibling-emptied-table.w",
    "tests/corpus/accept/A-simd-add-trap.w",
    "tests/corpus/accept/A-sys-realtime-sim.w",
];

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn weir(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .env("WEIR_DEVICE", "sim")
        .args(args)
        .output()
        .expect("run weir")
}

fn utf8(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// The runtime's objects the assembler made.
struct Toolchain {
    dir: Scratch,
    parts: Vec<PathBuf>,
}

impl Toolchain {
    fn new() -> Toolchain {
        let dir = Scratch::new("selfhost-rt");
        let asm = ASM.exe();
        let parts = par_map(&PARTS, |part| {
            let source = format!("selfhost/rt/{part}.weir");
            let made = Command::new(&asm)
                .current_dir(root())
                .args(["--check", "--library", &source])
                .output()
                .expect("run asm");
            let said = String::from_utf8_lossy(&made.stderr);
            assert!(made.status.success(), "{source}: {said}");
            let object = dir.join(format!("{part}.o"));
            std::fs::write(&object, &made.stdout).expect("write an object");
            object
        });
        Toolchain { dir, parts }
    }

    /// Compiles the program at `path` with `asm` and links it with the runtime alone.
    fn build(&self, asm: &Path, path: &Path, to: &Path) -> Output {
        Command::new(asm)
            .current_dir(root())
            .arg(path)
            .args(&self.parts)
            .args(["-o", utf8(to)])
            .output()
            .expect("run asm")
    }
}

/// What a run printed, the site of a halt cut: a program elaborated first has its lines elsewhere.
fn without_sites(out: &[u8]) -> String {
    let text = String::from_utf8_lossy(out);
    let lines = text.lines().map(|l| match l.rsplit_once("\" at ") {
        Some((said, _)) if l.starts_with("outcome: halt ") => format!("{said}\""),
        _ => l.to_string(),
    });
    lines.collect::<Vec<_>>().join("\n")
}

#[test]
fn programs_with_no_c_run_as_weir_run_says() {
    let tools = Toolchain::new();
    let bad = par_map(&PROGRAMS, |name| {
        let dir = Scratch::new("selfhost-rt-run");
        let (whole, exe) = (dir.join("p.w"), dir.join("p"));
        let elaborated = weir(&["elaborate", name]);
        assert!(elaborated.status.success(), "{name}: {elaborated:?}");
        std::fs::write(&whole, &elaborated.stdout).expect("write the program");
        let built = tools.build(&ASM.exe(), &whole, &exe);
        if !built.status.success() {
            let why = String::from_utf8_lossy(&built.stderr).into_owned();
            return Some(format!("{name}: {:?}: {why}", built.status.code()));
        }
        let ran = Command::new(&exe)
            .current_dir(dir.path())
            .env("WEIR_RT", "--sequential-par --report")
            .env("WEIR_DEVICE", "sim")
            .output_within(Duration::from_secs(10));
        let Ok(ran) = ran else {
            return Some(format!("{name}: it never ends"));
        };
        let (got, want) = (
            without_sites(&ran.stdout),
            without_sites(&weir(&["run", name]).stdout),
        );
        (got != want).then(|| format!("{name}: got {got:?}, `weir run` {want:?}"))
    });
    let bad: Vec<String> = bad.into_iter().flatten().collect();
    for b in &bad {
        eprintln!("DRIFT {}", b.replace('\n', " / "));
    }
    assert!(bad.is_empty(), "{} programs differ", bad.len());
}

/// The assembler linked with no C makes itself again, and the runtime's objects, byte for byte.
#[test]
fn stage_the_toolchain_with_no_c_makes_itself() {
    let tools = Toolchain::new();
    let main = Path::new("selfhost/asm.weir");
    let (second, third) = (tools.dir.join("second"), tools.dir.join("third"));
    let built = tools.build(&ASM.exe(), main, &second);
    assert!(built.status.success(), "{built:?}");
    let built = tools.build(&second, main, &third);
    assert!(built.status.success(), "the second stage: {built:?}");
    let read = |p: &Path| std::fs::read(p).expect("a stage");
    assert!(
        read(&second) == read(&third),
        "the third stage differs from the second"
    );
    for (part, object) in PARTS.iter().zip(&tools.parts) {
        let source = format!("selfhost/rt/{part}.weir");
        let made = Command::new(&second)
            .current_dir(root())
            .args(["--library", &source])
            .output()
            .expect("run the second stage");
        assert!(made.status.success(), "{source}: {:?}", made.status);
        assert!(made.stdout == read(object), "{source}: another object");
    }
}
