//! `std::command` with real children (docs/systems.md §28.1): children.weir, whose output is
//! children.txt, by both backends and under `weir run`.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use super::common::{OutputWithin, RUN_LIMIT, Scratch};
use super::{Bin, O2, O2_TSAN, REAL_BACKENDS, file_analysis, refused, tsan_skipped};

/// Each program of the directory that children.weir runs in, but for `sh`: its name, its text and
/// its mode.
const PROGRAMS: [(&str, &str, u32); 5] = [
    ("true", "#!/bin/sh\nexit 0\n", 0o755),
    ("false", "#!/bin/sh\nexit 1\n", 0o755),
    (
        "script",
        "#!/bin/sh\necho \"$1 $K\"\necho oops >&2\nexit 5\n",
        0o755,
    ),
    ("data", "#!/bin/sh\n", 0o644),
    ("junk", "hello", 0o755),
];

fn programs() -> Scratch {
    let dir = Scratch::new("children");
    std::fs::copy("/bin/sh", dir.join("sh")).expect("a shell");
    for (name, text, mode) in PROGRAMS {
        std::fs::write(dir.join(name), text).expect("write a program");
        std::fs::set_permissions(dir.join(name), PermissionsExt::from_mode(mode))
            .expect("its mode");
    }
    // Two directories of `PATH`'s, and what a link of the second leads to.
    let (first, second) = (dir.join("first"), dir.join("second"));
    std::fs::create_dir(&first).expect("a directory");
    std::fs::create_dir(&second).expect("a directory");
    let put = |at: PathBuf, text: &[u8], mode: u32| {
        std::fs::write(&at, text).expect("write a program");
        std::fs::set_permissions(at, PermissionsExt::from_mode(mode)).expect("its mode");
    };
    let shell = std::fs::read("/bin/sh").expect("a shell");
    put(first.join("tool"), b"", 0o644);
    put(first.join("plain"), b"", 0o644);
    put(first.join("only"), &shell, 0o111);
    put(
        second.join("tool"),
        b"#!/bin/sh\necho found\nexit 6\n",
        0o755,
    );
    put(second.join("only"), b"#!/bin/sh\nexit 7\n", 0o755);
    std::os::unix::fs::symlink("../second/tool", second.join("linked")).expect("a link");
    dir
}

/// The `PATH` that children.weir is started with in `dir`: entries that are left out, the two
/// directories, and where the shell finds its own tools. `junk` is in the working directory alone.
fn search_path(dir: &Scratch) -> String {
    let dir = dir.join(".").canonicalize().expect("its path");
    let dir = dir.display();
    format!(":.:first/..:{dir}/data:{dir}/missing:{dir}/first:{dir}/second:/usr/bin:/bin")
}

/// What the program that `run` starts printed in `programs`: `n` children in a row, `bytes` to each
/// output of one. It is started with two signals ignored and a descriptor more, which no child of its
/// is to have.
fn printed(run: &Command, n: &str, bytes: &str) -> String {
    let dir = programs();
    let out = (Command::new("sh").args(["-c", "trap '' HUP INT; exec \"$@\" 9</dev/null", "sh"]))
        .arg(run.get_program())
        .args(run.get_args())
        .args([n, bytes])
        .envs(run.get_envs().filter_map(|(k, v)| Some((k, v?))))
        // What children.weir's `variables` asks for.
        .envs([
            ("HOME", "/h"),
            ("USER", "u"),
            ("LANG", "C"),
            ("PATH", &search_path(&dir)),
        ])
        .current_dir(dir.join("."))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert!(out.stderr.is_empty(), "{out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// A thousand children in a row leave no descriptor and no zombie on either backend, and each end a
/// child can have is what its `ExitStatus` says. ThreadSanitizer, which follows no process that shares
/// its memory, reports nothing.
#[test]
fn children_end_as_they_did() {
    let at = Path::new("tests/native/children.weir");
    let an = file_analysis(at, include_str!("children.weir"));
    let bin = Bin::of(&an, O2);
    let tsan = (!tsan_skipped()).then(|| Bin::of(&an, O2_TSAN));
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for (bin, n) in [(Some(&bin), "1000"), (tsan.as_ref(), "20")] {
            let Some(bin) = bin else { continue };
            let mut c = Command::new(&bin.path);
            c.env("WEIR_DEVICE", device.name());
            c.env("TSAN_OPTIONS", "halt_on_error=1");
            let got = printed(&c, n, "10000000");
            assert_eq!(got, include_str!("children.txt"), "{device:?} {n}");
        }
    }
}

/// The interpreter starts the host's processes in a run that has its files.
#[test]
fn an_interpreted_program_has_real_children() {
    let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
    c.args([
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/tests/native/children.weir"),
        "--",
    ]);
    let got = printed(&c, "10", "200000");
    let want = concat!(include_str!("children.txt"), "outcome: value ()\ntrace: \n");
    assert_eq!(got, want);
}

/// A program that halts while two of its threads start children leaves none running.
#[test]
fn a_halt_leaves_no_child() {
    let at = Path::new("tests/native/children_halt.weir");
    let bin = Bin::of(&file_analysis(at, include_str!("children_halt.weir")), O2);
    let dir = Scratch::new("children-halt");
    let sleep = dir.join("sleep");
    std::fs::copy("/bin/sleep", &sleep).expect("a program");
    let sleep = sleep.canonicalize().expect("its path");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for i in 0..20 {
            let out = (Command::new(&bin.path).env("WEIR_DEVICE", device.name()))
                .current_dir(dir.join("."))
                .output_within(RUN_LIMIT)
                .expect("run");
            let said = String::from_utf8_lossy(&out.stderr);
            assert!(said.contains("index out of bounds"), "{out:?}");
            let runs = |pid: &str| std::fs::read_link(format!("/proc/{pid}/exe"));
            // One that was killed may end a moment after the program.
            let left = || {
                (std::fs::read_dir("/proc").expect("/proc").flatten())
                    .filter_map(|e| e.file_name().into_string().ok())
                    .filter(|pid| runs(pid).is_ok_and(|at| at == sleep))
                    .collect::<Vec<_>>()
            };
            let end = Instant::now() + Duration::from_secs(5);
            while !left().is_empty() && Instant::now() < end {
                std::thread::sleep(Duration::from_millis(5));
            }
            let left = left();
            for pid in &left {
                let _ = Command::new("kill").args(["-9", pid]).status();
            }
            assert!(left.is_empty(), "{device:?}, run {i}: {left:?} run on");
        }
    }
}

/// What finds programs, and a program it found, refuse every other op alike on the host and on the
/// simulated device (`tests/std/command_opaque.weir`, whose footer is the latter's).
#[test]
fn a_program_to_run_is_nothing_else() {
    let src = include_str!("../std/command_opaque.weir");
    let bin = Bin::of(
        &file_analysis(Path::new("tests/std/command_opaque.weir"), src),
        O2,
    );
    let want: String = (src.lines())
        .filter_map(|l| l.strip_prefix("//> "))
        .take_while(|l| !l.starts_with("outcome:"))
        .flat_map(|l| [l, "\n"])
        .collect();
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let dir = Scratch::new("children-opaque");
        let mut c = Command::new(&bin.path);
        c.env("WEIR_DEVICE", device.name());
        assert_eq!(beside(&mut c, &dir, "bin"), want, "{device:?}");
    }
    let dir = Scratch::new("children-opaque");
    let mut c = interpreted("tests/std/command_opaque.weir");
    let want = want + "outcome: value ()\ntrace: \n";
    assert_eq!(beside(&mut c, &dir, "bin"), want);
}

/// A process short of descriptors is told so, and `PATH` is the one it started with
/// (children_short.weir), whose one directory is named a hundred times. The interpreter calls no C.
#[test]
fn a_search_path_is_whole_or_an_error() {
    let src = include_str!("children_short.weir");
    let bin = Bin::of(
        &file_analysis(Path::new("tests/native/children_short.weir"), src),
        O2,
    );
    let dir = Scratch::new("children-short");
    std::fs::create_dir(dir.join("many")).expect("a directory");
    let p = dir.join("many").join("p");
    std::fs::write(&p, "#!/bin/sh\n").expect("write a program");
    std::fs::set_permissions(p, PermissionsExt::from_mode(0o755)).expect("its mode");
    let short = |run: &Command| {
        let mut c = Command::new("/bin/sh");
        c.args(["-c", "ulimit -n 40; exec \"$@\"", "sh"])
            .arg(run.get_program())
            .args(run.get_args());
        c
    };
    let want = "set: 0\nno search path: 24\nfound: 0\nno look-up: 24\nfound: 0\n";
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let mut c = short(&Command::new(&bin.path));
        c.env("WEIR_DEVICE", device.name());
        assert_eq!(beside(&mut c, &dir, "many"), want, "{device:?}");
    }
    let mut c = short(&interpreted("tests/native/children_short.weir"));
    let want = format!("{want}outcome: value ()\ntrace: \n");
    assert_eq!(beside(&mut c, &dir, "many"), want);
}

/// `weir run` of the repository's program `at`.
fn interpreted(at: &str) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
    c.arg("run")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join(at));
    c
}

/// What `run` printed in `dir`, its `PATH` a hundred times the directory `name` there.
fn beside(run: &mut Command, dir: &Scratch, name: &str) -> String {
    let at = dir.join(".").canonicalize().expect("its path").join(name);
    let path = vec![at.to_str().expect("UTF-8"); 100].join(":");
    let out = (run.current_dir(dir.join(".")).env("PATH", path))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert!(out.stderr.is_empty(), "{out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}
