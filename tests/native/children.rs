//! `std::command` with real children (docs/systems.md §28.1): children.weir, whose output is
//! children.txt, by both backends and under `weir run`.

use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

use super::common::{OutputWithin, RUN_LIMIT, Scratch};
use super::{Bin, O2, REAL_BACKENDS, file_analysis, refused};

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
    dir
}

/// What `run` printed in `programs`: `n` children in a row, `bytes` to each output of one.
fn printed(run: &mut Command, n: &str, bytes: &str) -> String {
    let dir = programs();
    let out = (run.args([n, bytes]).current_dir(dir.join(".")))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert!(out.stderr.is_empty(), "{out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// A thousand children in a row leave no descriptor and no zombie on either backend, and each end a
/// child can have is what its `ExitStatus` says.
#[test]
fn children_end_as_they_did() {
    let at = Path::new("tests/native/children.weir");
    let bin = Bin::of(&file_analysis(at, include_str!("children.weir")), O2);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let mut c = Command::new(&bin.path);
        let got = printed(c.env("WEIR_DEVICE", device.name()), "1000", "10000000");
        assert_eq!(got, include_str!("children.txt"), "{device:?}");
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
    let got = printed(c.env_remove("WEIR_DEVICE"), "10", "200000");
    let want = concat!(include_str!("children.txt"), "outcome: value ()\ntrace: \n");
    assert_eq!(got, want);
}
