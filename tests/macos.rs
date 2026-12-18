//! Small host differential for macOS CI. Also runs on Linux so the fixtures, commands
//! and expected reports are checked even without a Mac. The device-level cases are in rt_dev.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};

fn weir(dir: &Scratch) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_weir"));
    cmd.current_dir(dir.path())
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env_remove("WEIR_DEVICE");
    cmd
}

fn build(dir: &Scratch, src: &Path, flags: &[&str]) -> PathBuf {
    let bin = dir.join("program");
    let out = weir(dir)
        .arg("build")
        .args(flags)
        .arg(src)
        .arg("-o")
        .arg(&bin)
        .output_within(TOOL_LIMIT)
        .expect("weir build");
    assert!(out.status.success(), "{src:?} {flags:?}: {out:?}");
    bin
}

fn report(cmd: &mut Command) -> String {
    let cwd = Scratch::new("world");
    let out = cmd
        .current_dir(cwd.path())
        .env("WEIR_RT", "--report")
        .output_within(RUN_LIMIT)
        .expect("run");
    assert!(out.status.success(), "{cmd:?}: {out:?}");
    String::from_utf8(out.stdout).expect("report")
}

#[test]
fn native_matches_the_interpreter_on_device_and_simulator() {
    let dir = Scratch::new("platform");
    for file in [
        "examples/hello.weir",
        "tests/readme/realtime.weir",
        "tests/native/link.w",
        "tests/corpus/accept/A-io-loopback-fail-at.w",
        "tests/native/files.w",
        "tests/corpus/accept/A-fs-symlink-sim.w",
    ] {
        let src = Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
        let want = report(weir(&dir).arg("run").arg(&src).env("WEIR_DEVICE", "sim"));
        for flags in [&["-g"][..], &["-O"]] {
            let bin = build(&dir, &src, flags);
            let real = report(Command::new(&bin).env_remove("WEIR_DEVICE"));
            assert_eq!(real, want, "{file} {flags:?}: host");
            let sim = report(Command::new(&bin).env("WEIR_DEVICE", "sim"));
            assert_eq!(sim, want, "{file} {flags:?}: simulated");
        }
    }
}

#[test]
fn simulated_socket_errors_keep_the_language_numbers() {
    let dir = Scratch::new("platform-errno");
    let src =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/accept/A-net-shutdown-sim.w");
    let want = report(weir(&dir).arg("run").arg(&src).env("WEIR_DEVICE", "sim"));
    let bin = build(&dir, &src, &["-O"]);
    assert_eq!(report(Command::new(bin).env("WEIR_DEVICE", "sim")), want);
}

#[cfg(target_os = "macos")]
#[test]
fn a_supervisors_ignored_sigpipe_survives_rust_startup() {
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let out = Command::new("sh")
        .args(["-c", "trap '' PIPE; exec \"$0\" run examples/hello.weir"])
        .arg(env!("CARGO_BIN_EXE_weir"))
        .stdout(writer)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(9), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("Broken pipe"));
}

/// Running the result alone would not catch an Intel executable under Rosetta.
#[cfg(target_os = "macos")]
#[test]
fn builds_for_weirs_architecture_even_with_the_other_clang_default() {
    use std::os::unix::fs::PermissionsExt;

    let dir = Scratch::new("platform-arch");
    let (host, other) = if cfg!(target_arch = "x86_64") {
        ("x86_64", "arm64")
    } else {
        ("arm64", "x86_64")
    };
    let wrapper = dir.join("clang");
    std::fs::write(
        &wrapper,
        format!("#!/bin/sh\nexec \"$REAL_CLANG\" --target={other}-apple-macos13 \"$@\"\n"),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/cpu_lookup.w");
    let bin = dir.join("program");
    let out = weir(&dir)
        .env("REAL_CLANG", weir::native::clang())
        .env("WEIR_CLANG", wrapper)
        .args(["build", "-O"])
        .arg(src)
        .arg("-o")
        .arg(&bin)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let arch = Command::new("lipo")
        .arg("-archs")
        .arg(bin)
        .output()
        .unwrap();
    assert!(arch.status.success(), "{arch:?}");
    assert_eq!(String::from_utf8_lossy(&arch.stdout).trim(), host);
}

#[cfg(target_os = "macos")]
#[test]
fn deployment_floor_is_enforced_before_link() {
    let dir = Scratch::new("platform-deployment");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/hello.weir");
    for version in ["12.6", "not-a-version"] {
        let out = weir(&dir)
            .args(["build", "-o", "program"])
            .arg(&src)
            .env("MACOSX_DEPLOYMENT_TARGET", version)
            .output_within(TOOL_LIMIT)
            .unwrap();
        assert_eq!(out.status.code(), Some(7), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("MACOSX_DEPLOYMENT_TARGET"));
        assert!(!dir.join("program").exists());
    }
}

#[cfg(target_os = "macos")]
#[test]
fn confinement_is_not_silently_dropped() {
    let dir = Scratch::new("platform-confine");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/hello.weir");
    let out = weir(&dir)
        .args(["build", "--confine", "-o", "program"])
        .arg(src)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("Linux"));
    assert!(!dir.join("program").exists());
}

#[test]
fn a_wake_reaches_both_the_reaper_and_the_blocking_wait() {
    let dir = Scratch::new("platform-wake");
    let backend = if cfg!(target_os = "macos") {
        "kqueue"
    } else {
        "epoll"
    };
    for (source, value) in [
        (include_str!("native/reap_choice.w"), 111),
        (include_str!("native/sys_run_in_cancel.w"), 2),
    ] {
        let src = dir.join("wait.w");
        // No peer connects: let the kernel choose a port, without racing a reservation.
        std::fs::write(&src, source.replace("8080u16", "0u16")).unwrap();
        let bin = build(&dir, &src, &["-O"]);
        for _ in 0..4 {
            let got = report(Command::new(&bin).env("WEIR_DEVICE", backend));
            assert_eq!(got, format!("outcome: value {value}\ntrace: \n"));
        }
    }
}
