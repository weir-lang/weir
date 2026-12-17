//! `weir build` asks its compiler's version before it compiles anything: LLVM's clang 23.1 or
//! newer builds, and anything else is refused in one line with the toolchain's exit status.

use std::path::Path;
use std::process::Command;

use super::common::{OutputWithin, Scratch, TOOL_LIMIT};

/// `weir build` of a one-line program with `WEIR_CLANG` naming `fake_clang.sh`, whose
/// `--version` answers `version`: the exit status and stderr.
fn build_with(version: &str) -> (Option<i32>, String) {
    let fake = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/fake_clang.sh");
    let dir = Scratch::new("cli-clang");
    let src = dir.join("ok.w");
    std::fs::write(&src, "fn main() -> Int { 0 }\n").expect("write the program");
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .env("WEIR_CLANG", &fake)
        .env("FAKE_CLANG_VERSION", version)
        .args(["build", "-o"])
        .arg(dir.join("out"))
        .arg(&src)
        .output_within(TOOL_LIMIT)
        .expect("weir build");
    assert!(
        out.stdout.is_empty() && !dir.join("out").exists(),
        "{version}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    (
        out.status.code(),
        stderr.replace(&*fake.to_string_lossy(), "FAKE"),
    )
}

/// An LLVM clang older than 23.1 (a 23.0 trunk build, which may predate the inliner's check of
/// CPU features under `alwaysinline`, among them), Apple's clang (numbered by Xcode's releases)
/// and a compiler that names no clang version are each refused with exit status 7 and one line
/// naming what was found and what is needed, the fake compiler never asked to compile; clang
/// 23.1.0 passes the gate (`MIN_CLANG`), so the fake's failing compile is what ends that build.
#[test]
fn clang_version_gate() {
    let older = |found: &str| {
        format!(
            "weir: weir build needs clang 23.1 or newer; found clang {found} (`FAKE`); set \
             WEIR_CLANG to a newer one\n"
        )
    };
    let refused = [
        ("Ubuntu clang version 18.1.3 (1ubuntu1)", older("18.1.3")),
        ("clang version 22.1.8", older("22.1.8")),
        (
            "clang version 23.0.0git (https://github.com/llvm/llvm-project 0a1b2c3)",
            older("23.0.0git"),
        ),
        (
            "Apple clang version 17.0.0 (clang-1700.0.13.3)",
            "weir: weir build needs LLVM's clang 23.1 or newer; found Apple clang 17.0.0 \
             (`FAKE`), which Apple numbers by its own releases; set WEIR_CLANG to an LLVM clang\n"
                .to_string(),
        ),
        (
            "cc (GCC) 15.2.1 20260103",
            "weir: weir build needs clang 23.1 or newer; `FAKE --version` names no clang \
             version; set WEIR_CLANG to a clang\n"
                .to_string(),
        ),
    ];
    for (version, want) in refused {
        assert_eq!(build_with(version), (Some(7), want), "{version}");
    }
    let (status, stderr) = build_with("clang version 23.1.0");
    assert!(
        status == Some(7) && stderr.contains("fake clang asked to compile"),
        "clang 23.1.0 did not pass the gate: {stderr}"
    );
}

/// `--target-cpu native` is whatever CPU the driver resolves on the host building, so two hosts
/// sharing a cache never link each other's objects.
#[test]
fn a_native_cpu_build_reuses_no_object_another_host_compiled() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Scratch::new("cli-clang-host");
    let wrapper = dir.join("clang.sh");
    // The real driver, answering `-###` as it would on host `$FAKE_HOST`.
    let script = format!(
        "#!/bin/sh\n'{}' \"$@\"\ns=$?\nfor a; do [ \"$a\" = '-###' ] && echo \"host $FAKE_HOST\" >&2; done\nexit $s\n",
        weir::native::clang()
    );
    std::fs::write(&wrapper, script).expect("write the wrapper");
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::write(dir.join("ok.w"), "fn main() -> Int { 0 }\n").expect("write the program");
    let objects = |host: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .env("WEIR_CLANG", &wrapper)
            .env("FAKE_HOST", host)
            .env("XDG_CACHE_HOME", dir.path())
            .args(["build", "--target-cpu", "native", "ok.w", "-o", "out"])
            .output_within(TOOL_LIMIT)
            .expect("weir build");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{err}");
        (std::fs::read_dir(dir.join("weir")).unwrap().flatten())
            .filter(|e| e.path().extension().is_some_and(|x| x == "o"))
            .count()
    };
    let here = objects("a");
    assert_eq!(objects("a"), here);
    assert_eq!(objects("b"), 2 * here);
}
