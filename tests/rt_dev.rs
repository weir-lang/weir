//! The real I/O backend (`src/native/rt_dev.c`, decision 390): `tests/rt_dev/test.c` built with
//! clang on each host backend. A Linux kernel that refuses io_uring
//! fails the test unless `WEIR_ALLOW_NO_URING=1` makes it a skip.

mod common;

use std::path::Path;
use std::process::Command;

use common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};

#[test]
fn rt_dev_backends() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("rt-dev");
    let bin = dir.join("rt_dev_test");
    let st = Command::new(weir::native::clang())
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-pthread"])
        // A look-up ends in 0.4 s: the harness has a resolver of its own, which hangs.
        .arg("-DWEIR_DEV_LOOK_NS=INT64_C(400000000)")
        .arg(root.join("src/native/rt_dev.c"))
        .arg(root.join("tests/rt_dev/test.c"))
        .arg("-o")
        .arg(&bin)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        st.status.success(),
        "clang failed to build the rt_dev harness\n{}",
        String::from_utf8_lossy(&st.stderr)
    );

    #[cfg(target_os = "macos")]
    let backends = [("kqueue", "kqueue")];
    #[cfg(not(target_os = "macos"))]
    let backends = [("uring", "io_uring"), ("epoll", "epoll")];
    for (device, backend) in backends {
        if device == "uring" && common::uring_refused() {
            common::skip_or_fail(common::ALLOW_NO_URING, "the kernel refused io_uring");
            continue;
        }
        let out = Command::new(&bin)
            .env("WEIR_DEVICE", device)
            .output_within(RUN_LIMIT)
            .expect("run harness");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "{device}: harness failed\n{stdout}{stderr}"
        );
        assert_eq!(
            stdout,
            format!("backend {backend}\nok\n"),
            "{device}: unexpected harness output\n{stderr}"
        );
    }
}
