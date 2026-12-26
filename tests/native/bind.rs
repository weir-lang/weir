//! `weir bind` (research/ffi.md §4.4) over the host's libc headers and SQLite's: the raw layer
//! `--sym`, `--row` and `--const` write, and `--check` comparing linked externs with the headers
//! by ABI class.

use std::process::Command;

use super::common::{OutputWithin, TOOL_LIMIT};

/// `weir bind` with `args`: its exit code, stdout and stderr.
fn bind(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .arg("bind")
        .args(args)
        .output_within(TOOL_LIMIT)
        .expect("weir bind");
    (
        out.status.code().expect("an exit code"),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// The acceptance program of FFI step 2: `--sym strnlen,memchr`'s declarations refined by ABI
/// class (a view for `strnlen`'s pointer and length, an `Option` for `memchr`'s nullable result)
/// pass `--check`, and the binary calling libc prints what `weir run` prints of the models.
#[test]
fn bound_program_checks_and_agrees_with_its_models() {
    let prog = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/native/bind.w");
    let (code, out, err) = bind(&["--check", prog, "string.h"]);
    assert_eq!(code, 0, "{out}{err}");
    for line in [
        "`strnlen` links `strnlen`: (ptr, u64) -> u64: ok",
        "`memchr` links `memchr`: (ptr, i32, u64) -> ptr: ok",
    ] {
        assert!(out.contains(line), "{line} in:\n{out}");
    }
    super::all_in_slice(&[("bind.w", include_str!("bind.w"))]);
}
