//! `weir bind` (research/ffi.md §4.4) over the host's libc headers and SQLite's: the raw layer
//! `--sym`, `--row` and `--const` write, and `--check` comparing linked externs with the headers
//! by ABI class.

use std::process::Command;

use super::common::{OutputWithin, Scratch, TOOL_LIMIT};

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

/// Two symbols map, with glibc's parameter names and `size_t` as `usize`; `printf` is
/// variadic, so it is named on stderr and the command exits 1.
#[test]
fn bind_sym_writes_the_raw_layer() {
    let (code, out, err) = bind(&[
        "--sym",
        "strnlen,memchr",
        "--sym",
        "printf",
        "string.h",
        "stdio.h",
    ]);
    assert_eq!(code, 1, "{out}{err}");
    let decls: Vec<&str> = out.lines().filter(|l| !l.starts_with("//")).collect();
    assert_eq!(
        decls,
        [
            "extern \"C\" fn strnlen(string: Ptr[foreign] u8, maxlen: usize) -> usize with {} link \"strnlen\" { loop {} }",
            "extern \"C\" fn memchr(s: Ptr[foreign] u8, c: i32, n: usize) -> Ptr[foreign] u8 with {} link \"memchr\" { loop {} }",
        ],
        "{out}"
    );
    assert!(
        out.starts_with("// weir bind --sym strnlen,memchr,printf string.h stdio.h: raw layer"),
        "{out}"
    );
    assert_eq!(
        err,
        "weir: bind: `printf`: is variadic: a refinement fixes its arity (research/ffi.md §4.4)\n"
    );
}

/// What `--sym` writes checks against the same headers, and `weir check` accepts it: the stub
/// model `loop {}` checks, and a `Ptr[foreign]` result is a linked extern's (W-Link).
#[test]
fn bind_sym_output_checks() {
    let dir = Scratch::new("bind-raw");
    let headers = ["stdlib.h", "string.h"];
    let (code, out, err) = bind(&["--sym", "labs,memchr", headers[0], headers[1]]);
    assert_eq!(code, 0, "{err}");
    let raw = dir.join("raw.w");
    std::fs::write(&raw, format!("{out}fn main() -> Int {{ 0 }}\n")).expect("write raw.w");
    let raw = raw.to_str().expect("a UTF-8 path");
    let (code, out, err) = bind(&["--check", raw, headers[0], headers[1]]);
    assert_eq!((code, out.matches(": ok\n").count()), (0, 2), "{out}{err}");
    let check = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["check", raw])
        .output_within(TOOL_LIMIT)
        .expect("weir check");
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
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

/// `tests/native/bind_wrong.w` declares `close` `(i64) -> i64`; unistd.h says `(i32) -> i32`.
#[test]
fn bind_check_reports_a_class_mismatch() {
    let wrong = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/native/bind_wrong.w");
    let (code, out, err) = bind(&["--check", wrong, "unistd.h"]);
    assert_eq!(code, 1, "{out}{err}");
    let want = "`c_close` links `close`: declared (i64) -> i64, the header (i32) -> i32\n";
    assert!(out.starts_with(wrong) && out.ends_with(want), "{out}");
}

/// Every linked extern of the native link test matches libc's and libm's headers.
#[test]
fn bind_check_accepts_the_link_test() {
    let link = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/native/link.w");
    let headers = ["string.h", "stdlib.h", "ctype.h", "math.h", "strings.h"];
    let args: Vec<&str> = ["--check", link].iter().chain(&headers).copied().collect();
    let (code, out, err) = bind(&args);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(out.lines().count(), 8, "{out}");
    assert!(out.lines().all(|l| l.ends_with(": ok")), "{out}");
    assert!(
        out.contains(&format!(
            "{link}:2:1: `c_strlen` links `strlen`: (ptr) -> u64: ok\n"
        )),
        "{out}"
    );
    assert!(
        out.contains("`c_bzero` links `bzero`: (ptr, u64) -> void: ok\n"),
        "{out}"
    );
}

/// A surface file is elaborated as `weir elaborate` does, with no manifest: its `link` checks.
#[test]
fn bind_check_reads_a_surface_file() {
    let dir = Scratch::new("bind-surface");
    let src = dir.join("abs.weir");
    std::fs::write(
        &src,
        "extern \"C\" fn c_abs(x: i32) -> i32 link \"abs\" {\n    x\n}\n\nfn main() -> Int {\n    Int::from(c_abs(-3i32))\n}\n",
    )
    .expect("write abs.weir");
    let src = src.to_str().expect("a UTF-8 path");
    let (code, out, err) = bind(&["--check", src, "stdlib.h"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            format!("{src}:1:1: `c_abs` links `abs`: (i32) -> i32: ok\n").as_str()
        ),
        "{err}"
    );
    let (code, out, _) = bind(&["--check", src, "string.h"]);
    assert_eq!(code, 1);
    assert!(
        out.ends_with("`c_abs` links `abs`: the headers declare no `abs`\n"),
        "{out}"
    );
}

/// A header clang cannot find exits 7 with clang's message; a usage error exits 2 with the
/// usage, as does a file that cannot be read.
#[test]
fn bind_failures_and_usage_errors() {
    let (code, out, err) = bind(&["--sym", "f", "no/such/header.h"]);
    assert_eq!((code, out.as_str()), (7, ""), "{err}");
    assert!(
        err.contains("no/such/header.h") && err.contains("not found"),
        "{err}"
    );
    let usage = "usage: weir bind [-I <dir>].. [-D <name>[=<value>]].. ([--row <atom>,..] [--sym <name>,..] [--const <name>,..] | --check <file.w|file.weir>) [--format human|short] <header>..\n";
    for (args, why) in [
        (
            &["--sym", "f", "--check", "x.w", "h.h"][..],
            "`--check` excludes `--sym`, `--const` and `--row`",
        ),
        (
            &["--row", "block", "--check", "x.w", "h.h"][..],
            "`--check` excludes `--sym`, `--const` and `--row`",
        ),
        (&["h.h"], "missing `--sym`, `--const` or `--check`"),
        (&["--sym", "f"], "missing <header>"),
        (
            &["--sym", "a,,b", "h.h"],
            "`--sym` takes symbol names, not `a,,b`",
        ),
        (
            &["--const", "A,1B", "h.h"],
            "`--const` takes C identifiers, not `A,1B`",
        ),
        (
            &["--const", "A);int x;(", "h.h"],
            "`--const` takes C identifiers, not `A);int x;(`",
        ),
        (
            &["--row", "block,", "--sym", "f", "h.h"],
            "`--row` takes effect names, not `block,`",
        ),
        (
            &["--row", "block", "--row", "Alloc", "--sym", "f", "h.h"],
            "`--row` given twice",
        ),
        (
            &["--row", "block", "--const", "A", "h.h"],
            "`--row` declares the externs of `--sym`, and there is none",
        ),
        (&["--bogus", "h.h"], "`weir bind` has no option `--bogus`"),
        (
            &["--check", "x.w", "--check", "y.w", "h.h"],
            "`--check` given twice",
        ),
    ] {
        let (code, out, err) = bind(args);
        assert_eq!(
            (code, out.as_str(), err),
            (2, "", format!("weir: {why}\n{usage}")),
            "{args:?}"
        );
    }
    let (code, _, err) = bind(&["--check", "/no/such/file.w", "string.h"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.starts_with("/no/such/file.w: "), "{err}");
    let (code, out, _) = bind(&["--help"]);
    assert_eq!(code, 0);
    assert!(out.contains(usage), "{out}");
}

/// `weir check` of `src` written to `dir/name`: its exit code and stderr.
fn weir_check(dir: &Scratch, name: &str, src: &str) -> (bool, String) {
    let path = dir.join(name);
    std::fs::write(&path, src).expect("write program");
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .arg("check")
        .arg(&path)
        .output_within(TOOL_LIMIT)
        .expect("weir check");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// `--row block` writes an authority extern, a row and no block (W-Link clause 2), which a
/// foreign effect's `link` handler calls: the program checks, and `--check` compares the
/// body-less extern with the header as it does a pure one.
#[test]
fn bind_row_writes_authority_externs() {
    let (code, out, err) = bind(&["--row", "block", "--sym", "close", "unistd.h"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        "// weir bind --row block --sym close unistd.h: raw layer, ABI-plain types; refine each type by its ABI class; the effect's `model` handler is each extern's model (research/ffi.md §4.4, research/foreign-effects.md)\nextern \"C\" fn close(fd: i32) -> i32 with { block } link \"close\";\n"
    );
    let dir = Scratch::new("bind-row");
    let prog = format!(
        "{out}effect Desc {{ tail op shut(fd: i32) -> i32; }}\nhandler DescLib for Desc link {{ tail shut(fd: i32) {{ close(fd) }} }}\nhandler DescSim for Desc model {{ tail shut(fd: i32) {{ 0i32 -% 1i32 }} }}\nfn main[f: Desc]() -> Int {{ if f.shut(99i32) == 0i32 {{ 0 }} else {{ 1 }} }}\n"
    );
    let (ok, err) = weir_check(&dir, "desc.w", &prog);
    assert!(ok, "{err}");
    let path = dir.join("desc.w");
    let path = path.to_str().expect("a UTF-8 path");
    let (code, out, err) = bind(&["--check", path, "unistd.h"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            format!("{path}:2:1: `close` links `close`: (i32) -> i32: ok\n").as_str()
        ),
        "{err}"
    );
}

/// `--const` writes integer macros and enumerators as `const`s typed by their C type, a
/// negative one as `0 -% m` (the minimum in two steps), which `weir check` accepts; a string,
/// pointer or undeclared name is refused on stderr and the command exits 1.
#[test]
fn bind_const_writes_header_constants() {
    let (code, out, err) = bind(&[
        "--const",
        "EOF,INT_MIN,ULONG_MAX,SEEK_END,SOCK_STREAM",
        "--const",
        "stdin,P_tmpdir,NOPE",
        "stdio.h",
        "limits.h",
        "sys/socket.h",
    ]);
    assert_eq!(code, 1, "{out}{err}");
    let consts: Vec<&str> = out.lines().filter(|l| !l.starts_with("//")).collect();
    assert_eq!(
        consts,
        [
            "const EOF: i32 = 0 -% 1;",
            "const INT_MIN: i32 = 0 -% 2147483647 -% 1;",
            "const ULONG_MAX: u64 = 18446744073709551615;",
            "const SEEK_END: i32 = 2;",
            "const SOCK_STREAM: i32 = 1;",
        ],
        "{out}"
    );
    let refused: Vec<&str> = err.lines().collect();
    assert_eq!(refused.len(), 3, "{err}");
    for (line, name) in refused.iter().zip(["stdin", "P_tmpdir", "NOPE"]) {
        assert!(
            line.starts_with(&format!(
                "weir: bind: `{name}`: is not an integer constant: "
            )),
            "{err}"
        );
    }
    assert!(err.contains("undeclared identifier 'NOPE'"), "{err}");
    let dir = Scratch::new("bind-const");
    let (ok, err) = weir_check(
        &dir,
        "consts.w",
        &format!("{out}fn main() -> Int {{ 0 }}\n"),
    );
    assert!(ok, "{err}");
}

/// The committed raw layer of SQLite (`examples/ffi/sqlite/sqlite3_raw.w`) is what the command
/// on its first line writes today, as `weir interface --check` holds an interface: a header
/// change is a reviewed diff. Its externs check against the header, and the layer checks.
#[test]
fn sqlite_raw_layer_is_regenerated() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/ffi/sqlite/sqlite3_raw.w"
    );
    let committed = std::fs::read_to_string(path).expect("read sqlite3_raw.w");
    let command = (committed.lines().next())
        .and_then(|l| l.strip_prefix("// weir bind "))
        .and_then(|l| l.split_once(": raw layer"))
        .map(|(args, _)| args)
        .expect("a first line naming the command");
    let args: Vec<&str> = command.split_whitespace().collect();
    let (code, out, err) = bind(&args);
    assert_eq!(code, 0, "needs SQLite's header (`sqlite3.h`): {err}");
    assert_eq!(
        out, committed,
        "regenerate it: weir bind {command} > examples/ffi/sqlite/sqlite3_raw.w"
    );
    let (code, out, err) = bind(&["--check", path, "sqlite3.h"]);
    assert_eq!((code, out.matches(": ok\n").count()), (0, 11), "{out}{err}");
    let dir = Scratch::new("bind-sqlite");
    let (ok, err) = weir_check(
        &dir,
        "raw.w",
        &format!("{committed}fn main() -> Int {{ 0 }}\n"),
    );
    assert!(ok, "{err}");
}
