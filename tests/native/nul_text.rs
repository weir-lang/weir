//! A `Str` may hold a NUL (docs/syntax.md "Tokens"): every place the runtime reads one takes its
//! length, as the interpreter does, and none stops at its first NUL.

use super::common::{OutputWithin, RUN_LIMIT};
use super::{Bin, O2, all_in_slice};

/// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
#[test]
fn str_with_nul_differential() {
    all_in_slice(&[
        ("event", r#"fn main() -> Int { event("a\0b"); 1 }"#),
        (
            "stderr",
            r#"fn main[e: Stderr]() -> Int { e.write("a\0b\nq\n"); e.write("\0"); e.write_bytes(b"x\0y"); 1 }"#,
        ),
        (
            "signal",
            r#"fn main[s: Signal]() -> Int { s.store("m\0n"); 1 }"#,
        ),
        (
            "panic",
            r#"fn main[p: Panic]() -> Int { p.panic("a\0b\n\"é") }"#,
        ),
        (
            "panic-detail",
            r#"fn main[p: Panic]() -> Int { panic_detail[p]("m\0n", b"x\0y\xff\n\"") }"#,
        ),
        (
            "expect",
            r#"fn main[p: Panic]() -> Int { expect<Int>[p](None<Int>(), "m\0n") }"#,
        ),
        ("fatal", r#"fn main[f: Fatal]() -> Int { f.fatal("m\0n") }"#),
        (
            "throw",
            r#"fn main[t: Throw]() -> Int { t.throw("a\0b\n\"é\\") }"#,
        ),
        ("result", r#"fn main() -> Str { "a\0b\n\"q\"\\é\t\u{7f}" }"#),
        (
            "result-array",
            r#"fn main() -> Array[2] Str { ["a\0b", "\0"] }"#,
        ),
        (
            "result-option",
            r#"fn main() -> Option<Str> { Some<Str>("a\0b") }"#,
        ),
    ]);
}

/// A plain binary's standard error: the bytes a program writes, then its halt's or unwind's line.
#[test]
fn str_with_nul_reaches_stderr() {
    for (src, want) in [
        (
            r#"fn main[e: Stderr]() -> Int { e.write("a\0b\n"); 1 }"#,
            &b"a\0b\n"[..],
        ),
        (
            r#"fn main[t: Throw]() -> Int { t.throw("a\0b") }"#,
            b"unwind \"a\\0b\"\n",
        ),
        (
            r#"fn main[f: Fatal]() -> Int { f.fatal("a\0b") }"#,
            b"halt \"a\\0b\" at 1:30\n",
        ),
    ] {
        let bin = Bin::build(src, O2);
        let mut plain = bin.command(super::Device::Sim, None);
        plain.env_remove("WEIR_RT");
        let out = plain.output_within(RUN_LIMIT).expect("run");
        let got = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(got, String::from_utf8_lossy(want), "{src}");
    }
}
