//! `std::base64` natively (decisions 7485–7489): its `tests/std/base64*.weir` programs print what
//! the interpreter prints when built for the x86-64 baseline, x86-64-v2 (SSSE3's `pshufb`) and
//! x86-64-v3 (AVX2's `vpshufb ymm`), each at -O0 and -O2, and its encode and decode steps
//! select the instructions they are written for.

use std::path::Path;

use super::common::{self, OutputWithin, Scratch, TOOL_LIMIT};
use super::{Bin, Device, file_analysis, typed};
use weir::native::{self, BuildOpts, EmitOpts, OptLevel, Target};

/// The `//> ` lines that close `src`, as a native run with `--report` prints them.
fn footer(src: &str) -> String {
    (src.lines())
        .filter_map(|l| l.strip_prefix("//> "))
        .map(|l| format!("{l}\n"))
        .collect::<String>()
        .replace("trace:\n", "trace: \n")
}

/// Each `tests/std/base64*.weir` program with a `main` (`base64.weir`'s `#[test]`s run natively
/// at the host's level in `std_programs_differential`) prints its footer at every x86 level and
/// both optimisation levels: the vector steps split to two `xmm` halves at the baseline (with no
/// `pshufb`, a byte-wise lookup) and at v2, and run whole in `ymm` at v3.
#[test]
fn base64_programs_at_each_x86_level() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<_> = (common::case_files_ext(root, "tests/std", "weir").into_iter())
        .filter(|p| (p.file_name()).is_some_and(|n| n.to_string_lossy().starts_with("base64")))
        .filter(|p| (std::fs::read_to_string(p)).is_ok_and(|s| s.contains("\nfn main(")))
        .collect();
    assert!(files.len() >= 6, "no std::base64 programs in tests/std/");
    let mut cases = Vec::new();
    for f in &files {
        for cpu in ["x86-64", "x86-64-v2", "x86-64-v3"] {
            for opt in [OptLevel::O0, OptLevel::O2] {
                cases.push((f, cpu, opt));
            }
        }
    }
    common::par_map(&cases, |(path, cpu, opt)| {
        let src = std::fs::read_to_string(path).expect("read std program");
        let an = file_analysis(path, &src);
        let opts = BuildOpts {
            opt: *opt,
            target: Target {
                cpu: Some(cpu),
                features: &[],
            },
            ..BuildOpts::O0
        };
        let out = Bin::of(&an, opts).run(Device::Sim, &[]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            footer(&src),
            "{} at {cpu} {opt:?}",
            path.display()
        );
    });
}

/// At x86-64-v3, emitted for the target as `weir build` emits it, the encode step is one
/// `vpshufb` to spread the input and one to look up each letter's offset, the decode step two
/// for the classification, one for the offsets, one `vpmaddubsw` and one `vpmaddwd` to join the
/// values (decision 7515) and one `vpshufb` to pack, and neither loop calls anything. Each
/// function is measured whole: made external, so -O2 does not inline it into its caller.
#[test]
fn base64_steps_select_their_instructions() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/base64_probe.weir");
    let src = std::fs::read_to_string(&path).expect("read the probe");
    let an = file_analysis(&path, &src);
    let target = Target {
        cpu: Some("x86-64-v3"),
        features: &[],
    };
    let emit = EmitOpts {
        isa: native::target_isa(target).expect("clang's macros"),
        ..EmitOpts::new(an.sources())
    };
    let ir = native::emit_llvm(&typed(&an), emit)
        .expect("inside the slice")
        .ir;
    let kept = [
        "@w.fn_encode_steps__std__base64.",
        "@w.fn_decode_steps__std__base64.",
    ];
    let ir: String = (ir.lines())
        .map(|l| {
            let l = if kept.iter().any(|f| l.contains(f)) {
                l.replacen("define internal ", "define ", 1)
            } else {
                l.to_string()
            };
            l + "\n"
        })
        .collect();
    let dir = Scratch::new("native-base64");
    let file = dir.join("base64.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let out = std::process::Command::new(native::clang())
        .args(["-O2", "-S", "-Wno-override-module", "-march=x86-64-v3"])
        .args(["-o", "-"])
        .arg(&file)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let asm = String::from_utf8_lossy(&out.stdout);
    // The mnemonics of function `name`.
    let ops = |name: &str| -> Vec<String> {
        let body = (asm.split("\n.Lfunc_end"))
            .find_map(|f| f.split_once(&format!("\nw.fn_{name}.")).map(|(_, b)| b))
            .unwrap_or_else(|| panic!("no `{name}` in:\n{asm}"));
        (body.lines())
            .filter(|l| l.starts_with('\t'))
            .filter_map(|l| l.split_whitespace().next())
            .filter(|op| !op.starts_with('.'))
            .map(str::to_string)
            .collect()
    };
    for (name, shuffles) in [
        ("encode_steps__std__base64", 2),
        ("decode_steps__std__base64", 4),
    ] {
        let ops = ops(name);
        let n = ops.iter().filter(|o| *o == "vpshufb").count();
        assert!(n >= shuffles, "{n} `vpshufb` in `{name}`: {ops:?}");
        assert!(
            !ops.iter().any(|o| o == "callq"),
            "a call in `{name}`: {ops:?}"
        );
    }
    let ops = ops("decode_steps__std__base64");
    for madd in ["vpmaddubsw", "vpmaddwd"] {
        let n = ops.iter().filter(|o| *o == madd).count();
        assert_eq!(n, 1, "`{madd}` in the decode step: {ops:?}");
    }
    // The validation `!ok.all()` is one `vptest` of the two classes, right after their lookups
    // (decision 7516): the error path's `vpmovmskb` comes after it.
    let test = ops.iter().position(|o| o == "vptest");
    let movmsk = ops.iter().position(|o| o == "vpmovmskb");
    assert!(
        test.is_some_and(|t| ops[t - 2..t] == ["vpshufb", "vpshufb"]),
        "the decode step's validation: {ops:?}"
    );
    assert!(
        test.is_some_and(|t| movmsk.is_none_or(|m| t < m)),
        "the decode step's validation: {ops:?}"
    );
}
