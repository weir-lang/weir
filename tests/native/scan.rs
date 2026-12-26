//! `std::scan` natively (systems.md §18.8, decisions 7440–7449): its `tests/std/scan*.weir`
//! programs print their footers built for the x86-64 baseline, x86-64-v2 and x86-64-v3 with
//! `+pclmul` (the host's -O0 and -O2 builds are `std_programs_differential`'s), and its kernels
//! select the instructions they are written for.

use std::path::Path;

use super::common::{OutputWithin, Scratch, TOOL_LIMIT};
use super::{file_analysis, typed};
use weir::native::{self, EmitOpts, Feature, Target};

/// At x86-64-v3 with `+pclmul`, `find`'s loop is `vpcmpeqb` and `vpmovmskb` with no call, and a
/// count driven by `blocks` calls nothing either (the tail block's copy is inlined); the
/// classifier is `vpshufb`; `prefix_xor` is one `vpclmulqdq`. The IR is emitted as `weir build`
/// emits it for that target (`native::target_isa`), and each function is measured whole: made
/// external, so -O2 does not inline it into `main`.
#[test]
fn scan_kernels_select_their_instructions() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/scan_probe.weir");
    let src = std::fs::read_to_string(&path).expect("read the probe");
    let an = file_analysis(&path, &src);
    let features = [Feature {
        name: "pclmul".into(),
        on: true,
    }];
    let target = Target {
        cpu: Some("x86-64-v3"),
        features: &features,
    };
    let emit = EmitOpts {
        isa: native::target_isa(target).expect("clang's macros"),
        ..EmitOpts::new(an.sources())
    };
    let ir = native::emit_llvm(&typed(&an), emit)
        .expect("inside the slice")
        .ir;
    let kept = [
        "@w.fn_find__std__scan.",
        "@w.fn_lines.",
        "@w.fn_prefix_xor__std__scan.",
        "@w.fn_classes.",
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
    let dir = Scratch::new("native-scan");
    let file = dir.join("scan.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let out = std::process::Command::new(native::clang())
        .args([
            "-O2",
            "-S",
            "-Wno-override-module",
            "-march=x86-64-v3",
            "-mpclmul",
        ])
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
    let has = |name: &str, op: &str| ops(name).iter().any(|o| o == op);
    for (name, want) in [
        ("find__std__scan", ["vpcmpeqb", "vpmovmskb"].as_slice()),
        ("lines", &["vpcmpeqb", "vpmovmskb"]),
        ("prefix_xor__std__scan", &["vpclmulqdq"]),
        ("classes", &["vpshufb"]),
    ] {
        for op in want {
            assert!(has(name, op), "no `{op}` in `{name}`: {:?}", ops(name));
        }
        assert!(!has(name, "callq"), "a call in `{name}`: {:?}", ops(name));
    }
}
