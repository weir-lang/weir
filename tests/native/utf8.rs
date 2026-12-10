//! `std::utf8` natively (systems.md §18.8, decisions 7450–7459): its `tests/std/utf8*.weir`
//! programs print their footers built at -O0 and -O2 for the x86-64 baseline (sixteen byte loads
//! per lookup), x86-64-v2 (SSSE3's `pshufb`) and x86-64-v3 (AVX2's), and `valid_up_to`'s block
//! loop is `vpshufb` with no call at x86-64-v3.

use std::collections::BTreeMap;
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

/// Each `tests/std/utf8*.weir` program prints its footer at -O0 and -O2 for each x86-64 level.
#[test]
fn utf8_programs_at_each_x86_level() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<_> = (common::case_files_ext(root, "tests/std", "weir").into_iter())
        .filter(|p| (p.file_name()).is_some_and(|n| n.to_string_lossy().starts_with("utf8")))
        .collect();
    assert!(files.len() >= 4, "no std::utf8 programs in tests/std/");
    let builds = ["x86-64", "x86-64-v2", "x86-64-v3"]
        .into_iter()
        .flat_map(|cpu| [(cpu, OptLevel::O0), (cpu, OptLevel::O2)]);
    let cases: Vec<_> = (files.iter())
        .flat_map(|f| builds.clone().map(move |b| (f, b)))
        .collect();
    common::par_map(&cases, |(path, (cpu, opt))| {
        let src = std::fs::read_to_string(path).expect("read std program");
        let opts = BuildOpts {
            opt: *opt,
            target: Target {
                cpu: Some(cpu),
                features: &[],
            },
            ..BuildOpts::O0
        };
        let out = Bin::of(&file_analysis(path, &src), opts).run(Device::Sim, &[]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            footer(&src),
            "{} at {cpu} {opt:?}",
            path.display()
        );
    });
}

/// At x86-64-v3, `valid_up_to` (made external, so -O2 does not inline it into `main`) holds
/// `vpshufb` in its block loop, which calls nothing: the block check is inlined. The IR is
/// emitted as `weir build` emits it for that target (`native::target_isa`).
#[test]
fn utf8_block_loop_is_vpshufb_without_a_call() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/utf8_probe.weir");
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
    let name = "valid_up_to__std__utf8";
    let ir: String = (ir.lines())
        .map(|l| {
            let l = if l.contains(&format!("@w.fn_{name}.")) {
                l.replacen("define internal ", "define ", 1)
            } else {
                l.to_string()
            };
            l + "\n"
        })
        .collect();
    let dir = Scratch::new("native-utf8");
    let file = dir.join("utf8.ll");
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
    let body = (asm.split("\n.Lfunc_end"))
        .find_map(|f| f.split_once(&format!("\nw.fn_{name}.")).map(|(_, b)| b))
        .unwrap_or_else(|| panic!("no `{name}` in:\n{asm}"));
    // The mnemonics of each loop, by its header block: a block is in the loop LLVM's comment on
    // its label (or the line after it) names.
    let mut loops: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut header: Option<String> = None;
    let lines: Vec<&str> = body.lines().collect();
    for (k, l) in lines.iter().enumerate() {
        if l.starts_with(".LBB") || l.starts_with("# %bb.") {
            let note = [*l, lines.get(k + 1).copied().unwrap_or("")].join(" ");
            let label = l.split(':').next().unwrap_or("").trim_start_matches('.');
            header = if note.contains("Loop Header") {
                Some(label.to_string())
            } else {
                (note.split_once("in Loop: Header="))
                    .map(|(_, h)| h.split_whitespace().next().unwrap_or("").to_string())
            };
        } else if l.starts_with('\t')
            && let Some(h) = &header
            && let Some(op) = l
                .split_whitespace()
                .next()
                .filter(|op| !op.starts_with('.'))
        {
            loops.entry(h.clone()).or_default().push(op.to_string());
        }
    }
    let block_loop = (loops.values())
        .find(|ops| ops.iter().any(|o| o == "vpshufb"))
        .unwrap_or_else(|| panic!("no loop of `{name}` holds `vpshufb`: {loops:?}"));
    assert!(
        !block_loop.iter().any(|o| o == "callq"),
        "a call in `{name}`'s block loop: {block_loop:?}"
    );
}
