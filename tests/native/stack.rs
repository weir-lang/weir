//! A native stack overflow ends the run `halt "stack overflow"` with a halt's status instead of
//! a SIGSEGV: every emitted function probes its frame (`"probe-stack"="inline-asm"`), so the
//! fault lands in the stack's guard, and the runtime's fault handler (`rt.c` `on_fault`) reports
//! a fault there.

use std::process::{Command, Output};

use weir::native::{EmitOpts, Sanitizer, emit_llvm};

use super::common::{OutputWithin, RUN_LIMIT};
use super::{
    Bin, Device, O0, O2_TSAN, RtFlags, analysis, emit_ir, in_slice, step_fns, tsan_skipped, typed,
};

/// What an overflow writes to stderr, all of it.
const HALT: &str = "halt \"stack overflow\"\n";

/// `g(n, up)` recurses `n` deep. Each frame holds `bytes` bytes its callee writes to and it
/// reads after the call, so no optimiser turns the recursion into a loop or drops the buffer.
fn g(bytes: usize) -> String {
    format!(
        r#"
fn g[p: Panic](n: Int, up: &mut Slice u8) -> Int {{
    let mine = array_repeat(0u8, {bytes}usize);
    byte_set[p](up, 0usize, 1u8);
    if n == 0 {{ 0 }} else {{ 1 +% g[p](n -% 1, array_view_mut(&mut mine)) +% wrap<u8, Int>(byte_at[p](array_view(&mine), 0usize)) }}
}}
"#
    )
}

/// `g` to `depth` on each of four `par` branches, three of them threads the runtime starts.
fn on_branches(depth: usize, bytes: usize) -> String {
    format!(
        r#"{}
effect E {{ tail op run() -> Int; }}
handler C[th: Threads, p: Panic] for E shared cross {{
    tail run() {{
        let got = atomic(0);
        par[th] i in 0..4 {{
            let top = array_repeat(0u8, 16usize);
            let o = fetch_add(&got, g[p]({depth}, array_view_mut(&mut top)), SeqCst);
            ()
        }};
        atomic_load(&got, SeqCst)
    }}
}}
fn main[th: Threads, p: Panic]() -> Int {{ with c = C[th, p] {{ c.run() }} }}
"#,
        g(bytes)
    )
}

/// `bin` as a plain program on the simulated device with runtime flags `flags`, its main
/// thread's stack limited to 8 MiB whatever the host's limit is (an unlimited one never
/// overflows).
fn run(bin: &Bin, flags: &[&str]) -> Output {
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "ulimit -S -s 8192 && exec \"$0\""])
        .arg(&bin.path)
        .env("WEIR_DEVICE", "sim");
    if !flags.is_empty() {
        cmd.rt(flags);
    }
    cmd.output_within(RUN_LIMIT).expect("run")
}

/// The run ended as a halt does (status 9), `halt "stack overflow"` its whole stderr, said once.
fn assert_overflow(label: &str, out: &Output) {
    assert_eq!(
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).as_ref(),
            String::from_utf8_lossy(&out.stdout).as_ref()
        ),
        (Some(i32::from(weir::exit::Exit::Failed.code())), HALT, ""),
        "{label}: {}",
        out.status
    );
}

/// A recursion whose only perform is of an op whose clause runs in place (review r11011's `c1`,
/// `tests/native/rec_in_place.w`) takes no step frame (core.md §1.3, decision 11020): its calls
/// sit on the machine stack, as a plain recursion's do. At the file's depth both backends reach
/// the value; a million deep, its -O0 binary overflows as a plain recursion does, where step
/// frames on the heap ran it before.
#[test]
fn in_place_recursion_overflow_halts() {
    let src = include_str!("rec_in_place.w");
    let inside = in_slice("rec_in_place.w", src);
    assert_eq!(step_fns(&inside.ir), Vec::<&str>::new());
    let deep = src.replace("rec[s, al](100)", "rec[s, al](1000000)");
    assert_ne!(deep, src, "rec_in_place.w's depth moved");
    assert_overflow("in-place recursion", &run(&Bin::build(&deep, O0), &[]));
}

/// Every function of the emitted IR carries the probe attribute, the inlined helpers and
/// `main` included, with and without ThreadSanitizer's.
#[test]
fn every_function_probes_its_stack() {
    let slots = include_str!("par_big_frames.w");
    let an = analysis(slots);
    let tsan = EmitOpts {
        sanitizer: Some(Sanitizer::Thread),
        ..EmitOpts::new(an.sources())
    };
    let tsan = emit_llvm(&typed(&an), tsan).expect("inside the slice").ir;
    for ir in [emit_ir(slots), emit_ir(&on_branches(1, 16)), tsan] {
        let defines: Vec<&str> = ir.lines().filter(|l| l.starts_with("define ")).collect();
        assert!(defines.len() > 2, "no functions in:\n{ir}");
        for d in defines {
            assert!(
                d.contains("\"probe-stack\"=\"inline-asm\""),
                "no probe: {d}"
            );
        }
    }
}

/// A `--tsan` build runs as before: probed frames of a megabyte on four branches reach their
/// value (`g(n)` is `2n`) with nothing on stderr. There the runtime installs no fault handler,
/// ThreadSanitizer reporting faults itself.
#[test]
fn probed_frames_run_under_tsan() {
    if tsan_skipped() {
        return;
    }
    let bin = Bin::build(&on_branches(2, 1 << 20), O2_TSAN);
    for i in 0..3 {
        let out = (bin.command(Device::Sim, Some(Sanitizer::Thread)))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            (
                out.status.code(),
                String::from_utf8_lossy(&out.stdout).as_ref(),
                String::from_utf8_lossy(&out.stderr).as_ref()
            ),
            (Some(0), "outcome: value 16\ntrace: \n", ""),
            "tsan run {i}"
        );
    }
}
