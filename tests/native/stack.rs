//! A native stack overflow ends the run `halt "stack overflow"` with a halt's status instead of
//! a SIGSEGV: every emitted function probes its frame (`"probe-stack"="inline-asm"`), so the
//! fault lands in the stack's guard, and the runtime's fault handler (`rt.c` `on_fault`) reports
//! a fault there.

use std::path::Path;
use std::process::{Command, Output};

use weir::native::{EmitOpts, Sanitizer, emit_llvm};

use super::common::{OutputWithin, RUN_LIMIT, Scratch};
use super::{
    Bin, Device, O0, O2, O2_TSAN, RtFlags, analysis, emit_ir, file_analysis, in_slice, refused,
    step_fns, tsan_skipped, typed,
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

/// `g` to `depth` on the main thread.
fn on_main(depth: usize, bytes: usize) -> String {
    format!(
        "{}fn main[p: Panic]() -> Int {{ let top = array_repeat(0u8, 16usize); g[p]({depth}, array_view_mut(&mut top)) }}\n",
        g(bytes)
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

/// The two ways to run out: a hundred million small frames, and a hundred frames holding a
/// megabyte each, which without probes step over a guard page in one call.
const SHAPES: [(&str, usize, usize); 2] = [("deep", 100_000_000, 16), ("big frames", 100, 1 << 20)];

/// On the main thread, at -O0 and -O2. The interpreter calls the deep one `inconclusive (depth
/// limit exhausted)` and runs the other to a value: a native stack is a machine limit the
/// interpreter does not model. With `--report` the line still goes to stderr and no outcome is
/// printed, the handler being unable to use stdio.
#[test]
fn stack_overflow_halts_on_the_main_thread() {
    for (shape, depth, bytes) in SHAPES {
        for opts in [O0, O2] {
            let bin = Bin::build(&on_main(depth, bytes), opts);
            let label = format!("{shape} {:?}", opts.opt);
            assert_overflow(&label, &run(&bin, &[]));
            assert_overflow(&format!("{label} --report"), &run(&bin, &["--report"]));
        }
    }
}

/// The recursion the interpreter ends `inconclusive (depth limit exhausted)`, as written: its
/// -O0 binary overflows. (At -O2 clang makes it a loop, which returns.)
#[test]
fn plain_recursion_overflow_halts() {
    let src = "fn f(n: Int) -> Int { if n == 0 { 0 } else { 1 +% f(n -% 1) } }\n\
               fn main() -> Int { f(100000000) }\n";
    assert_overflow("plain recursion", &run(&Bin::build(src, O0), &[]));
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

/// On `par` branches, whose threads have a one-page guard: every run reports the overflow, on
/// threads and under `--sequential-par`, however many branches overflow at once. Without the
/// probes two of three -O2 runs of the big-frame program died on SIGSEGV past the guard.
#[test]
fn stack_overflow_halts_on_par_threads() {
    let runs: [&[&str]; 4] = [&["--sequential-par"], &[], &[], &[]];
    for (shape, depth, bytes) in SHAPES {
        for opts in [O0, O2] {
            let bin = Bin::build(&on_branches(depth, bytes), opts);
            for (i, flags) in runs.iter().enumerate() {
                let label = format!("{shape} {:?} run {i} {flags:?}", opts.opt);
                assert_overflow(&label, &run(&bin, flags));
            }
        }
    }
}

/// A fault that is no stack overflow keeps its default action: a read through `ptr_null` (a
/// `raw` violation in the interpreter) still ends the -O0 binary on SIGSEGV, saying nothing.
#[test]
fn other_faults_keep_the_default_action() {
    use std::os::unix::process::ExitStatusExt;
    let src = "fn main() -> Int { let p = ptr_null<Int>(); unsafe { ptr_read(p) } }\n";
    let out = run(&Bin::build(src, O0), &[]);
    assert_eq!(
        (out.status.signal(), out.stderr.as_slice()),
        (Some(11), &b""[..]),
        "{}",
        out.status
    );
}

/// A surface program holding a file through std's blocking `Fs`, then recursing on the main
/// thread: under `ulimit -n 5` every descriptor is taken when it overflows.
const HELD: &str = "use std::fs::{Fs, Blocking, cwd};

fn rec(n: Int) -> Int { if n == 0 { 0 } else { 1 +% rec(n -% 1) } }

fn main() -> Int with Sys {
    with Blocking {
        let Ok(d) = cwd() else { return 2 };
        let Ok(f) = d.open(b\"input.txt\") else { return 3 };
        rec(100000000)
    }
}
";

/// Opens `f` beneath the working directory until the descriptors run out, then recurses on the
/// main thread, as tests/native/attach_emfile.w fills the table.
const EMFILE: &str = "fn rec(n: Int) -> Int { if n == 0 { 0 } else { 1 +% rec(n -% 1) } }
fn open_f[sy: Sys](d: &Fd, name: &Slice u8) -> Result<Fd, Int> {
    sys_run[sy](op_openat(d, name, 7))
}
fn fill[sy: Sys](d: &Fd, name: &Slice u8, prev: Fd) -> Int {
    match open_f[sy](d, name) {
        Ok(fd) => {
            let r = fill[sy](d, name, fd);
            sys_run[sy](op_close(prev));
            r
        },
        Err(e) => {
            let r = rec(100000000);
            sys_run[sy](op_close(prev));
            r +% e
        }
    }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut name), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = match open_f[sy](&d, array_view(&name)) {
                Ok(fd) => fill[sy](&d, array_view(&name), fd),
                Err(e) => 0 -% e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => 0 -% e
    }
}
";

/// `bin` plain on `device` in `dir`, its stack limited to 8 MiB and, with `nofile`, its
/// descriptors to that many.
fn run_in(bin: &Bin, device: Device, dir: &Path, nofile: Option<u32>) -> Output {
    let files = nofile.map_or(String::new(), |n| format!("ulimit -n {n} && "));
    Command::new("sh")
        .args(["-c", &format!("ulimit -S -s 8192 && {files}exec \"$0\"")])
        .arg(&bin.path)
        .current_dir(dir)
        .env("WEIR_DEVICE", device.name())
        .env_remove("WEIR_RT")
        .output_within(RUN_LIMIT)
        .expect("run")
}

/// The main thread's guard is read at its first fault (docs/state-machines.md R-Fault), when no
/// descriptor may be free to open `/proc/self/maps`: the stack's end, read at start, and its
/// limit still make the overflow a halt, on each real backend.
#[test]
fn main_overflow_halts_with_no_free_descriptor() {
    let dir = Scratch::new("stack-nofile");
    std::fs::write(dir.join("input.txt"), "hello\n").expect("write input.txt");
    std::fs::write(dir.join("f"), "").expect("write f");
    let held = Bin::of(&file_analysis(Path::new("held.weir"), HELD), O0);
    let emfile = Bin::build(EMFILE, O0);
    for device in [Device::Uring, Device::Epoll] {
        if refused(device) {
            continue;
        }
        for i in 0..3 {
            let label = format!("{} run {i}", device.name());
            let out = run_in(&held, device, dir.path(), Some(5));
            assert_overflow(&format!("held, nofile 5, {label}"), &out);
            let out = run_in(&emfile, device, dir.path(), None);
            assert_overflow(&format!("descriptors filled, {label}"), &out);
        }
    }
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
