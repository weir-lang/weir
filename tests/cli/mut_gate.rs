//! What the round gate's last surviving interpreter mutants changed only in what `weir` prints,
//! what it costs in fuel, or what it does with the host's files and input (`just deep c44e5395`,
//! the survivors of `src/interp/{files,place,race,raw,slots}.rs`): trace-step object numbers,
//! a copy's and a whole read's fuel, the scalar destroy loop's, `weir run`'s standard input, the
//! environment, the host's `open` and `close` errors, the disk lines under a crash's or a failed
//! sync's draw and the tasks waiting at a deadlock; and the `noalias` monitor's message and the
//! end of its activations (round r7820); and the paths `weir explore` takes around a nested
//! allocator run (round r10335). A module of tests/cli.rs, which the mutation pass runs.

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::{ROOT, Scratch, fixture, run, weir_in};

/// How long a `weir run` reading its input may take before the test calls it hung.
const HANG: Duration = Duration::from_secs(20);

/// `weir run <file>` in `dir` with standard input `stdin`, after `feed` wrote to its pipe when
/// it is piped: the outcome line, or `None` if it ran past `HANG` (it is killed).
fn run_fed(dir: &Path, file: &str, stdin: Stdio, feed: &[u8]) -> Option<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir)
        .args(["run", file])
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn weir");
    if let Some(mut pipe) = child.stdin.take() {
        // A run that stops reading early closes the pipe: a broken pipe is not the test's.
        let _ = pipe.write_all(feed);
    }
    let start = Instant::now();
    loop {
        if child.try_wait().expect("wait").is_some() {
            break;
        }
        if start.elapsed() > HANG {
            child.kill().expect("kill");
            child.wait().expect("reap");
            return None;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let mut out = String::new();
    let mut err = String::new();
    (child.stdout.take().expect("stdout"))
        .read_to_string(&mut out)
        .expect("read stdout");
    (child.stderr.take().expect("stderr"))
        .read_to_string(&mut err)
        .expect("read stderr");
    Some(format!("{}{err}", out.lines().next().unwrap_or("")))
}

/// `weir run --trace-steps` numbers each object by its serial (`o0`, then `o2` after a box's
/// struct and the `G` its glue's `self` names), and a box of a struct value is that struct's
/// object, allocated as a `G`, not a `<cell>` holding one.
#[test]
fn trace_steps_number_objects_and_box_a_struct_value_as_itself() {
    let src = "struct G: destruct { x: Int } drop { event(\"drop\") }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] (G { x: 7 });
    let y = b.x;
    destroy b;
    let c = G { x: 1 };
    destroy c;
    y
}
";
    let (code, out, err) = run("box.w", src, &["run", "--trace-steps"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 7\ntrace: drop, drop\n"),
        "{err}"
    );
    // A step line: its number, its point, then the step.
    let steps: Vec<String> = (err.lines())
        .map(|l| l.split_whitespace().skip(2).collect::<Vec<_>>().join(" "))
        .filter(|l| l.starts_with("alloc o") || l.starts_with("destroy o"))
        .collect();
    assert_eq!(
        steps,
        ["alloc o0 G in r0", "destroy o0 G", "destroy o2 G"],
        "{err}"
    );
}

/// A copy of an object pays fuel for its fields (`M::copy`), and so does a read of a box's
/// contents whole once a fork has made accesses recorded (`M::whole_access`): 100 reads of a
/// boxed `Array[65536] Int` after a `par` spend about 27 000 units, each read 128 for its copy and
/// 128 for its access, so 20 000 is not enough.
#[test]
fn copies_and_whole_reads_pay_for_their_fields() {
    let src = "effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally {
        par[th] i in 0..2 { () };
        let b = new[al] (array_repeat(1, 65536usize));
        let i = 0;
        loop {
            if i == 100 { break () } else { () };
            let c = *b;
            i = i +% 1;
        };
        destroy b
    }
}
fn main[al: Alloc, fr: Free, th: Threads]() -> Int { with e = C[th, al, fr] { e.get() } }
";
    let (code, out, err) = run("reads.w", src, &["run", "--max-fuel", "40000"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 0\ntrace: \n"),
        "{err}"
    );
    let (code, out, err) = run("reads.w", src, &["run", "--max-fuel", "20000"]);
    assert_eq!(code, 4, "{out}{err}");
    assert!(
        out.starts_with("outcome: inconclusive (fuel limit"),
        "{out}"
    );
}

/// The scalar destroy loop (decision 4541) pays one unit for 4096 slots whether its pointer is a
/// local or a field and its binder a `usize` or, in an unchecked run, an `Int`: within 10 000
/// units, where running the iterations spends about 25 000.
#[test]
fn scalar_destroy_loop_runs_at_one_unit_for_a_local_pointer() {
    let src = "fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<u8>[al](4096usize);
    unsafe {
        ptr_write(p, 1u8);
        let n = 1usize;
        loop {
            if n == 4096usize { break () } else { () };
            ptr_copy(p, ptr_offset(p, n), n);
            n = n *% 2usize
        };
        for i in 0usize..4096usize { destroy_raw(ptr_offset(p, i)) };
        free_raw[fr](p, 4096usize)
    };
    0
}
";
    let (code, out, err) = run("loop.w", src, &["run", "--max-fuel", "10000"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 0\ntrace: \n"),
        "{err}"
    );
    let int = src.replace("0usize..4096usize", "0..4096");
    let (code, out, err) = run(
        "loop.w",
        &int,
        &["run", "--unchecked", "--max-fuel", "10000"],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 0\ntrace: \n"),
        "{err}"
    );
}

/// `weir run`'s root `Stdin` (decision 4502): `read` answers what one read of the input finds,
/// at most one 8 KiB buffer; `read_line` reads on to the `\n` it includes, or to the buffer's
/// end; a directory as input is `EISDIR`; an error after some bytes answers those bytes. Each
/// run is `main[i: Stdin]` reading into a `Array[n] u8` and answering the count, or minus the errno.
#[test]
fn run_reads_its_standard_input() {
    let dir = Scratch::new("cli-stdin");
    for (n, op) in [
        (16, "read_line"),
        (16, "read"),
        (2, "read_line"),
        (10000, "read"),
        (8200, "read_line"),
    ] {
        std::fs::write(
            dir.join(format!("{op}{n}.w")),
            format!(
                "fn main[i: Stdin]() -> Int {{
    let b: Array[{n}] u8 = array_repeat(0u8, {n});
    match i.{op}(array_view_mut(&mut b)) {{ Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }}
}}
"
            ),
        )
        .expect("write program");
    }
    let fed = |file: &str, input: &[u8]| run_fed(dir.path(), file, Stdio::piped(), input);
    let value = |n: i64| Some(format!("outcome: value {n}"));
    assert_eq!(fed("read_line16.w", b"ab\ncd\n"), value(3));
    assert_eq!(fed("read16.w", b"ab\ncd\n"), value(6));
    // The buffer full before the line's end: the line is left.
    assert_eq!(fed("read_line2.w", b"hello\n"), value(2));
    let mut long = vec![b'a'; 9000];
    let read = fed("read10000.w", &long).expect("read10000 ran past its limit");
    let got: usize = (read.strip_prefix("outcome: value "))
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("read10000: {read}"));
    assert!(
        (1..=8192).contains(&got),
        "one read, at most a buffer: {read}"
    );
    long.push(b'\n');
    assert_eq!(fed("read_line8200.w", &long), value(8200));
    let input = std::fs::File::open(dir.path()).expect("open the scratch directory");
    assert_eq!(
        run_fed(dir.path(), "read16.w", Stdio::from(input), b""),
        value(-21)
    );
    #[cfg(unix)]
    {
        // A socket whose peer closed with a byte unread: `ab`, then `ECONNRESET`.
        use std::os::unix::net::UnixStream;
        let (mut a, mut b) = UnixStream::pair().expect("socket pair");
        a.write_all(b"ab").expect("send ab");
        b.write_all(b"x").expect("send x");
        drop(a);
        let input = Stdio::from(std::os::fd::OwnedFd::from(b));
        assert_eq!(run_fed(dir.path(), "read_line16.w", input, b""), value(2));
    }
}

/// `Env.var` answers the variable of that name, not another (W-Root clause 4).
#[test]
fn run_reads_the_named_environment_variable() {
    let dir = Scratch::new("cli-env");
    std::fs::write(
        dir.join("env.w"),
        "fn main[e: Env, p: Panic]() -> Int {
    let name: Array[7] u8 = array_repeat(0u8, 7);
    put_str[p](array_view_mut(&mut name), 0, \"WEIR_6A\");
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let n = match e.var(array_view(&name), array_view_mut(&mut b)) { Ok(n) => wrap<usize, Int>(n), Err(err) => 0 -% err };
    let h = match byte_get(array_view(&b), 0) { Some(c) => c == 104u8, None => false };
    let o = match byte_get(array_view(&b), 4) { Some(c) => c == 111u8, None => false };
    if h { if o { n } else { 0 -% n } } else { 0 -% n }
}
",
    )
    .expect("write env.w");
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .args(["run", "env.w"])
        .env("WEIR_6A", "hello")
        .env("WEIR_6B", "xy")
        .output()
        .expect("run weir");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: value 5\ntrace: \n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// `weir run` opening host paths answers what `openat` would (systems.md §21.14): an existing
/// directory by `Dir::create_new` `EEXIST`, by `Dir::open_rw` `EISDIR`; a file by `Dir::open_dir`
/// `ENOTDIR`, and through a `/` `ENOTDIR`; a missing name with a `/` `ENOENT`, created with one
/// (`Dir::open_or_create`) `EISDIR`. The
/// value holds each errno in two decimal digits, the first open's lowest.
#[test]
fn host_open_answers_each_errno() {
    let dir = Scratch::new("cli-host-open");
    std::fs::create_dir(dir.join("d")).expect("mkdir d");
    std::fs::write(dir.join("f.txt"), "hi").expect("write f.txt");
    std::fs::write(
        dir.join("p.weir"),
        "use std::fs::{Fs, Blocking, Dir, Reader, Writer, cwd};
use std::error::{ErrorKind};

fn code_w(r: Result<Writer, ErrorKind>) -> Int with Fs {
    match r {
        Ok(f) => {
            let c = f.close();
            0
        },
        Err(e) => e.errno().unwrap_or(0),
    }
}

fn code_r(r: Result<Reader, ErrorKind>) -> Int with Fs {
    match r {
        Ok(_) => 0,
        Err(e) => e.errno().unwrap_or(0),
    }
}

fn code_d(r: Result<Dir, ErrorKind>) -> Int with Fs {
    match r {
        Ok(_) => 0,
        Err(e) => e.errno().unwrap_or(0),
    }
}

fn main() -> Int with Sys {
    with Blocking {
        match cwd() {
            Ok(d) => {
                let a = code_w(d.create_new(b\"d\"));
                let b = code_w(d.open_rw(b\"d\"));
                let c = code_d(d.open_dir(b\"f.txt\"));
                let s = code_r(d.open(b\"f.txt/\"));
                let m = code_r(d.open(b\"missing/\"));
                let n = code_w(d.open_or_create(b\"new/\"));
                a +% b *% 100 +% c *% 10000 +% s *% 1000000 +% m *% 100000000 +% n *% 10000000000
            },
            Err(e) => 0 -% e.errno().unwrap_or(0),
        }
    }
}
",
    )
    .expect("write p.weir");
    let (code, out, err) = weir_in(dir.path(), &["run", "p.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 210220202117\ntrace: \n"),
        "{err}"
    );
}

/// A host descriptor written through syncs its data at its close and answers the sync's error
/// (decisions 4137, 4508): on Linux `fdatasync` of `/dev/null` is `EINVAL`, so a `Writer`'s
/// close after a write answers 22. A `Reader` only read closes when dropped, with no answer.
#[cfg(target_os = "linux")]
#[test]
fn host_close_syncs_only_what_was_written() {
    let dir = Scratch::new("cli-host-close");
    std::fs::write(
        dir.join("c.weir"),
        "use std::fs::{Fs, Blocking, Dir, cwd};

fn written(d: &Dir) -> Int with Fs {
    match d.open_rw(b\"null\") {
        Ok(f) => {
            let one = [1u8; 1];
            let w = f.write_at(&one, 0usize);
            match f.close() {
                Ok(_) => 0,
                Err(e) => e.errno().unwrap_or(0),
            }
        },
        Err(e) => 1000 +% e.errno().unwrap_or(0),
    }
}

fn read(d: &Dir) -> Int with Fs {
    match d.open(b\"null\") {
        Ok(_) => 0,
        Err(e) => 1000 +% e.errno().unwrap_or(0),
    }
}

fn main() -> Int with Sys {
    with Blocking {
        match cwd() {
            Ok(d) => {
                let w = written(&d);
                let r = read(&d);
                w *% 100 +% r
            },
            Err(e) => 0 -% e.errno().unwrap_or(0),
        }
    }
}
",
    )
    .expect("write c.weir");
    let (code, out, err) = weir_in(
        Path::new("/dev"),
        &["run", dir.join("c.weir").to_str().expect("UTF-8")],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 2200\ntrace: \n"),
        "{err}"
    );
}

/// Under a crash's or a failed sync's draw, `weir explore --stop-on-failure` lists what it did
/// to each unsynced change (decision 4525) on `tests/cli/disk-settle-text.weir`: a torn write's
/// halves; a write before the torn one kept, and a one-byte write torn to nothing lost; a write a
/// failed sync doomed, which the retried sync left unsynced from the byte the disk lacks, lost
/// as such; a directory's creation.
#[test]
fn disk_settle_lines_name_each_write_as_settled() {
    let cases: [(u32, &[&str]); 4] = [
        (
            1,
            &["    torn: 5 bytes written at 0 to disk0/f: the last 3 on the disk, the first 2 not"],
        ),
        (
            2,
            &[
                "    kept: 2 bytes written at 0 to disk0/f",
                "    lost: 1 byte written at 2 to disk0/f",
            ],
        ),
        (
            3,
            &[
                "    not durable: 2 bytes written at 2 to disk0/f",
                "    lost: 2 bytes written at 2 to disk0/f (its sync failed)",
            ],
        ),
        (4, &["    lost: the creation of directory disk0/sub"]),
    ];
    let src = fixture("tests/cli/disk-settle-text.weir");
    for (want, lines) in cases {
        let src = src.replace(
            "const WANT: Int = 1;",
            &format!("const WANT: Int = {want};"),
        );
        let (code, out, err) = run("disk.weir", &src, &["explore", "--stop-on-failure"]);
        assert_eq!(code, 9, "WANT {want}: {out}{err}");
        let got: Vec<&str> = (out.lines()).filter(|l| l.starts_with("    ")).collect();
        assert_eq!(got, lines, "WANT {want}: {out}");
    }
}

/// `weir run --explain-path` of a network world's deadlock lists the tasks that waited in it,
/// each at its op (`tests/std/sim_net_deadlock.weir`).
#[test]
fn deadlock_explanation_lists_the_waiting_tasks() {
    let dir = Path::new(ROOT).join("tests/std");
    let (code, out, err) = weir_in(&dir, &["run", "--explain-path", "sim_net_deadlock.weir"]);
    assert_eq!(code, 9, "{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines[..4],
        [
            "rare arms: 0",
            "waiting at the deadlock: 2",
            "  recv in Socket::recv at sim_net_deadlock.weir:39:35 in closure",
            "  recv in Socket::recv at sim_net_deadlock.weir:19:23 in server ← task (sim_net_deadlock.weir:33:44)",
        ],
        "{out}"
    );
}

/// Preemption inside a nested allocator run (`yield_point`, decisions 3993, 10840;
/// docs/state-machines.md I-Nested): `weir explore` of an arena refilled in each of two `par`
/// branches from an allocator whose clause stores an atomic, a scheduling point inside each
/// nested run, takes 5 paths, every one value 1. Without preemption there it took 2 with the
/// same outcome, which no corpus case can tell apart (decision 10350).
#[test]
fn preemption_inside_a_nested_allocator_run() {
    let dir = Path::new(ROOT).join("tests/corpus/accept");
    let (code, out, err) = weir_in(&dir, &["explore", "A-par-arena-backing-clause-atomic.w"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        "paths: 5 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
         value 1: 5 paths\n"
    );
}

/// `weir run --trace-steps` ends a run that leaves heap allocations with `unfreed: n heap
/// allocations` (decision 4752), the native differential's free oracle, which the mutation
/// pass's suites do not run: the block a box given up sits on and two raw allocations given up
/// are counted, a destroyed box and a freed allocation are not, and a run that frees everything
/// prints no such line (decision 4819: the survivors of landing 825ad2c9).
#[test]
fn trace_steps_count_the_heap_allocations_a_run_leaves() {
    let unfreed = |name: &str, body: &str| {
        let src = format!(
            "struct G: forget {{ x: Int }}\nfn main[al: Alloc]() -> Int {{\n{body}    0\n}}\n"
        );
        let (code, out, err) = run(name, &src, &["run", "--trace-steps"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 0\ntrace: \n"),
            "{err}"
        );
        let lines: Vec<&str> = (err.lines())
            .filter_map(|l| l.split_once("unfreed: ").map(|(_, n)| n))
            .collect();
        lines.concat()
    };
    let destroyed = "    let b = new[al] (G { x: 1 });\n    destroy b;\n";
    let freed =
        "    let p = alloc_raw<Int>[al](2usize);\n    unsafe { free_raw[al](p, 2usize) };\n";
    let kept = "    let c = new[al] (G { x: 2 });\n    forget c;\n";
    let raws = "    let q = alloc_raw<Int>[al](2usize);\n    let r = alloc_raw<Int>[al](2usize);\n    forget q;\n    forget r;\n";
    assert_eq!(unfreed("freed.w", &format!("{destroyed}{freed}")), "");
    assert_eq!(unfreed("box.w", kept), "1 heap allocations");
    // Each raw allocation and the root block it is carved from.
    assert_eq!(unfreed("raws.w", raws), "4 heap allocations");
    assert_eq!(
        unfreed("all.w", &format!("{destroyed}{kept}{freed}{raws}")),
        "5 heap allocations"
    );
}

/// A `noalias` hit's message (core.md §8.24, decision 7973): the function, how its parameter is
/// marked, the location by kind (a local, a field, a byte, handler state, a raw slot) and how
/// each route had touched it when the hit was noted (read, written, or both), at the access
/// that made it one. The corpus checks the monitor's name only.
#[test]
fn noalias_hit_names_the_parameter_the_location_and_each_route() {
    let hit = |name: &str, src: &str| {
        let (code, out, err) = run(name, src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{err}");
        out
    };
    let cell = "fn g(a: &mut Int, f: fn() -> Unit) -> Int { let k = *a; *a = k +% 1; f(); *a }
fn main() -> Int { let n = 0; let a = &mut n; let b = a; g(a, || -> Unit { *b = 2 }) }
";
    assert_eq!(
        hit("cell.w", cell),
        "violation[noalias]: `g`'s noalias parameter `a`: `n` was read and written through it \
         and written through another route during the call at 2:81\ntrace: \n"
    );
    let field = "struct P: forget { v: Int, w: Int }
fn g(a: &P, f: fn() -> Unit) -> Int { let k = (*a).v; f(); k }
fn main() -> Int { let s = P { v: 0, w: 0 }; let b = &mut s; g(&s, || -> Unit { (*b).v = 2 }) }
";
    assert_eq!(
        hit("field.w", field),
        "violation[noalias]: `g`'s noalias readonly parameter `a`: field 0 of a `P` was read \
         through it and written through another route during the call at 3:90\ntrace: \n"
    );
    let byte = "fn g(a: &mut Array[4] u8, f: fn() -> Int) -> Int { byte_set(array_view_mut(a), 0usize, 1u8); f() }
fn main() -> Int { let k: Array[4] u8 = array_repeat(0u8, 4); let a = &mut k; let b = a; g(a, || -> Int { from<u8, Int>(byte_at(array_view(&*b), 0usize)) }) }
";
    assert_eq!(
        hit("byte.w", byte),
        "violation[noalias]: `g`'s noalias parameter `a`: byte 0 of a byte buffer was written \
         through it and read through another route during the call at 2:121\ntrace: \n"
    );
    let state = "effect E { tail op run() -> Int; }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a = 1; 0 }
handler H(mut k: Int) for E { tail run() { let a = &mut self.k; let b = a; g(a, || -> Unit { *b = *b +% 1 }) } }
fn main() -> Int { with e = H(0) { e.run() } }
";
    assert_eq!(
        hit("state.w", state),
        "violation[noalias]: `g`'s noalias parameter `a`: handler state was written through it \
         and read and written through another route during the call at 2:55\ntrace: \n"
    );
    let raw = fixture("tests/corpus/reject/R-noalias-raw-slot.w");
    let at = (raw.lines())
        .position(|l| l.starts_with("fn wr("))
        .expect("`wr`, whose write makes the hit")
        + 1;
    assert_eq!(
        hit("raw.w", &raw),
        format!(
            "violation[noalias]: `g`'s noalias parameter `a`: a raw slot was written through it \
             and written through another route during the call at {at}:35\ntrace: \n"
        )
    );
}

/// A `noalias` hit on an array element stored by `array_replace` (not a byte built-in) names it
/// by the array's kind: a byte array stays a byte buffer whether the stored `u8` is suffixed or
/// an unsuffixed literal, as after `byte_set`, and an `Int` array's is an element of an array.
#[test]
fn noalias_hit_after_an_element_store_names_the_element_by_its_array() {
    let hit = |name: &str, src: &str| {
        let (code, out, err) = run(name, src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{err}");
        out
    };
    let byte = |x: &str| {
        format!(
            "fn g(a: &mut Array[4] u8, f: fn() -> Int) -> Int {{ let o = array_replace(a, 0usize, {x}); f() }}
fn main() -> Int {{ let k: Array[4] u8 = array_repeat(0u8, 4); let a = &mut k; let b = a; g(a, || -> Int {{ from<u8, Int>(byte_at(array_view(&*b), 0usize)) }}) }}
"
        )
    };
    let byte_hit = "violation[noalias]: `g`'s noalias parameter `a`: byte 0 of a byte buffer was \
                    written through it and read through another route during the call at 2:121\n\
                    trace: \n";
    assert_eq!(hit("suffixed.w", &byte("1u8")), byte_hit);
    assert_eq!(hit("unsuffixed.w", &byte("1")), byte_hit);
    let int = "fn g(a: &mut Array[4] Int, f: fn() -> Int) -> Int { let o = array_replace(a, 0usize, 1); f() }
fn main() -> Int { let k: Array[4] Int = array_repeat(0, 4); let a = &mut k; let b = a; g(a, || -> Int { array_get(&*b, 0usize) }) }
";
    assert_eq!(
        hit("int.w", int),
        "violation[noalias]: `g`'s noalias parameter `a`: element 0 of an array was written \
         through it and read through another route during the call at 2:106\ntrace: \n"
    );
}

/// A `const` calling an extern stops its evaluation at the call (R-Comptime clause 5), even when
/// the extern has a model the interpreter could run: the compile-time root runs no foreign code
/// (`Setup::comptime`, src/interp/constant.rs). No corpus case calls an extern from a `const`.
#[test]
fn a_const_calling_an_extern_is_rejected_at_the_call() {
    let src = "extern \"C\" fn one() -> Int { 1 }\nconst K: Int = one();\nfn main() -> Int { K }\n";
    let (code, out, err) = run("const-extern.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    let said = format!("{out}{err}");
    assert!(
        said.contains(
            "error[R-Comptime]: evaluating `K` calls the extern `one`: compile-time evaluation \
             runs no foreign code"
        ),
        "{said}"
    );
}
