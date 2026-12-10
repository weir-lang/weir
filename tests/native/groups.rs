//! Task groups natively (R-Device clause 15; core.md §1.3, the `Group` row): a group is a slot of
//! its table's slot array (rt.c `weir_rt_slot_group`), `task_in` names it in the task frame's
//! header and counts the task with one atomic increment, and the task's end decrements with
//! release, readying a parked join at zero. Each program runs differentially (`in_slice`: the
//! interpreter's outcome and trace at -O0 and -O2); the corpus' `A-group-*` cases are
//! `corpus_accept_differential`'s.

use super::common::{OutputWithin, RUN_LIMIT};
use super::{Bin, Device, O0, O2, O2_TSAN, Sanitizer, in_slice, tsan_skipped};

/// A forwarding scope over an executor: `Tasks`' four group ops, the `Fork` effect and `Scope`,
/// whose `finally` is `fin`, as the corpus' `A-group-*` cases have them. `ops` adds ops to
/// `Tasks` and `clauses` their clauses; `worker` is the executor's worker loop, which a `par`
/// over `th: Threads` runs where `threads`.
fn scope_program(threads: bool, (ops, clauses): (&str, &str), worker: &str, fin: &str) -> String {
    let th = if threads { "[th: Threads]" } else { "" };
    format!(
        r#"
effect Tasks {{
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
{ops}
}}
handler Exec{th}(s: Slots[Unit, once]) for Tasks shared strict cross {{
    tail open() {{ slot_group(self.s) }}
    tail spawn_in(g: &Group, f: fn() -> Unit) {{ slot_push_ready(self.s, task_in(g, f)) }}
    linear join(g: &Group) cont k {{ slot_group_join(self.s, g, k) }}
    tail close(g: Group) {{ slot_group_close(self.s, g) }}
{clauses}
    finally {{
{worker}
        slot_drop(self.s)
    }}
}}
effect Fork {{
    tail op fork(f: held fn() -> Unit) -> Unit;
}}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {{
    tail fork(f: fn() -> Unit) {{ t.spawn_in(&self.g, f) }}
    finally {{ {fin} }}
}}
"#
    )
}

/// One worker taking ready continuations until none is left.
const ONE_WORKER: &str = "        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };";

/// `Scope`'s `finally` as std's will be: the join, then the close.
const JOIN_CLOSE: &str = "t.join(&self.g); t.close(self.g)";

/// The fan-out of `outer` tasks each opening a scope of two: with one worker every outer task
/// parks in its scope's join before any inner task runs, so `outer + 1` groups are open at once,
/// each a slot of the table's array, whose storage comes through the counting backing `Log`.
fn fan_out(outer: usize) -> String {
    let inner = "s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });";
    let forks = vec![inner; outer].join("\n                ");
    let main = format!(
        r#"
handler Log[up: Alloc] for Alloc shared region up {{
    tail alloc(l: Layout) {{ event("a"); up.alloc(l) }}
    tail free(p: Mem[_]) {{ event("f"); up.free(p) }}
    tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }}
}}
fn main[al: Alloc]() -> Int {{
    let out = atomic(0);
    with b = Log[al] {{
        with t = Exec(slots[b]()) {{
            with s = Scope[t](t.open()) {{
                {forks}
                ()
            }}
        }}
    }};
    atomic_load(&out, SeqCst)
}}
"#
    );
    scope_program(false, ("", ""), ONE_WORKER, JOIN_CLOSE) + &main
}

/// The §1.3 row's growth: a group takes a slot of the table's array, which grows by a chunk
/// through the table's backing where a `slot_group` finds no freed slot, as a `slot_new` does
/// (R-FrameAlloc clause 1). Seven outer tasks keep eight groups open, the first chunk's 8 slots;
/// an eighth keeps nine, and the run takes its three task frames and the array's second chunk
/// (16 slots) more: four more `alloc`s, each where the interpreter takes it (the trace).
#[test]
fn group_fan_out_grows_the_slot_array_by_a_chunk() {
    let allocs: Vec<usize> = [7, 8]
        .iter()
        .map(|&outer| {
            let src = fan_out(outer);
            in_slice(&format!("fan-out-{outer}"), &src);
            let out = Bin::build(&src, O0).run(Device::Sim, &[]);
            let out = String::from_utf8_lossy(&out.stdout).into_owned();
            let want = format!("outcome: value {}\n", 2 * outer);
            assert!(out.starts_with(&want), "fan-out-{outer}: {out}");
            let trace = out
                .lines()
                .find_map(|l| l.strip_prefix("trace: "))
                .unwrap_or("");
            trace.split(", ").filter(|e| *e == "a").count()
        })
        .collect();
    // The state, the first chunk and 3 frames an outer task; the second chunk at the ninth group.
    assert_eq!(
        allocs,
        [2 + 3 * 7, 2 + 3 * 8 + 1],
        "allocations: {allocs:?}"
    );
}

/// The executor of the stress and ordering programs at `workers` workers, then `main`.
fn exec_program(workers: usize, main: &str) -> String {
    include_str!("groups_exec.inc").replace("WORKERS", &workers.to_string()) + main
}

/// `src` built at -O2, plain and `--tsan`, run `n` times each on threads on the simulated device:
/// every run prints `want` and nothing on stderr (no crash, no ThreadSanitizer report).
fn threaded_runs_print(label: &str, src: &str, n: usize, want: &str) {
    let mut builds = vec![(Bin::build(src, O2), None)];
    if !tsan_skipped() {
        builds.push((Bin::build(src, O2_TSAN), Some(Sanitizer::Thread)));
    }
    for (bin, sanitizer) in &builds {
        for i in 0..n {
            let out = (bin.command(Device::Sim, *sanitizer))
                .output_within(RUN_LIMIT)
                .expect("run");
            assert!(
                out.status.success() && out.stderr.is_empty(),
                "{label} ({sanitizer:?}) run {i}: {}\n{}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                want,
                "{label} ({sanitizer:?}) run {i}"
            );
        }
    }
}

/// The join orders every task's writes before the code after it, through the count alone: the
/// first task's end stalls in its table backing's first `free` right after its group leave, so
/// its thread releases nothing more until the body has read; the second task waits for that
/// `free` to start, writes and ends last, readying the join. Only the first task's release of
/// the count and the last end's acquire order `a`'s write before the body's read (the review of
/// decision 12910: built `--tsan`, every run of this program reported a race with the leave's
/// compare-and-swap relaxed). 20 runs at 2 and at 4 workers, plain and `--tsan`.
#[test]
fn group_join_orders_task_writes_tsan() {
    for workers in [2, 4] {
        let src = exec_program(workers, include_str!("groups_order.main"));
        let want = "outcome: value 3\ntrace: \n";
        threaded_runs_print(&format!("order-{workers}"), &src, 20, want);
    }
}

/// `slot_group_cancel` scans the table while other workers wake and free its parked slots: the
/// body cancels the group every fourth pair of a park and a wake (`groups_cancel.main`), or a task
/// does while the body's `finally` waits in the join (`groups_cancel_join.main`). The scan reads
/// each slot's group word (`weir_rt_slot_mark`), never a parked frame, which a concurrent wake
/// had cleared or freed (the review: SIGSEGV in 47 to 135 of 500 runs, a race in every `--tsan`
/// run). 20 runs each at 2 and at 4 workers, plain and `--tsan`.
#[test]
fn group_cancel_scans_beside_wakes() {
    for workers in [2, 4] {
        for (label, main, want) in [
            ("cancel", include_str!("groups_cancel.main"), 800),
            ("cancel-join", include_str!("groups_cancel_join.main"), 900),
        ] {
            let src = exec_program(workers, &main.replace("ROUNDS", "400"));
            let want = format!("outcome: value {want}\ntrace: \n");
            threaded_runs_print(&format!("{label}-{workers}"), &src, 20, &want);
        }
    }
}

/// A cancel readies its group's parked task through the word its park left in the slot
/// (`weir_rt_slot_mark`): the task parked on a key nobody wakes runs on and counts, where a
/// slot with no word would leave it parked for the sweep, whose `cancel` unwinds it uncounted.
#[test]
fn group_cancel_readies_a_parked_task_by_its_slot() {
    let main = "
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            let w = t.waker();
            s.fork(|| -> Unit { t.park(w); let o = fetch_add(&out, 1, SeqCst); () });
            t.yield_now();
            s.cancel()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
";
    let src = exec_program(1, main);
    in_slice("cancel-readies-parked", &src);
    let out = Bin::build(&src, O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: value 1\ntrace: \n"
    );
}

/// `slot_group_cancelled` reads the group of the task the drive steps on this thread
/// (`HField::Running`): a task polling it in a `tail` clause, which runs in place, sees its
/// scope's cancel at its first poll and ends, while the `with` body, which is no task, sees none.
#[test]
fn group_cancelled_is_the_running_tasks() {
    let ops = "    tail op cancel(g: &Group) -> Unit;
    tail op cancelled() -> Bool;
    once op yield_now() -> Unit;";
    let clauses = "    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail cancelled() { slot_group_cancelled(self.s) }
    once yield_now() cont k { slot_push_ready(self.s, k) }";
    let fin = "t.cancel(&self.g); t.join(&self.g); t.close(self.g)";
    let main = r#"
fn main[al: Alloc]() -> Int {
    let spins = atomic(0);
    let body = atomic(0);
    with t = Exec(slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                loop {
                    if t.cancelled() { break } else { let o = fetch_add(&spins, 1, SeqCst); t.yield_now() }
                }
            });
            ()
        };
        if t.cancelled() { let o = atomic_swap(&body, 100, SeqCst); () } else { () }
    };
    atomic_load(&spins, SeqCst) +% atomic_load(&body, SeqCst)
}
"#;
    let src = scope_program(false, (ops, clauses), ONE_WORKER, fin) + main;
    in_slice("cancelled-running", &src);
    let out = Bin::build(&src, O0).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: value 0\ntrace: \n"
    );
}

/// A `linear` or `once` clause that drives its own continuation (`resume k(..)`, `cancel k`) reads
/// no task's group after it: the interpreter's `running_group` stops at the clause, whose
/// continuation is spent, and the drive puts back no task (`running_was`), never the frame that
/// may have ended in it. The task first cancels its group, so a read of its group would add 100.
/// Differentially (`in_slice`), then five runs each at `-O0` and `-O2` at two workers.
#[test]
fn group_cancelled_after_driving_own_continuation() {
    let cases = [
        (
            "after-resume",
            include_str!("groups_after_resume.w"),
            "value 1\ntrace: \n",
        ),
        (
            "cancel-in-clause",
            include_str!("groups_cancel_in_clause.w"),
            "value 1\ntrace: \n",
        ),
        (
            "after-resume-parks",
            include_str!("groups_after_resume_parks.w"),
            "value 11\ntrace: after-n\n",
        ),
    ];
    for (label, src, want) in cases {
        in_slice(label, src);
        for opt in [O0, O2] {
            let bin = Bin::build(src, opt);
            for _ in 0..5 {
                let out = bin.run(Device::Sim, &[]);
                assert_eq!(
                    String::from_utf8_lossy(&out.stdout),
                    format!("outcome: {want}"),
                    "{label}"
                );
            }
        }
    }
}

/// A program with groups is one that writes `task_in` and installs a handler with a `Group` field
/// (`tasks::Groups`): an executor whose `spawn_in` writes `task_in` but whose program opens no
/// scope (std::task's `Pool` in a program that only spawns) lays out the 48-byte task header and
/// no group leave, while the same program opening one scope has the 56-byte header and leaves.
/// Only where `slot_group_cancelled` is written too does the executor's `with` frame hold the
/// task its drive steps (`HField::Running`), one pointer more.
#[test]
fn group_word_only_where_a_group_is_held() {
    let ops = "    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op yield_now() -> Unit;";
    let clauses = "    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }";
    let reader = (
        format!("{ops}\n    tail op cancelled() -> Bool;"),
        format!("{clauses}\n    tail cancelled() {{ slot_group_cancelled(self.s) }}"),
    );
    let main = |body: &str| {
        format!(
            "
fn main[al: Alloc]() -> Int {{
    let out = atomic(0);
    with t = Exec(slots[al]()) {{
        t.spawn(|| -> Unit {{ t.yield_now(); let o = fetch_add(&out, 1, SeqCst); () }});
        {body}
    }};
    atomic_load(&out, SeqCst)
}}
"
        )
    };
    let fields = |ir: &str, ty: &str| {
        let l = (ir.lines()).find(|l| l.starts_with(&format!("%s.{ty} = type")));
        l.unwrap_or_default().matches(',').count() + 1
    };
    let header = |label: &str, (ops, clauses): (&str, &str), body: &str| {
        let src = scope_program(false, (ops, clauses), ONE_WORKER, JOIN_CLOSE) + &main(body);
        let ir = in_slice(label, &src).ir;
        let marks = ir.contains("call void @weir_rt_group_leave");
        (fields(&ir, "weir.thdr"), marks, fields(&ir, "frame.Exec"))
    };
    let (thdr, marks, plain) = header("spawn-only", (ops, clauses), "()");
    assert_eq!((thdr, marks), (7, false));
    let scoped = "with s = Scope[t](t.open()) { s.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () }) }";
    let (thdr, marks, scope) = header("one-scope", (ops, clauses), scoped);
    assert_eq!((thdr, marks, scope), (8, true, plain));
    let (thdr, marks, read) = header("one-scope-reads", (&reader.0, &reader.1), scoped);
    assert_eq!((thdr, marks, read), (8, true, plain + 1));
}

/// The group halts a checked program reaches beside the corpus' (a group of another table, a
/// close with a task live: `A-group-other-table-halts`, `A-group-close-without-join-halts`), each
/// with the interpreter's message (the differential compares the outcome line): a `cancel` of a
/// join's continuation the worker took, and the sweep's take with no task of a joined group
/// parked. A closed group joined or tasked, and `slot_drop` with a group open, need a `Group`
/// used after its consuming close or never consumed, which R-Linear refuses.
#[test]
fn group_halts_match_the_interpreter() {
    let main = |body: &str| {
        format!(
            r#"
fn main[al: Alloc]() -> Int {{
    with t = Exec(slots[al]()) {{
        with s = Scope[t](t.open()) {{ {body} }}
    }};
    0
}}
"#
        )
    };
    let cancel_all = "        loop {
            if slot_next(self.s) { let k = slot_take(self.s); cancel k; slot_done(self.s) } else { break }
        };";
    let sweep = "        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        let k = slot_take_joined_parked(self.s);
        cancel k;";
    for (label, worker, body, halt) in [
        (
            "cancelled-join",
            cancel_all,
            "s.fork(|| -> Unit { () })",
            "cancel of a group's join",
        ),
        (
            "take-joined-none",
            sweep,
            "()",
            "`slot_take_joined_parked` with no task of a joined group parked",
        ),
    ] {
        let src = scope_program(false, ("", ""), worker, JOIN_CLOSE) + &main(body);
        in_slice(label, &src);
        let out = Bin::build(&src, O0).run(Device::Sim, &[]);
        let want = format!("outcome: halt \"{halt}\"\n");
        assert!(
            String::from_utf8_lossy(&out.stdout).starts_with(&want),
            "{label}: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}
