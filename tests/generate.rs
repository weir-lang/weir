//! Random Core W program generator (design.md §12 M0 exit criterion: "Generated well-typed
//! programs never trip a monitor").
//!
//! Each seed builds one program from small composable templates over the soundness-critical
//! fragment: borrows and borrow-carrying structs, closures and callbacks, regions (arenas,
//! tracked arenas, homed structs, boxes), effects and handlers (raise, once/linear ops parking
//! continuations in queues, guards, `finally`, extern callbacks) and copy structs, plus the
//! shapes of the corpus.md §5.O soundness holes (`tests/generator/holes.rs`: continuations
//! resumed from `tail`/`terminal` clauses and cleanup, borrowing `resume`/`abort` values, boxes
//! in `forget` structs and regions, owner identities, receiver loans across Δ_inst entries,
//! `resume`/`cancel` and scheduling points, continuation owners across boundaries,
//! migration of borrows and handler state, drop-glue pools, `uninit` locals at `break`,
//! `return` and abort exits, `drops`-bounded glue, handler-state
//! writes, loans carried into a closure's inner loop by its warm start) and of the executor
//! subset (atomics, shared handler tokens crossing threads, `par`, executor tasks), and floats
//! (`tests/generator/float.rs`; Core W only, never the Kernel W fragment's). Generation
//! is type-directed and tracks an approximate model of what each local borrows from, so most
//! programs are plausibly well-typed; a per-program `sloppy` rate
//! deliberately breaks the model to probe the checker's boundary. The checker is the oracle: a
//! program it accepts must run to an outcome (or run out of fuel). A violation or an
//! interpreter panic is a soundness bug.
//!
//! Every decision is drawn from a `generator::Source`: here a seeded splitmix64 (`SplitMix`,
//! the sweep), a Hegel test case (`HegelSource`), or fuzzer bytes (`Bytes`, also driven by
//! the AFL target in `fuzz/`).
//!
//! Env: `WEIR_GEN_N=<n>` programs (default 6000 in an optimised build, 600 in a debug one, which
//! runs about 6x slower and serves the quick loop) from seed `WEIR_GEN_START` (default 0);
//! `WEIR_GEN_SEED=<s>` runs and prints one seed. A failure is minimised (`minimise`: Hegel
//! shrinks its choice sequence, then the mutation fuzzer's AST reductions (`tests/mutator/`)
//! polish the result; at most `WEIR_GEN_SHRINK` judged candidates each, default 100000, 0
//! disables; at most `WEIR_GEN_SHRINK_SECS` seconds over the whole run, default 30) and written
//! to `target/generate-failures/<seed>.w`, and as generated to `<seed>.orig.w`.
//! `WEIR_GEN_HEGEL=1` instead lets Hegel generate `HEGEL_TEST_CASES` programs (default 100;
//! other `HEGEL_*` settings apply) and writes a failure to `hegel-<hash>.w`.
//! `WEIR_GEN_BYTES=<file>` replays a fuzzer input (an AFL crash) and writes a failure to
//! `bytes-<hash>.w`. Accepted programs whose `coin()` exploration hit the path cap are counted
//! as truncated, not as outcomes. Rejected programs are also run without the checker to report
//! which monitors the rejections protect. The full mode's summary counts, per production of
//! `generator::HOLES`, the programs it wrote a statement into: accepted, refused by its
//! `subject` rules alone (one of them reported inside what it wrote), refused otherwise, and
//! unsound. A sweep of at least 6000 programs (the optimised default) fails when one wrote
//! into none, and any sweep fails when one wrote into `MIN_DRAWN` programs or more and none
//! was accepted or refused by its subject rules alone. `WEIR_GEN_DUMP=<dir>` instead only
//! writes each seed's program to `<dir>/<seed>.w` (for `model/gen-diff.sh`).
//! `WEIR_GEN_FRAGMENT=1` takes every program, in each of these modes, from the Kernel W
//! fragment's generator (`generator::generate_kernel`) instead of the full one. Otherwise each
//! seed of the sweep is also a program of the I/O mode (`generator::io::generate_io`:
//! completion-I/O executors under `Loopback` and `Reactor`, pool-backed frames, closure
//! literals with capability parameters handed to recursive calls), reported on its own
//! `generate: io` lines and written to `io-<seed>.w`; `WEIR_GEN_IO=0` leaves it out,
//! `WEIR_GEN_IO=only` runs it alone (and makes it the mode Hegel, `WEIR_GEN_BYTES` and
//! `WEIR_GEN_DUMP` take).

mod common;
mod generator;
mod mutator;

use generator::io::generate_io;
use generator::judge::{Ask, Failure, Judged, MAX_PATHS, Verdict, judge};
use generator::kernel::generate_kernel;
use generator::{Bytes, HOLES, Source, SplitMix, forced, generate, generate_with_holes};
use hegel::generators as gs;
use hegel::{HealthCheck, Hegel, Phase, Settings, TestCase, Verbosity};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Display;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;
use std::process::ExitCode;
use std::time::{Duration, Instant};
use weir::check::Rule;
use weir::interp::Monitor;

// ---------------------------------------------------------------- harness

/// Source markers (`has_marker`) reported as coverage over accepted programs.
const FEATURES: &[(&str, &str)] = &[
    ("borrow-field-store", ".r = "),
    ("&mut", "&mut "),
    ("closure", "| -> "),
    ("fn-param-call", "apply"),
    ("helper", "fn h#"),
    ("inline-hint", "[inline] | [inline("),
    ("simd-window", "let wb#: Array["),
    ("arena", "arena["),
    ("tracked", "tracked_arena["),
    ("alloc_ref", "alloc_ref("),
    ("homed", "L { to:"),
    ("box", "new["),
    ("activation", "with a# {"),
    ("destroy-owner", "destroy a"),
    ("catch", "= Catch"),
    ("finally", "finally"),
    ("on_abort", "on_abort"),
    ("park-queue", "push(self.q"),
    ("cancel", "cancel "),
    ("extern", "call_c"),
    ("callback-helper", "run_cb | tok_cb"),
    ("linear-tok", "Tok {"),
    ("copy", "P {"),
    ("coin", "coin()"),
    ("fallible-pool", "= Pool"),
    ("rc", "rc["),
    ("arc", "arc["),
    ("arc-clone", "arc_clone(&"),
    ("work-stealing", "= WorkStealing"),
    ("main-executor", "with mv = WorkStealing"),
    ("migrate-hop", "= Hop"),
    ("task-exec", "= TExec["),
    ("spawn", ".spawn("),
    ("shield", "shield {"),
    ("realtime", " rt_"),
    ("loop", "loop {"),
    ("loop-fallible-exit", "= Lp"),
    ("recursion", "fn rec"),
    ("fallible-clause", "fallible fx"),
    ("abort-clause-local", "n: x }; if"),
    ("abort-in-closure", "{ let f = ||"),
    ("handler-borrow-field", "Rdh#(r: &Int | (r: &Int) for"),
    ("handler-box-field", "b: Box[_] N"),
    ("handler-tracked-field", ", t: Tracked"),
    ("handler-destruct-field", "g: G, | g: G)"),
    ("op-borrow-result", ".peek()"),
    ("op-mut-param", ".bump("),
    ("op-borrow-param-suspend", ".hold("),
    ("op-borrow-param-raise", ".boom("),
    (
        "finally-resume-int",
        "cont k { push(self.q, k) }\n    finally { let k = pop",
    ),
    ("terminal", "terminal "),
    ("discard", "    discard "),
    ("tracked-move-param", "rel("),
    ("tracked-move-field", "TH {"),
    ("drop-caps", "destroy[fs"),
    ("pub", "pub fn"),
    ("bound", "bound bound"),
    ("fix", "Pin {"),
    // §5.O hole shapes (tests/generator/holes.rs).
    ("loop-tail-value", "= Tail"),
    ("sched-park", "= Sched"),
    ("finally-kick", "finally[s] { s.kick()"),
    ("poker", "= Poker"),
    ("glue-kick", "destroy[p] d"),
    ("guard-kick", "on_abort { p.kick() }"),
    ("finally-guard-kick", "on_abort { s.kick() }"),
    ("extern-kick", "p.kick(); a }"),
    ("resumed-suspends", "= Napper"),
    ("terminal-resume", "terminal die() { let k = pop"),
    ("terminal-poker", "= FailK["),
    ("reenter-raise", "= Reent"),
    ("onabort-resume", "on_abort { resume k"),
    ("terminal-callback", "terminal die(f: fn"),
    ("resume-clause-local", "resume k(&x)"),
    ("resume-field", "resume k(self.r)"),
    ("resume-state", "resume k(&self.n)"),
    ("resume-state-mut", "resume k(&mut self.n)"),
    ("abort-state", "abort(&self.n)"),
    ("abort-field", "abort(self.r)"),
    ("abort-path-copy", "= &xab"),
    ("forget-box-struct", "WB {"),
    ("forget-box-state", "(w: WB"),
    ("box-in-arena", "let rbox"),
    ("rc-of-box", "let rcbox"),
    ("leak-ref-box", "let lbox"),
    ("owner-reassign-mut", "let mown"),
    ("owner-reassign-call", "swap_arena("),
    ("region-sibling", "let tsib"),
    ("tracked-peer-helper", "Notify {"),
    ("loan-delta-inst", "= GRl"),
    ("loan-via-glue", "DRl {"),
    ("loan-cap-params", "fn fcap"),
    ("finally-self-borrow", "finally[c] {"),
    ("finally-self-borrow-shared", "for Bm shared"),
    ("finally-self-borrow-helper", "kick_bm[c]"),
    ("finally-self-borrow-glue", "DBm {"),
    ("finally-own-shape", "= HFs"),
    ("loan-shared-recv", "= HRls("),
    ("loan-mut-result", ".poke()"),
    ("loan-helper", "fn lgo"),
    ("loan-closure", "let lcl"),
    ("loan-callback-arg", "fn lrun"),
    ("loan-via-glue-inst", "DXe {"),
    ("loan-resume-self", "= HPb"),
    ("loan-resume-inst", "= GRs"),
    ("loan-cancel", "cancel k; let v = *p"),
    ("loan-resume-cleanup", "= FinR"),
    ("cont-op-param-queue", "give(x: Queue"),
    ("cont-op-param-cont", "put(k: Cont"),
    ("cont-op-result-push", "= m.mk(); push(q, k)"),
    ("cont-resume-fn", "fn go_k"),
    ("cont-resume-closure", "|c: Cont"),
    ("cont-resume-glue", "drop { let k = pop(self.q)"),
    ("cont-push-fn", "fn stash_k"),
    ("cont-field", "= SchF"),
    ("cont-field-local", "let qf"),
    ("cont-field-handed", "= KeepQ"),
    ("cont-hand-out", "push(q, k); q }"),
    ("cont-hand-out-fresh", "let qo"),
    ("cont-finally-refill", "= SchS"),
    ("cont-finally-store-foreign", "self.q = m"),
    ("migrate-borrow-rc", "= &(*"),
    ("migrate-borrow-affine", "AF {"),
    ("migrate-param", "wait_ref["),
    ("migrate-glue", "DM {"),
    ("migrate-glue-call", "DMW {"),
    ("migrate-clause", "= Hm"),
    (
        "strict-crossing",
        "let rx# = | fn xexit#[ | = Gsx# | = Tkx#",
    ),
    ("migrate-finally", "= Gm"),
    ("destroy-pool", "destroy[s.free]"),
    ("terminal-spin", "= Spin"),
    ("init-break", "let ub"),
    ("init-return", "fn uret"),
    ("init-abort", "let ua"),
    ("glue-drops-bound", "struct DropsW"),
    ("state-invariant", "= InvSt"),
    ("state-buf", "= BufSt"),
    ("state-slice", "= SliceSt"),
    ("elem-borrow-write", "buf_with_capacity<EP>"),
    ("elem-pop", "buf_pop<EP>"),
    ("elem-view", "buf_slice<EP>"),
    // Executor subset (tests/generator/holes.rs `exec_stmt`).
    ("atomic", "atomic("),
    ("shared-plain-cross", "= ShP"),
    ("shared-atomic-cross", "= ShA"),
    ("par", "= Par"),
    ("exec-task", "= Workers"),
    ("exec-clause-migrate", "= Workers1M"),
    ("exec-task-hop", ".hop()"),
    ("exec-wait-helper", "wait_ex[ex"),
    ("write-state-mut", "= HMw"),
    ("write-callee-alias", "fn xwa"),
    ("write-callee-callback", "fn xwc"),
    ("enum-opt", "enum Opt"),
    ("match-val", "match opt"),
    ("match-ref", "match &"),
    ("match-mut", "match &mut "),
    ("enum-destruct", "OptG"),
    ("enum-linear", "OptTok"),
    ("enum-homed", "OptLink"),
    ("generic-option", "Some<"),
    ("generic-result", "Ok<"),
    ("generic-struct", "Wrap<"),
    ("generic-fn", "gen_id<"),
    ("generic-ord", "gen_ord<"),
    ("generic-drops", "gen_kill<"),
    ("generic-homed", "GBox<"),
    ("fixed-int", "from<"),
    ("panic-arith", "add["),
    ("wrap-arith", "+%"),
    ("unwrap-opt", "unwrap"),
    ("region-param", "r_alloc["),
    ("heap-cap", "heap_alloc["),
    ("sig-origin", "sig_first("),
    ("rpoly-callback", "for<r: region>"),
    ("mutex", "mutex("),
    ("portable-callback", ") -> Int portable"),
    ("pool", "pool["),
    ("gen-get", "gen_get"),
    ("gen-set", "gen_set"),
    ("gen-free", "gen_free"),
    ("gen-live", "gen_live("),
    ("generic-nested", "Pair<One<"),
    ("never-payload", "Gone(x)"),
    ("const", "const CK"),
    ("const-len", "Array[CK"),
    ("const-helper", "fn kh"),
    ("const-ct-alloc", "[Alloc"),
    ("const-struct", ": KS ="),
    ("const-enum", ": KE ="),
    ("const-array", "const CK#: Array["),
    ("const-array-len", "Array[CK"),
    ("const-array-struct", "] KS ="),
    ("const-view", ": &Slice u8 ="),
    ("const-view-proved", "byte_at(CK"),
    ("const-view-field", ": KV ="),
    // Boxed closures (holes.rs `dyn_box`, unmarked; `dyn_marked`, marked `&`).
    ("dyn", "= dyn["),
    ("dyn-mut", "] mut || | ] mut fn["),
    ("dyn-per-call-cap", "fn[e: Ep] ||"),
    ("dyn-through-borrow", "dyn_shr( | dyn_excl("),
    ("dyn-compose", "{ dc#() +% 1 }"),
    ("dyn-marked", "] & || | ] mut & ||"),
    ("dyn-marked-borrow", "{ *mr# +% 1 }"),
    // User `Free` handlers with capabilities under `destroy[caps]` (holes.rs `destroy_caps_free`).
    ("free-caps", "= FrA#["),
    ("free-caps-bump", "r.bump(); event(\"FrA"),
    ("free-caps-generic", "fn fck#<T: drops"),
    // Floats (tests/generator/float.rs).
    ("float", "f64 | f32"),
    ("float-struct", "FP {"),
    ("float-payload", "FSome( | FPair("),
    (
        "float-generic",
        "Some<f | None<f | Ok<f | Err<f | Wrap<f | Pair<f | gen_id<f | gen_ord<f | par_copy#<f",
    ),
    ("float-const", "const CK#: f | const CK#: FP"),
    (
        "float-from-int",
        "nearest<Int, f | , f32>(sat< | , f64>(sat< | , f32>(wrap< | , f64>(wrap<",
    ),
    ("float-to-int", "sat<f | try_from<f"),
    ("float-bits", "fto_bits( | ffrom_bits<"),
    ("float-nan-check", "fis_nan("),
    ("float-op-effect", "= FmH"),
    ("float-ord", "= FOrd"),
    ("float-closure", "fa#: f64"),
    ("float-loop", "fs#: f"),
    // Over-aligned types (tests/generator/align.rs).
    ("align", " align("),
    ("align-family", "struct Ai#"),
    ("align-layout", "layout_of<Ai#"),
    ("align-buf", "fn abuf#["),
    ("align-raw-box", "fn araw#["),
    ("align-pool", "fn apool#["),
];

/// The I/O mode's markers (`tests/generator/io.rs`).
const IO_FEATURES: &[(&str, &str)] = &[
    ("net", "fn net#["),
    ("frames", "fn frames#["),
    ("closures", "fn fa#( | fn sv#["),
    ("loopback", "[lb: Loopback"),
    ("reactor", "[rx: Reactor"),
    (
        "reap-oldest",
        "let a = slot_reap[lb] | { slot_reap[lb](self.s) }",
    ),
    ("reap-at", "slot_reap_at["),
    ("fail-at", "slot_fail_at["),
    ("short-at", "slot_short_at["),
    ("enabled-at-count", "slot_reap_at[lb](self.s, n)"),
    ("cancel-all", "slot_cancel_all["),
    ("deadlock-drain", "let r = slot_reap[lb]"),
    ("cancel-request", "ex.stop(wr)"),
    (
        "linear-clause",
        "linear listen | linear connect | linear accept | linear send | linear recv",
    ),
    ("nap", "ex.nap("),
    ("negative-index", "(self.s, 0 -% 1)"),
    ("pump", "= pump_Net#[ex, al]"),
    ("accept-recursion", "= acc#[ex, al](&l"),
    ("strict", " shared strict cross"),
    ("mixed-table", "[lb: Loopback, rx: Reactor"),
    ("par-drain", "par[th] i in 0..1"),
    ("par-drain-two", "par[th] i in 0..2"),
    ("serve-call", "](ex.waker(), c#)"),
    ("serve-handoff", "ex.spawn(move(c"),
    ("second-recv", "code(q#) *% 10"),
    ("reply", "ex.send(ex.waker(), &c"),
    ("pool-frames", "let pl# = pool["),
    ("pool-over-bump", "pool[bp"),
    ("recursion-frames", "fn ev#["),
    ("mutual-recursion", "fn od#["),
    ("closure-panic", "fn[p#: Panic] ||"),
    ("closure-throw", "fn[p#: Throw] ||"),
    ("closure-user", ": Tick#] ||"),
    ("closure-alloc", "]] |x"),
    ("closure-mutual", "fn fb#("),
    ("closure-forwarded", "(f, n -% 1)"),
    ("closure-pool", "let o# = pool[al]()"),
    ("align", " align("),
    ("files", "fn files#["),
    ("file-field-operand", "= ex.save("),
    ("clause-local-loan", "let b2 = b; slot_submit"),
    ("getrandom", "ex.rand(&mut rb"),
    ("sys-run-in", "let tw = sys_run_in["),
    ("park-timeout", "ex.park(pw, "),
];

/// Whether `src` contains `marker`, where ` | ` separates alternatives and `#` in one stands
/// for one or more ASCII digits (a fresh name's counter).
fn has_marker(src: &str, marker: &str) -> bool {
    marker.split(" | ").any(|alt| match alt.split_once('#') {
        None => src.contains(alt),
        Some((pre, post)) => src.match_indices(pre).any(|(i, _)| {
            let rest = &src[i + pre.len()..];
            let digits = rest.len() - rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
            digits > 0 && rest[digits..].starts_with(post)
        }),
    })
}

// ---------------------------------------------------------------- shrinking

/// Minimises `src` with the AST reductions while the program stays checker-accepted and still
/// fails with `want`; stops after judging `budget` candidates or at `deadline`. Returns the
/// smallest program and the number of candidates judged.
fn shrink(src: &str, want: &Failure, budget: usize, deadline: Instant) -> (String, usize) {
    mutator::minimise(
        src,
        budget,
        deadline,
        &mut |t| matches!(judge(t, Ask::default()), Ok(Judged { verdict: Verdict::Unsound(f), .. }) if f == *want),
    )
}

// ---------------------------------------------------------------- hegel

/// Choices drawn from a Hegel test case, so Hegel shrinks the choice sequence and every
/// shrunk candidate is still a generator output.
struct HegelSource<'a>(&'a TestCase);

impl Source for HegelSource<'_> {
    fn below(&mut self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        self.0
            .draw_silent(gs::integers::<u64>().min_value(0).max_value(n as u64 - 1))
            as usize
    }

    fn chance(&mut self, p: f64) -> bool {
        forced(p).unwrap_or_else(|| self.0.draw_silent(gs::weighted_booleans(p)))
    }

    fn span_start(&mut self, label: u64) {
        self.0.start_span(label);
    }

    fn span_end(&mut self) {
        self.0.stop_span(false);
    }
}

/// One choice as a `HegelSource` draws it.
enum Choice {
    Int(u64),
    Bool(bool),
}

/// Records the choices `inner` makes as the draws a `HegelSource` replaying them would make.
struct Record<S> {
    inner: S,
    choices: Vec<Choice>,
}

impl<S: Source> Source for Record<S> {
    fn below(&mut self, n: usize) -> usize {
        let i = self.inner.below(n);
        if n > 1 {
            self.choices.push(Choice::Int(i as u64));
        }
        i
    }

    fn chance(&mut self, p: f64) -> bool {
        let b = self.inner.chance(p);
        if forced(p).is_none() {
            self.choices.push(Choice::Bool(b));
        }
        b
    }
}

/// The choice sequence behind `src`'s program.
fn record(mode: Mode, src: impl Source) -> Vec<Choice> {
    let mut r = Record {
        inner: src,
        choices: Vec::new(),
    };
    mode.generate(&mut r);
    r.choices
}

fn fnv1a(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, &x| {
        (h ^ u64::from(x)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// Makes `choices` the only stored example under `key` in the Hegel database `db`, so the
/// reuse phase replays it and the shrink phase minimises it. Mirrors the on-disk layout and
/// `serialize_choices` encoding of the engine hegeltest pins (hegeltest-c 0.45.1). The entry
/// goes in the `.secondary` corpus: Hegel takes a primary entry to be already shrunk.
fn hegel_db_store(db: &Path, key: &str, choices: &[Choice]) -> std::io::Result<()> {
    let mut v = (choices.len() as u32).to_le_bytes().to_vec();
    for c in choices {
        match *c {
            // Tag 0 (integer), width 10 (length-prefixed two's complement), 9 bytes: non-negative.
            Choice::Int(x) => {
                v.extend([0, 10, 9, 0, 0, 0]);
                v.extend(x.to_le_bytes());
                v.push(0);
            }
            Choice::Bool(b) => v.extend([1, u8::from(b)]),
        }
    }
    let key_dir = |k: &str| db.join(format!("{:016x}", fnv1a(format!("native:{k}").as_bytes())));
    let _ = std::fs::remove_dir_all(key_dir(key));
    let dir = key_dir(&format!("{key}.secondary"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join(format!("{:016x}", fnv1a(&v))), &v)
}

/// Hegel settings shared by both drivers: health checks measure test suites of small,
/// fast cases and only get in the way of whole-program generation.
fn hegel_settings(db: &Path) -> Settings {
    Settings::new()
        .database(Some(db.display().to_string()))
        .suppress_health_check(HealthCheck::all())
}

/// Runs Hegel (replaying the database entry under `key`), failing on an unsound verdict
/// equal to `want` (any, if `None`) so Hegel shrinks it. Once a failure is found, programs
/// past `budget` more or `time` later pass unjudged, which ends shrinking. Returns the smallest
/// failing program with its failure, and the number of programs judged.
fn hegel_run(
    mode: Mode,
    settings: Settings,
    key: &str,
    want: Option<&Failure>,
    budget: usize,
    time: Duration,
) -> (Option<(String, Failure)>, usize) {
    let min: RefCell<Option<(String, Failure)>> = RefCell::new(None);
    let judged = Cell::new(0);
    let found: Cell<Option<(Instant, usize)>> = Cell::new(None);
    let test = |tc: TestCase| {
        if let Some((at, n)) = found.get()
            && (judged.get() - n >= budget || at.elapsed() >= time)
        {
            return;
        }
        judged.set(judged.get() + 1);
        let src = mode.generate(HegelSource(&tc));
        let Ok(Judged {
            verdict: Verdict::Unsound(f),
            report,
            ..
        }) = judge(&src, Ask::default())
        else {
            return;
        };
        if want.is_some_and(|w| *w != f) {
            return;
        }
        tc.note(&format!("{report}\n{src}"));
        if found.get().is_none() {
            found.set(Some((Instant::now(), judged.get())));
        }
        let msg = f.to_string();
        let mut m = min.borrow_mut();
        if m.as_ref().is_none_or(|(s, _)| src.len() < s.len()) {
            *m = Some((src, f));
        }
        drop(m);
        panic!("unsound: {msg}");
    };
    let h = Hegel::new(test)
        .settings(settings)
        .__database_key(key.to_string());
    // Hegel reports the shrunk failure by panicking; `min` already holds it.
    let _ = panic::catch_unwind(AssertUnwindSafe(|| h.run()));
    (min.into_inner(), judged.get())
}

/// Minimises the failing program `src` generated from `choices` (recorded from any source)
/// in two stages sharing `budget` judged candidates and `time`. Hegel replays `choices` and
/// shrinks the choice sequence, so every candidate is a generator output (spans let it drop a
/// whole statement, expression or helper); `shrink` then deletes what no generator output
/// can lack (unused declarations and capabilities, the minimum statement count). Returns the
/// program and the number of candidates judged.
#[allow(clippy::too_many_arguments)]
fn minimise(
    mode: Mode,
    db: &Path,
    key: &str,
    src: &str,
    choices: &[Choice],
    want: &Failure,
    budget: usize,
    time: Duration,
) -> (String, usize) {
    let t0 = Instant::now();
    if let Err(e) = hegel_db_store(db, key, choices) {
        println!("hegel: cannot store {key} in {}: {e}", db.display());
    }
    let settings = hegel_settings(db)
        .phases([Phase::Reuse, Phase::Shrink])
        .seed(Some(0))
        .verbosity(Verbosity::Quiet);
    let (found, hegel_judged) = hegel_run(mode, settings, key, Some(want), budget, time);
    let start = found.map_or_else(|| src.to_string(), |(m, _)| m);
    let (min, judged) = shrink(&start, want, budget.saturating_sub(hegel_judged), t0 + time);
    (min, hegel_judged + judged)
}

/// Hegel-driven generation (`WEIR_GEN_HEGEL`): `HEGEL_TEST_CASES` programs (default 100).
/// The first unsound one is shrunk, printed and written to
/// `target/generate-failures/hegel-<hash>.w`; Hegel's database replays it on the next run.
fn hegel_explore(mode: Mode, fail_dir: &Path, budget: usize, secs: u64) -> ExitCode {
    let t0 = Instant::now();
    let time = Duration::from_secs(secs);
    let (found, judged) = hegel_run(
        mode,
        hegel_settings(&fail_dir.join("hegel-db")),
        "explore",
        None,
        budget,
        time,
    );
    let Some((min, why)) = found else {
        println!(
            "generate (hegel): {judged} programs, 0 unsound, {:.1}s",
            t0.elapsed().as_secs_f64()
        );
        return ExitCode::SUCCESS;
    };
    let (min, _) = shrink(&min, &why, budget, Instant::now() + time);
    let path = fail_dir.join(format!("hegel-{:016x}.w", fnv1a(min.as_bytes())));
    let _ = std::fs::create_dir_all(fail_dir);
    let _ = std::fs::write(&path, format!("// hegel: {why}\n{min}"));
    println!(
        "FAIL (hegel) {why}, {:.1}s, written to {}\n{min}",
        t0.elapsed().as_secs_f64(),
        path.display()
    );
    ExitCode::FAILURE
}

/// Replays a fuzzer input (`WEIR_GEN_BYTES`, e.g. an AFL crash from `fuzz/`): prints the
/// program and verdict; an unsound one is minimised and written to
/// `target/generate-failures/bytes-<hash>.w`.
fn replay_bytes(mode: Mode, path: &Path, fail_dir: &Path, budget: usize, secs: u64) -> ExitCode {
    let data = match std::fs::read(path) {
        Ok(d) => d,
        Err(e) => {
            println!("cannot read {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    };
    let src = mode.generate(Bytes::new(&data));
    let why = match judge(
        &src,
        Ask {
            witness: false,
            diagnostics: true,
        },
    ) {
        Err(e) => {
            println!("PARSE FAIL: {e}\n{src}");
            return ExitCode::FAILURE;
        }
        Ok(Judged {
            verdict: Verdict::Unsound(why),
            ..
        }) => why,
        Ok(j) => {
            println!("{src}\n{}", j.report);
            return ExitCode::SUCCESS;
        }
    };
    let key = format!("bytes-{:016x}", fnv1a(&data));
    let (min, _) = minimise(
        mode,
        &fail_dir.join("hegel-db"),
        &key,
        &src,
        &record(mode, Bytes::new(&data)),
        &why,
        budget,
        Duration::from_secs(secs),
    );
    let out = fail_dir.join(format!("{key}.w"));
    let _ = std::fs::create_dir_all(fail_dir);
    let _ = std::fs::write(&out, format!("// {}: {why}\n{min}", path.display()));
    println!("FAIL {why}, written to {}\n{min}", out.display());
    ExitCode::FAILURE
}

/// `xs`'s value for `k`, appended as the default if absent (a tally keyed by a type with
/// equality alone).
fn entry<K: PartialEq, V: Default>(xs: &mut Vec<(K, V)>, k: K) -> &mut V {
    let i = match xs.iter().position(|(x, _)| *x == k) {
        Some(i) => i,
        None => {
            xs.push((k, V::default()));
            xs.len() - 1
        }
    };
    &mut xs[i].1
}

/// `key count, …` by descending count.
fn by_count<K: Display>(m: impl IntoIterator<Item = (K, usize)>) -> String {
    let mut v: Vec<(usize, String)> = m.into_iter().map(|(k, c)| (c, k.to_string())).collect();
    v.sort_unstable_by(|a, b| b.cmp(a));
    v.iter()
        .map(|(c, k)| format!("{k} {c}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Which generator writes the programs: the full one, the Kernel W fragment's
/// (`WEIR_GEN_FRAGMENT`), or the I/O mode's (`tests/generator/io.rs`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Full,
    Fragment,
    Io,
}

impl Mode {
    fn generate(self, src: impl Source) -> String {
        match self {
            Mode::Full => generate(src),
            Mode::Fragment => generate_kernel(src),
            Mode::Io => generate_io(src),
        }
    }

    /// What its summary lines say after `generate:`, and what its failure files and Hegel keys
    /// start with: the I/O mode's seeds are the full mode's numbers too.
    fn tag(self) -> &'static str {
        match self {
            Mode::Full | Mode::Fragment => "",
            Mode::Io => "io ",
        }
    }

    fn file_tag(self) -> &'static str {
        match self {
            Mode::Full | Mode::Fragment => "",
            Mode::Io => "io-",
        }
    }

    /// The coverage markers reported over its programs.
    fn features(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Mode::Full | Mode::Fragment => FEATURES,
            Mode::Io => IO_FEATURES,
        }
    }
}

/// What one mode's programs came to over a sweep.
struct Tally {
    mode: Mode,
    n: usize,
    accepted: usize,
    outcome: usize,
    inconclusive: usize,
    truncated: usize,
    total_paths: usize,
    by_rule: BTreeMap<Rule, usize>,
    by_monitor: Vec<(Monitor, usize)>,
    witnessed: usize,
    by_failure: Vec<(Failure, Vec<u64>)>,
    /// Per feature: (accepted, generated) programs containing its marker.
    features: Vec<(usize, usize)>,
    /// Per `HOLES` production (the full mode's only), what the programs it wrote a statement
    /// into came to.
    holes: Vec<HoleTally>,
    unsound: Vec<u64>,
    parse_fail: usize,
}

impl Tally {
    fn new(mode: Mode) -> Tally {
        Tally {
            mode,
            n: 0,
            accepted: 0,
            outcome: 0,
            inconclusive: 0,
            truncated: 0,
            total_paths: 0,
            by_rule: BTreeMap::new(),
            by_monitor: Vec::new(),
            witnessed: 0,
            by_failure: Vec::new(),
            features: vec![(0, 0); mode.features().len()],
            holes: match mode {
                Mode::Full => vec![HoleTally::default(); HOLES.len()],
                Mode::Fragment | Mode::Io => Vec::new(),
            },
            unsound: Vec::new(),
            parse_fail: 0,
        }
    }

    fn report(self, secs: f64) {
        let t = self.mode.tag();
        let rejected = self.n - self.accepted - self.parse_fail;
        println!(
            "generate: {t}rejected programs by rule: {}",
            by_count(self.by_rule)
        );
        println!(
            "generate: {t}rejected programs whose unchecked run trips a monitor: {} ({})",
            self.witnessed,
            by_count(self.by_monitor)
        );
        let cov: Vec<String> = (self.mode.features().iter())
            .zip(&self.features)
            .map(|((name, _), (a, g))| format!("{name} {a}/{g}"))
            .collect();
        println!(
            "generate: {t}accepted/generated programs using: {}",
            cov.join(", ")
        );
        if !self.holes.is_empty() {
            let ys: Vec<String> = (HOLES.iter().zip(&self.holes))
                .map(|(h, c)| {
                    let HoleTally {
                        accepted,
                        own,
                        elsewhere,
                        unsound,
                    } = c;
                    format!("{h:?} {}/{accepted}/{own}/{elsewhere}/{unsound}", c.drawn())
                })
                .collect();
            println!(
                "generate: {t}drawn/accepted/refused-by-own-rule/refused-elsewhere/unsound programs per hole: {}",
                ys.join(", ")
            );
        }
        println!(
            "generate: {t}{} programs, {} accepted ({:.1}%), {rejected} rejected, {} outcome, {} inconclusive, {} truncated (>{MAX_PATHS} paths), {} coin paths, {} unsound, {} parse failures, {secs:.1}s",
            self.n,
            self.accepted,
            100.0 * self.accepted as f64 / self.n.max(1) as f64,
            self.outcome,
            self.inconclusive,
            self.truncated,
            self.total_paths,
            self.unsound.len(),
            self.parse_fail,
        );
        for (why, seeds) in &self.by_failure {
            println!("unsound {t}{why}: {} {seeds:?}", seeds.len());
        }
    }

    /// The `HOLES` that wrote into none of a sweep of at least 6000 programs, and those that
    /// exercised nothing: drawn into at least `MIN_DRAWN` programs, none accepted (sound or
    /// not) or refused by its `subject` rules alone. Such a production's every draw is refused
    /// by something else, so a regression of its own rule changes no verdict the sweep sees
    /// (decisions 7950, 8294).
    fn dead_holes(&self) -> Vec<String> {
        let silent = (HOLES.iter().zip(&self.holes))
            .filter(|(_, c)| self.n >= 6000 && c.drawn() == 0)
            .map(|(h, _)| format!("{h:?} (wrote into no program)"));
        let idle = (HOLES.iter().zip(&self.holes))
            .filter(|(_, c)| c.drawn() >= MIN_DRAWN && c.accepted + c.own + c.unsound == 0)
            .map(|(h, c)| {
                format!(
                    "{h:?} ({} drawn, none accepted or refused by {} alone)",
                    c.drawn(),
                    (h.subject().iter().map(|r| r.name()))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            });
        silent.chain(idle).collect()
    }
}

/// A sweep checks a production for `dead_holes` once it wrote into this many programs. The
/// sweep is seeded, so a given generator and seed range always give the same counts; the bound
/// only has to hold across the reshuffle a changed production makes (decision 8053). Over seeds
/// 0..30000 at the base of decision 8450 the lowest share of a production's programs accepted or
/// refused by its subject rules alone was 2 in 61; at that share 150 programs have none with
/// probability 0.6%, and the 100 000-program sweep of `just deep` draws the rarest production
/// about 150 times.
const MIN_DRAWN: usize = 150;

/// What the programs one `HOLES` production wrote into came to: accepted and sound, refused
/// by its `subject` rules alone with one of them reported inside what it wrote, refused
/// otherwise, accepted and unsound.
#[derive(Clone, Copy, Default)]
struct HoleTally {
    accepted: usize,
    own: usize,
    elsewhere: usize,
    unsound: usize,
}

impl HoleTally {
    fn drawn(&self) -> usize {
        self.accepted + self.own + self.elsewhere + self.unsound
    }
}

fn main() -> ExitCode {
    let seeds: Vec<u64> = match common::env_num("WEIR_GEN_SEED") {
        Some(s) => vec![s],
        None => {
            let start = common::env_num("WEIR_GEN_START").unwrap_or(0);
            let default_n = if cfg!(debug_assertions) { 600 } else { 6000 };
            (start..start + common::env_num("WEIR_GEN_N").unwrap_or(default_n)).collect()
        }
    };
    let shrink_budget = common::env_num("WEIR_GEN_SHRINK").unwrap_or(100_000) as usize;
    let shrink_secs = common::env_num("WEIR_GEN_SHRINK_SECS").unwrap_or(30);
    let single = seeds.len() == 1;
    let fail_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/generate-failures");
    let hegel_db = fail_dir.join("hegel-db");
    // Each seed is a program of each mode in play; the first is the one Hegel, fuzzer replay
    // and `WEIR_GEN_DUMP` take.
    let modes: &[Mode] = match (
        std::env::var_os("WEIR_GEN_FRAGMENT"),
        std::env::var("WEIR_GEN_IO").as_deref(),
    ) {
        (Some(_), _) => &[Mode::Fragment],
        (None, Ok("only")) => &[Mode::Io],
        (None, Ok("0")) => &[Mode::Full],
        (None, _) => &[Mode::Full, Mode::Io],
    };
    let mode = modes[0];
    if std::env::var_os("WEIR_GEN_HEGEL").is_some() {
        return hegel_explore(mode, &fail_dir, shrink_budget, shrink_secs);
    }
    if let Some(path) = std::env::var_os("WEIR_GEN_BYTES") {
        return replay_bytes(
            mode,
            Path::new(&path),
            &fail_dir,
            shrink_budget,
            shrink_secs,
        );
    }
    if let Some(dir) = std::env::var_os("WEIR_GEN_DUMP") {
        let dir = Path::new(&dir);
        std::fs::create_dir_all(dir).expect("create WEIR_GEN_DUMP dir");
        common::par_map(&seeds, |&seed| {
            let src = mode.generate(SplitMix::new(seed));
            std::fs::write(dir.join(format!("{seed}.w")), src).expect("write program");
        });
        println!(
            "generate: dumped {} programs to {}",
            seeds.len(),
            dir.display()
        );
        return ExitCode::SUCCESS;
    }
    let start = Instant::now();
    let mut shrink_left = Duration::from_secs(shrink_secs);
    struct SeedRes {
        mode: Mode,
        seed: u64,
        src: String,
        judged: Result<Judged, String>,
        used: Vec<bool>,
        /// Per `HOLES` production that wrote into the program, the rules of the diagnostics
        /// inside what it wrote (`Drawn::ranges`).
        holes: Vec<(usize, BTreeSet<Rule>)>,
    }
    let ask = Ask {
        witness: true,
        diagnostics: single,
    };
    let jobs: Vec<(Mode, u64)> = (modes.iter())
        .flat_map(|&m| seeds.iter().map(move |&s| (m, s)))
        .collect();
    let results: Vec<SeedRes> = common::par_map(&jobs, |&(mode, seed)| {
        let (src, drawn) = match mode {
            Mode::Full => {
                let (src, d) = generate_with_holes(SplitMix::new(seed));
                (src, Some(d))
            }
            Mode::Fragment | Mode::Io => (mode.generate(SplitMix::new(seed)), None),
        };
        let judged = judge(&src, ask);
        let used = (mode.features().iter())
            .map(|(_, m)| has_marker(&src, m))
            .collect();
        let at: &[(Rule, u32)] = match &judged {
            Ok(Judged {
                verdict: Verdict::Rejected { at, .. },
                ..
            }) => at,
            _ => &[],
        };
        let holes = (drawn.iter())
            .flat_map(|d| {
                (0..HOLES.len())
                    .filter(|&i| d.wrote[i])
                    .map(move |i| (d, i))
            })
            .map(|(d, i)| {
                let ranges = d.ranges(&src, i);
                let inside = |lo: u32| ranges.iter().any(|&(a, b)| (a..b).contains(&(lo as usize)));
                let rules = at.iter().filter(|(_, lo)| inside(*lo)).map(|(r, _)| *r);
                (i, rules.collect())
            })
            .collect();
        SeedRes {
            mode,
            seed,
            src,
            judged,
            used,
            holes,
        }
    });
    let mut tallies: Vec<Tally> = modes.iter().map(|&m| Tally::new(m)).collect();
    for r in results {
        let (mode, seed, src) = (r.mode, r.seed, r.src);
        let t = (tallies.iter_mut())
            .find(|t| t.mode == mode)
            .expect("a tally per mode");
        t.n += 1;
        if single {
            println!("{src}");
        }
        let j = match r.judged {
            Err(e) => {
                t.parse_fail += 1;
                println!("PARSE FAIL {}seed {seed}: {e}\n{src}", mode.tag());
                continue;
            }
            Ok(j) => j,
        };
        t.total_paths += j.paths;
        if single {
            println!("{}", j.report);
        }
        let used = r.used;
        for (f, &u) in t.features.iter_mut().zip(&used) {
            f.1 += usize::from(u);
        }
        let refused = match &j.verdict {
            Verdict::Rejected { rules, .. } => Some(rules),
            _ => None,
        };
        for (i, inside) in &r.holes {
            let (h, subject) = (&mut t.holes[*i], HOLES[*i].subject());
            match (refused, &j.verdict) {
                (Some(rules), _)
                    if rules.iter().all(|r| subject.contains(r))
                        && inside.iter().any(|r| subject.contains(r)) =>
                {
                    h.own += 1
                }
                (Some(_), _) => h.elsewhere += 1,
                (None, Verdict::Unsound(_)) => h.unsound += 1,
                (None, _) => h.accepted += 1,
            }
        }
        match j.verdict {
            Verdict::Rejected { rules, monitor, .. } => {
                for rule in rules {
                    *t.by_rule.entry(rule).or_default() += 1;
                }
                if let Some(m) = monitor {
                    t.witnessed += 1;
                    *entry(&mut t.by_monitor, m) += 1;
                }
                continue;
            }
            Verdict::Outcome => t.outcome += 1,
            Verdict::Inconclusive => t.inconclusive += 1,
            Verdict::Truncated => t.truncated += 1,
            Verdict::Unsound(why) => {
                let t0 = Instant::now();
                let name = format!("{}{seed}", mode.file_tag());
                let min = if shrink_budget == 0 {
                    src.clone()
                } else {
                    let (min, judged) = minimise(
                        mode,
                        &hegel_db,
                        &format!("{}seed-{seed}", mode.file_tag()),
                        &src,
                        &record(mode, SplitMix::new(seed)),
                        &why,
                        shrink_budget,
                        shrink_left,
                    );
                    println!(
                        "shrunk {}seed {seed}: {} -> {} bytes, {judged} candidates judged, {:.1}s",
                        mode.tag(),
                        src.len(),
                        min.len(),
                        t0.elapsed().as_secs_f64()
                    );
                    min
                };
                shrink_left = shrink_left.saturating_sub(t0.elapsed());
                println!("FAIL {}seed {seed}: {}\n{min}", mode.tag(), j.report);
                let head = format!(
                    "// {}seed {seed}: {}\n",
                    mode.tag(),
                    j.report.replace('\n', " | ")
                );
                let _ = std::fs::create_dir_all(&fail_dir);
                let _ = std::fs::write(
                    fail_dir.join(format!("{name}.orig.w")),
                    format!("{head}{src}"),
                );
                let _ = std::fs::write(fail_dir.join(format!("{name}.w")), format!("{head}{min}"));
                entry(&mut t.by_failure, why).push(seed);
                t.unsound.push(seed);
            }
        }
        t.accepted += 1;
        for (f, &u) in t.features.iter_mut().zip(&used) {
            f.0 += usize::from(u);
        }
    }
    let secs = start.elapsed().as_secs_f64();
    let mut clean = true;
    for t in tallies {
        let dead = t.dead_holes();
        clean &= t.unsound.is_empty() && t.parse_fail == 0 && dead.is_empty();
        t.report(secs);
        if !dead.is_empty() {
            println!(
                "generate: holes that exercised nothing: {}",
                dead.join("; ")
            );
        }
    }
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
