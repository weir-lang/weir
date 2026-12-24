//! Differential and IR tests for the native slice (`src/native/`).

#[path = "native/arrays.rs"]
mod arrays;
#[path = "native/base64.rs"]
mod base64;
#[path = "native/bind.rs"]
mod bind;
#[path = "native/cgu.rs"]
mod cgu;
#[path = "native/claims.rs"]
mod claims;
#[path = "native/cleanup.rs"]
mod cleanup;
mod common;
#[path = "native/confine.rs"]
mod confine;
#[path = "native/contract.rs"]
mod contract;
#[path = "native/cpu.rs"]
mod cpu;
#[path = "native/debug.rs"]
mod debug;
#[path = "native/fd_table.rs"]
mod fd_table;
#[path = "native/floats.rs"]
mod floats;
#[allow(dead_code)] // generate.rs lints the generator
mod generator;
#[path = "native/groups.rs"]
mod groups;
#[path = "native/halt.rs"]
mod halt;
#[path = "native/held_owner.rs"]
mod held_owner;
#[path = "native/inline.rs"]
mod inline;
#[path = "native/link.rs"]
mod link;
#[path = "native/map.rs"]
mod map;
#[path = "native/nul_text.rs"]
mod nul_text;
#[path = "native/pool_moves.rs"]
mod pool_moves;
#[path = "native/scan.rs"]
mod scan;
#[path = "native/simd.rs"]
mod simd;
#[path = "native/stack.rs"]
mod stack;
#[path = "native/startup.rs"]
mod startup;
#[path = "native/stdout.rs"]
mod stdout;
#[path = "native/toolchain.rs"]
mod toolchain;
#[allow(dead_code)] // tests/unicode.rs uses the rest
#[path = "unicode/tables.rs"]
mod unicode_tables;
#[allow(dead_code)] // tests/unicode.rs uses the rest
#[path = "unicode/ucd.rs"]
mod unicode_ucd;
#[path = "native/utf8.rs"]
mod utf8;

use std::collections::{BTreeSet, HashMap};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::LazyLock;
use std::time::{Duration, Instant};

use common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use generator::io::generate_io;
use generator::{Source, SplitMix, generate};
use weir::coins::CoinPath;
use weir::interp::{self, Choice, Limit, Limits, Rare, RunResult, StepKind};
use weir::native::{
    self, BuildOpts, ClaimMode, EmitOpts, Isa, LocKind, Locations, OptLevel, Remarks, Sanitizer,
    Target,
};
use weir::syntax::Foreign;

/// Paths the differential explores for a program without scheduler choices.
const DIFF_MAX_PATHS: usize = 64;
/// Paths explored for a program with `par`: the native run must land in their outcome set.
const PAR_MAX_PATHS: usize = common::MAX_PATHS;

/// What the suite covers for `just land`, which sets `WEIR_NATIVE_SINCE` to the commit it lands
/// on: the differential's -O0 build alone; and of the sets of whole programs (the corpus,
/// tests/std, the surface cases, the generated seeds), all where the merge changes what every
/// program runs on (`RUNS_ON`), else what it changed and a tenth that turns with each landing.
/// Everything otherwise, as in `just background`.
struct Landing {
    changed: BTreeSet<PathBuf>,
    /// The turn of this landing's tenth; none when it covers the sets whole.
    tenth: Option<u64>,
}

/// The backend and its runtime, the interpreter each run is held to, and the libraries: a change
/// to one reaches programs whose own text did not change.
const RUNS_ON: [&str; 5] = [
    "src/native/",
    "src/layout.rs",
    "src/interp",
    "src/prelude",
    "std/",
];

static LANDING: LazyLock<Option<Landing>> = LazyLock::new(|| {
    let since = std::env::var("WEIR_NATIVE_SINCE").ok()?;
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .args(args)
            .output_within(RUN_LIMIT)
            .expect("run git");
        assert!(out.status.success(), "git {args:?}: {out:?}");
        String::from_utf8(out.stdout).expect("UTF-8 from git")
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let landings = git(&["rev-list", "--count", "--first-parent", &since]);
    let changed = git(&["diff", "--name-only", &since]);
    let whole = (changed.lines()).any(|l| RUNS_ON.iter().any(|r| l.starts_with(r)));
    Some(Landing {
        changed: changed.lines().map(|l| root.join(l)).collect(),
        tenth: (!whole).then(|| landings.trim().parse::<u64>().expect("a count") % 10),
    })
});

/// The programs of `files` this run covers (`Landing`).
fn covered(mut files: Vec<PathBuf>) -> Vec<PathBuf> {
    if let Some(l) = &*LANDING
        && let Some(tenth) = l.tenth
    {
        // By its own name, so a program added beside it moves no other's turn.
        let turn = |p: &Path| {
            let name = p.file_name().expect("a file").as_encoded_bytes();
            (name.iter()).fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(b.into())) % 10
        };
        files.retain(|p| l.changed.contains(p) || turn(p) == tenth);
    }
    files
}

/// Choices only the interpreter's thread simulation makes: native consumes no coin for them, and
/// under `--sequential-par` its serialised threads take the default path's (decision 2540). A
/// weak-memory choice is the hardware's natively: which store a load reads, where a store goes.
fn scheduler_choice(c: Choice) -> bool {
    matches!(
        c,
        Choice::Schedule | Choice::Preempt | Choice::StaleRead | Choice::StoreOrder | Choice::Older
    )
}

/// A choice native never makes: the device's (it completes the first in the device's order,
/// nothing faults, every byte op transfers its full count, and a `sys_try` of an enabled op
/// completes), and a pause of a world's task (systems.md §21.17). A cancel request against an
/// enabled op is one it makes: the simulated device reads the `--coins` answer.
fn device_choice(c: Choice) -> bool {
    matches!(
        c,
        Choice::Device
            | Choice::DeviceOldest
            | Choice::DeviceFault
            | Choice::Short
            | Choice::WouldBlock
            | Choice::Pause
    )
}

/// `src` analysed as a Core W program.
fn analysis(src: &str) -> weir::Analysis {
    weir::Analysis::new("native.w", src)
}

/// A `.w` or `.weir` file's analysis.
fn file_analysis(path: &Path, src: &str) -> weir::Analysis {
    weir::Analysis::load(
        &path.to_string_lossy(),
        src,
        &weir::package::FsLoader,
        Default::default(),
    )
}

/// `an`'s accepted program, with what its check gave the nodes lowering reads.
fn typed(an: &weir::Analysis) -> weir::check::Index<'_> {
    an.accepted().expect("check")
}

/// The native LLVM IR of `src`.
fn emit_ir(src: &str) -> String {
    emit_ir_for(src, Isa::default())
}

/// The native LLVM IR of `src` for a target with `isa`.
fn emit_ir_for(src: &str, isa: Isa) -> String {
    let an = analysis(src);
    let emit = EmitOpts {
        isa,
        ..EmitOpts::new(an.sources())
    };
    native::emit_llvm(&typed(&an), emit)
        .expect("inside the slice")
        .ir
}

/// `ir` after `clang -O2`.
fn optimised(ir: &str) -> String {
    native::optimise_llvm(ir).expect("clang -O2 -S -emit-llvm")
}

/// One `event` of an explored path: its text, strand and vector clock.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct TraceEvent {
    text: String,
    strand: usize,
    clock: Vec<u64>,
}

/// One interpreter path: every choice made with its kind, its events if kept, the heap
/// allocations it leaves unfreed (`StepKind::Unfreed`), and its result.
struct Traced {
    made: Vec<bool>,
    kinds: Vec<Choice>,
    events: Vec<TraceEvent>,
    unfreed: usize,
    result: RunResult,
}

/// Whether a traced path keeps its `event`s (only the `par` membership checks read them).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Events {
    Skip,
    Keep,
}

impl Traced {
    /// The path forced to `forced` (later choices default as in `run_path`) under `limits`.
    fn run(idx: &weir::check::Index<'_>, limits: Limits, forced: &[bool], keep: Events) -> Traced {
        let (mut kinds, mut events, mut unfreed) = (Vec::new(), Vec::new(), 0);
        let mut sink = |s: &interp::Step<'_>| match s.kind {
            StepKind::Choice { what, .. } => kinds.push(what),
            StepKind::Event {
                text,
                strand,
                clock,
            } if keep == Events::Keep => events.push(TraceEvent {
                text: text.to_string(),
                strand,
                clock: clock.to_vec(),
            }),
            StepKind::Unfreed { blocks } => unfreed = blocks,
            _ => {}
        };
        let forced = interp::Forced::Made(forced);
        let (result, made) = interp::run_path(idx, "main", limits, forced, Some(&mut sink));
        Traced {
            made,
            kinds,
            events,
            unfreed,
            result,
        }
    }

    /// The `outcome:` line, when the path ends in an outcome.
    fn head(&self) -> Option<String> {
        match &self.result {
            RunResult::Outcome { outcome, .. } => Some(format!("outcome: {outcome}")),
            _ => None,
        }
    }

    /// The choices made with their kinds.
    fn choices(&self) -> impl Iterator<Item = (bool, Choice)> + '_ {
        self.made.iter().copied().zip(self.kinds.iter().copied())
    }
}

/// Every path of a program in odometer order: each flips the last `false` choice of the one
/// before and drops the choices after it.
struct Paths<'a, 'p> {
    idx: &'a weir::check::Index<'p>,
    limits: Limits,
    keep: Events,
    next: Option<Vec<bool>>,
}

impl<'a, 'p> Paths<'a, 'p> {
    fn new(idx: &'a weir::check::Index<'p>, limits: Limits, keep: Events) -> Self {
        Paths {
            idx,
            limits,
            keep,
            next: Some(Vec::new()),
        }
    }
}

impl Iterator for Paths<'_, '_> {
    type Item = Traced;

    fn next(&mut self) -> Option<Traced> {
        let forced = self.next.take()?;
        let t = Traced::run(self.idx, self.limits, &forced, self.keep);
        if let Some(j) = t.made.iter().rposition(|b| !b) {
            let mut next = t.made[..j].to_vec();
            next.push(true);
            self.next = Some(next);
        }
        Some(t)
    }
}

/// A program the differential ran natively: its -O0 build's IR and each run's runtime allocation
/// count, the same at -O0 and -O2.
#[derive(Debug)]
struct Inside {
    ir: String,
    counts: Vec<u64>,
}

/// What the differential made of a program.
#[derive(Debug)]
enum Diff {
    /// The checker rejects it.
    Rejected,
    /// Native lowering refuses it.
    Outside(native::Outside),
    /// No explored path ends in an outcome a native run reproduces.
    NoOutcome,
    In(Inside),
}

/// Runs the differential on `an`'s program. Without `par`, each explored outcome path is one
/// run whose output must be the path's. With `par` (scheduler choices), the runs are the
/// distinct assignments of the choices native makes, each landing among those paths'
/// outcomes, else among every explored outcome (when coin use depends on the interleaving). A
/// path on which every thread blocks is a run native reproduces too, as its `inconclusive
/// deadlock` with the path's trace (a program whose schedule can deadlock: a `linear` op no
/// cancel reaches waits on a peer that failed); any other native deadlock is reported as an
/// inconclusive mismatch. When every `par` site runs on threads, the run with no coin set prints
/// exactly the default path's output (every choice `false`): the serialised threads hand over
/// where the interpreter's default schedule does (decision 2540). Each run's allocation count must
/// be the same at -O0 and -O2 (design.md §10.3). The -O2 build's IR carries line-table locations
/// (the -O0 build's and `Inside::ir` none), so every program's debug metadata passes LLVM's
/// verifier through inlining and changes no run.
///
/// A landing's differential builds at -O0 alone (`Landing`).
fn differential(label: &str, an: &weir::Analysis) -> Result<Diff, String> {
    differential_linked(label, an, &[], Target::HOST, [ClaimMode::Stated; 2])
}

/// `differential` of a program of the tree's sets, the regression gate of the checker's claims
/// too: the -O0 build tests each claim where it would be stated (`--check-claims`), so a run
/// that ends as interpreted reached no false one, and the -O2 build states them, for LLVM to use.
fn claims_differential(label: &str, an: &weir::Analysis) -> Result<Diff, String> {
    let claims = [ClaimMode::Checked, ClaimMode::Stated];
    differential_linked(label, an, &[], Target::HOST, claims)
}

/// Whether a build of a program tests a claim (`claims_differential`).
fn tests_a_claim(inside: &Inside) -> bool {
    inside.ir.contains("call void @weir.claim(")
}

/// `differential` with `libs` linked beside libc and libm (`BuildOpts::libs`), built for
/// `target` (its instructions chosen by `native::target_isa`, as `weir build` does), with the
/// checker's claims stated or checked at -O0 and at -O2 as `claims` says. A program whose `main`
/// names a foreign effect (W-Root clause 6) runs by outcome membership too (research/ffi.md
/// §4.3): natively the
/// root installs the `link` handler, which consumes none of the model's coins, so each native
/// run (the coins each explored path makes, as above) must print some explored path's output,
/// not necessarily its own, and no run is held to the default path's; its heap must be freed
/// when every explored path frees it.
fn differential_linked(
    label: &str,
    an: &weir::Analysis,
    libs: &[String],
    target: Target,
    claims: [ClaimMode; 2],
) -> Result<Diff, String> {
    let sm = an.sources();
    an.program().map_err(|e| sm.show(e).to_string())?;
    let Some(checked) = an.accepted() else {
        return Ok(Diff::Rejected);
    };
    let foreign = names_foreign(&checked);
    let isa = native::target_isa(target).map_err(|e| format!("{label}: {e:?}"))?;
    let plain = EmitOpts {
        isa,
        claims: claims[0],
        ..EmitOpts::new(sm)
    };
    let (ir, threaded) = match native::emit_llvm(&checked, plain) {
        Ok(e) => (e.ir, e.pars.iter().all(|p| p.blocker.is_none())),
        Err(o) => return Ok(Diff::Outside(o)),
    };
    let mut builds = vec![(OptLevel::O0, ir)];
    if LANDING.is_none() {
        let located = EmitOpts {
            claims: claims[1],
            locations: Some(Locations {
                sources: sm,
                kind: LocKind::LineTables,
                opt: OptLevel::O2,
            }),
            ..plain
        };
        let located = (native::emit_llvm(&checked, located))
            .map_err(|o| format!("{label}: lowers without locations, not with: {o:?}"))?;
        builds.push((OptLevel::O2, located.ir));
    }

    // Each path as the checks below read it, kept as the walk goes: a path's choices and its
    // result's text can each run to megabytes, and one generated program's 1024 paths held
    // 13 GB kept whole (decision 4761). A kept path is its native coins, whether it frees the
    // whole heap, and its result's text, interned.
    let (mut shown, mut texts): (Vec<String>, HashMap<String, usize>) = Default::default();
    // Per kept path: the index of its text in `shown`, its coins, whether it frees the heap.
    let mut kept: Vec<(usize, Vec<bool>, bool)> = Vec::new();
    let (mut scheduled, mut default_kept, mut any_outcome) = (false, false, false);
    // The interpreter's `Cpu` answers the host's features, as the native runs below are told
    // to (`WEIR_CPU`), so both take one branch of a feature test (systems.md §18.4).
    let limits = cpu::host_limits();
    for (i, p) in Paths::new(&checked, limits, Events::Skip).enumerate() {
        if i == PAR_MAX_PATHS || (i == DIFF_MAX_PATHS && !scheduled) {
            break;
        }
        scheduled |= p.kinds.iter().any(|&k| scheduler_choice(k));
        let outcome = matches!(p.result, RunResult::Outcome { .. });
        let deadlocked = matches!(
            p.result,
            RunResult::Inconclusive {
                limit: Limit::Deadlock,
                ..
            }
        );
        // The walk's first path makes every choice `false`.
        default_kept |= i == 0 && (outcome || deadlocked);
        if !(outcome || deadlocked) || p.choices().any(|(b, k)| b && device_choice(k)) {
            continue;
        }
        any_outcome |= outcome;
        let text = format!("{}\n", sm.show(&p.result));
        let at = *texts.entry(text).or_insert_with_key(|t| {
            shown.push(t.clone());
            shown.len() - 1
        });
        let mut coins: Vec<bool> = (p.choices())
            .filter(|&(_, k)| !scheduler_choice(k) && !device_choice(k))
            .map(|(b, _)| b)
            .collect();
        while coins.last() == Some(&false) {
            coins.pop();
        }
        kept.push((at, coins, p.unfreed == 0));
    }
    drop(texts);
    if !any_outcome {
        return Ok(Diff::NoOutcome);
    }
    let default = (threaded && default_kept && !foreign).then(|| shown[kept[0].0].clone());
    // Each native run: its coins (the choices native makes), the outputs it may print (indices
    // into `shown`), and whether each of those paths frees the whole heap.
    let mut runs: Vec<(Vec<bool>, Vec<usize>, bool)> = Vec::new();
    for (at, coins, frees) in kept {
        match runs.iter_mut().find(|(c, ..)| *c == coins) {
            Some((_, wants, all_free)) => {
                wants.push(at);
                *all_free &= frees;
            }
            None => runs.push((coins, vec![at], frees)),
        }
    }
    if foreign {
        let all_free = runs.iter().all(|r| r.2);
        for r in &mut runs {
            r.2 = all_free;
        }
    }

    let dir = Scratch::new("native-diff");
    let (coins_file, allocs_file) = (dir.join("coins"), dir.join("allocs"));
    let mut counts: Vec<u64> = Vec::new();
    // Per run: root-heap blocks left at exit, and whether it ended without unwinding (a halt or
    // the machine's limit), which owes no destruction.
    let (mut live, mut halts): (Vec<i64>, Vec<bool>) = (Vec::new(), Vec::new());
    for (opt, ir) in &builds {
        let opt = *opt;
        let bin = dir.join(format!("bin_{opt:?}"));
        let opts = BuildOpts {
            opt,
            libs,
            target,
            ..BuildOpts::O0
        };
        native::compile_llvm(ir, &bin, opts)
            .map_err(|e| format!("{label} ({opt:?}): compile failed: {e:?}\nIR:\n{ir}"))?;
        for (i, (coins, wants, _)) in runs.iter().enumerate() {
            // The `--coins-file` contents; choices past the list answer `false`.
            let carg = CoinPath::of_coins(coins.clone()).to_string();
            std::fs::write(&coins_file, &carg).expect("write coins");
            let _ = std::fs::remove_file(&allocs_file);
            // One thread per `par`: coin paths and allocation counts stay comparable.
            let out = Command::new(&bin)
                .env("WEIR_DEVICE", "sim")
                .env("WEIR_CPU", cpu::host_names())
                .rt(&[
                    "--report",
                    "--sequential-par",
                    "--coins-file",
                    &coins_file.to_string_lossy(),
                    "--alloc-count-file",
                    &allocs_file.to_string_lossy(),
                ])
                .output_within(RUN_LIMIT)
                .map_err(|e| format!("{label} ({opt:?}): run failed: {e}"))?;
            let at = format!("{label} ({opt:?}, coins={carg})");
            let got = String::from_utf8_lossy(&out.stdout).into_owned();
            if out.status.code() != native::report_status(&got) {
                return Err(format!("{at}: exit status {}", out.status));
            }
            let member = (scheduled || foreign) && shown.contains(&got);
            if !(wants.iter().any(|&w| shown[w] == got) || member) {
                if scheduled && got.starts_with("outcome: inconclusive (deadlock)") {
                    return Err(format!(
                        "{at}: inconclusive-mismatch: the native run deadlocks"
                    ));
                }
                let want: Vec<usize> = if foreign {
                    (0..shown.len()).collect()
                } else {
                    wants.clone()
                };
                return Err(format!(
                    "{at}: mismatch\nwant{}:\n{}got:\n{got}",
                    if want.len() > 1 { " one of" } else { "" },
                    (want.iter())
                        .map(|&w| shown[w].as_str())
                        .collect::<String>()
                ));
            }
            if let Some(d) = default.as_ref().filter(|d| coins.is_empty() && **d != got) {
                return Err(format!(
                    "{at}: not the interpreter's default path\nwant:\n{d}got:\n{got}"
                ));
            }
            let text = std::fs::read_to_string(&allocs_file).unwrap_or_default();
            let (allocs, left) = (text.split_once(' '))
                .and_then(|(a, l)| Some((a.parse::<u64>().ok()?, l.trim().parse::<i64>().ok()?)))
                .ok_or_else(|| format!("{at}: no allocation count written"))?;
            if !opt.optimising() {
                counts.push(allocs);
                live.push(left);
                halts.push((got.lines()).any(|l| {
                    l.starts_with("outcome: halt") || l.starts_with("outcome: inconclusive")
                }));
            } else if counts[i] != allocs {
                return Err(format!(
                    "{label} (coins={carg}): allocation count differs by profile: -O0 {}, {} {allocs}",
                    counts[i],
                    opt.flag()
                ));
            } else if live[i] != left {
                return Err(format!(
                    "{label} (coins={carg}): root-heap blocks left differ by profile: -O0 {}, {} {left}",
                    live[i],
                    opt.flag()
                ));
            }
        }
    }
    // A run that does not halt, whose interpreted paths free the whole heap (no
    // `StepKind::Unfreed`), frees every root-heap block natively; a leak the language permits
    // (`forget`, an `alloc_raw` never freed, what `main` returns, an `Rc` cycle, a `Free`
    // clause that `discard`s its block) the interpreter leaves too. `UNFREED` pins the known
    // native bugs, and only while one of their runs misses a free.
    let missing: Vec<bool> = (live.iter().zip(&halts).zip(&runs))
        .map(|((&n, &h), r)| n != 0 && !h && r.2)
        .collect();
    match UNFREED.iter().find(|(l, _)| *l == label) {
        Some(_) if !missing.contains(&true) => {
            return Err(format!(
                "{label}: pinned in `UNFREED`, but no run misses a free the interpreter makes (left {live:?}): unpin it"
            ));
        }
        Some((_, want)) if live != *want => {
            return Err(format!(
                "{label}: root-heap blocks left {live:?}, want {want:?}"
            ));
        }
        Some(_) => {}
        None if missing.contains(&true) => {
            return Err(format!(
                "{label}: root-heap blocks left {live:?} (halted {halts:?}) where the interpreter frees the heap ({missing:?}): a missing free"
            ));
        }
        None => {}
    }
    let ir = builds.swap_remove(0).1;
    Ok(Diff::In(Inside { ir, counts }))
}

/// Programs whose runs miss a free the interpreter makes, each run's count of root-heap
/// blocks left pinned: known native bugs (decisions 4581, 4752). None is known.
const UNFREED: &[(&str, &[i64])] = &[];

/// Runs the differential on `src`, which must be inside the slice.
fn in_slice(label: &str, src: &str) -> Inside {
    inside(label, &analysis(src))
}

/// Runs the differential on `an`, which must be inside the slice.
fn inside(label: &str, an: &weir::Analysis) -> Inside {
    inside_at(label, an, Target::HOST)
}

/// Runs the differential on `an`, built for `target`, which must be inside the slice.
fn inside_at(label: &str, an: &weir::Analysis, target: Target) -> Inside {
    match differential_linked(label, an, &[], target, [ClaimMode::Stated; 2]) {
        Ok(Diff::In(inside)) => inside,
        Ok(d) => panic!("{label}: not inside the slice: {d:?}"),
        Err(e) => panic!("{e}"),
    }
}

/// `in_slice` over `(label, src)` cases on every core.
fn all_in_slice(cases: &[(&str, &str)]) -> Vec<Inside> {
    common::par_map(cases, |&(label, src)| in_slice(label, src))
}

/// Whether `idx`'s `main` names a foreign effect, which the native root supplies its `link`
/// handler and the interpreter's root its model (W-Root clause 6).
fn names_foreign(idx: &weir::check::Index<'_>) -> bool {
    (idx.fn_decl("main")).is_some_and(|m| {
        (m.caps.iter()).any(|c| idx.foreign_handler(&c.effect, Foreign::Link).is_some())
    })
}

/// The differential of the program in file `path` (`.w` or `.weir`), whose `main` names a
/// foreign effect, built with `libs` linked beside libc and libm (`sqlite3` for a binding of
/// SQLite): inside the slice, each native run printing some explored path's output
/// (`differential_linked`).
fn foreign_differential(path: &Path, libs: &[&str]) -> Inside {
    let label = path.display().to_string();
    let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {label}: {e}"));
    let an = file_analysis(path, &src);
    let idx = (an.accepted()).unwrap_or_else(|| panic!("{label}: rejected"));
    assert!(
        names_foreign(&idx),
        "{label}: `main` names no foreign effect"
    );
    let libs: Vec<String> = libs.iter().map(|l| l.to_string()).collect();
    match differential_linked(&label, &an, &libs, Target::HOST, [ClaimMode::Stated; 2]) {
        Ok(Diff::In(inside)) => inside,
        Ok(d) => panic!("{label}: not inside the slice: {d:?}"),
        Err(e) => panic!("{e}"),
    }
}

/// Corpus accept cases whose runtime allocation counts are a stated property: an arena `Rc`'s
/// cell is bump-allocated in the arena's one chunk (`A-rc-arena`); the frames of a recursion
/// on an S-edge cycle through a pool's `alloc` are frame chunks, nodes of the pool whose storage
/// the arena behind the pools serves in three chunks (`A-framealloc-pool-backing`; decisions
/// 1781, 5480), taken at each call though its clause runs in place, so nothing suspends
/// natively (decision 11020).
const ALLOC_COUNTS: &[(&str, &[u64])] =
    &[("A-rc-arena", &[1]), ("A-framealloc-pool-backing", &[3])];

/// Every corpus accept case is inside the native slice: it builds, and each run matches the
/// interpreter at -O0 and -O2 with equal allocation counts, reaching no false claim
/// (`claims_differential`); and some case tests a claim.
#[test]
fn corpus_accept_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = covered(common::case_files(root, "tests/corpus/accept"));
    // Each case's failure, not its `Diff`: an inside case's `Inside` holds its IR.
    let results: Vec<Result<bool, String>> = common::par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy();
        let src = std::fs::read_to_string(path).expect("read case");
        let stem = path.file_stem().unwrap().to_string_lossy().into_owned();
        match claims_differential(&name, &weir::Analysis::new(&name, &src))? {
            Diff::In(inside) => match ALLOC_COUNTS.iter().find(|(n, _)| *n == stem) {
                Some((_, want)) if inside.counts != *want => Err(format!(
                    "{stem}: allocation counts {:?}, want {want:?}",
                    inside.counts
                )),
                _ => Ok(tests_a_claim(&inside)),
            },
            Diff::Outside(o) => Err(format!("{stem}: outside the native slice: {o:?}")),
            d @ (Diff::Rejected | Diff::NoOutcome) => Err(format!("{stem}: {d:?}")),
        }
    });
    assert!(
        results.iter().any(|r| *r != Ok(false)),
        "no case tests a claim"
    );
    let failures: Vec<String> = results.into_iter().filter_map(Result::err).collect();

    if !failures.is_empty() {
        panic!(
            "{} corpus failures:\n{}",
            failures.len(),
            failures.join("\n---\n")
        );
    }
}

/// Every surface accept case with a `main` runs natively as `weir run` runs it: built at -O0 and
/// -O2, each run matching an explored path (a foreign effect's program by outcome membership,
/// `differential_linked`) with equal allocation counts. tests/native/contract.rs only lowers
/// them; this run met A-foreign-mock's binary closing its own standard output.
#[test]
fn surface_accept_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = covered(common::case_files_ext(root, "tests/surface/accept", "weir"));
    let failures: Vec<String> = common::par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).expect("read case");
        let an = file_analysis(path, &src);
        if (an.accepted()).is_some_and(|c| c.fn_decl("main").is_none()) {
            return None;
        }
        match differential(&name, &an) {
            Ok(Diff::In(_)) => None,
            Ok(Diff::Outside(o)) => Some(format!("{name}: outside the native slice: {o:?}")),
            Ok(d @ (Diff::Rejected | Diff::NoOutcome)) => Some(format!("{name}: {d:?}")),
            Err(e) => Some(e),
        }
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(
        failures.is_empty(),
        "{} surface failures:\n{}",
        failures.len(),
        failures.join("\n---\n")
    );
}

/// Decision 10365: corpus accept cases that pin native lowering lines no faster test reached,
/// each inside the slice and matching the interpreter: a callback a `Spawn` clause hands to
/// `task` is specialised to its literal, which may suspend (`LowerCtx::closure_info`;
/// A-par-clause-strict-cancel); a finished task's frame goes back through its backing
/// (`emit_task_free`, `free_task_frame`; A-framealloc-task-counted); a place an owner is moved
/// out of is emptied only when its type holds one (`lower_expr_here`: a `finally` moving its
/// arena field out to a callee, freed twice unemptied; A-migrate-state-owner-finally-moved-out);
/// a type whose destruction runs nothing is not destroyed (`needs_destroy_call`; A-pool-mutex).
#[test]
fn moved_lowering_lines_pinned_by_corpus_cases() {
    accept_cases_in_slice(&[
        "A-par-clause-strict-cancel",
        "A-framealloc-task-counted",
        "A-migrate-state-owner-finally-moved-out",
        "A-pool-mutex",
    ]);
}

/// How `main`'s value prints when native code shows it by its type (`shown_as`): a struct and a
/// boxed struct as `P { .. }`, an enum by its value, `A(..)`. Each inside the slice and printed
/// as the interpreter prints it. An array of enums is outside it: its elements would print as
/// `E { .. }`, where the interpreter prints `A(..)`.
#[test]
fn main_values_print_by_their_type_as_the_interpreter_does() {
    accept_cases_in_slice(&["A-main-returns-heap-box", "A-mut-gate-exit-code-struct"]);
    all_in_slice(&[
        (
            "main-struct",
            "struct P: forget { x: Int }\nfn main() -> P { P { x: 3 } }",
        ),
        (
            "main-enum",
            "enum E: forget { A(Int), B }\nfn main() -> E { A(3) }",
        ),
    ]);
    let src =
        "enum E: forget copy { A(Int), B }\nfn main() -> Array[2] E { array_repeat(A(3), 2usize) }";
    let d = differential("main-enum-array", &analysis(src));
    assert!(
        matches!(d, Ok(Diff::Outside(_))),
        "an array of enums printed natively: {d:?}"
    );
}

/// A region owner held in a homed struct's field as a built-in's operand (`gen_new((*c).nodes,
/// …)`, `owner_operand`'s field arm, the region its holder's home names) and the field it is the
/// home owner of (`note_held_owner_fields`): native runs agree with the interpreter. Only these
/// corpus cases reach them, and the corpus differential is not in the mutation pass.
#[test]
fn owner_fields_as_operands_run_as_interpreted() {
    accept_cases_in_slice(&["A-pool-struct-field", "A-mutex-home-written"]);
}

/// A nested canonical handler whose row's `Free` is the clause's `Alloc` (`canon_instance`
/// takes a user handler for the row's `Free` only when it serves `Free`, else the row's other
/// user instance stood in and the box was never freed), and a `slot_park` in a `finally` of a
/// program with groups (`lower_slot_builtin`: only a clause's park readies a task of a cancelled
/// group at once, a `finally`'s parks it plainly, where `weir run` traces `woke` and not
/// `ready`): native runs agree with the interpreter. Only these corpus cases reach them.
#[test]
fn canon_free_and_finally_park_run_as_interpreted() {
    accept_cases_in_slice(&[
        "A-canon-nested-alloc-free",
        "A-group-cancel-park-nested-handlers",
    ]);
}

/// An arena's `alloc` of no bytes answers the zero block's address with no bump
/// (`emit_zero_block`): left unstored, the block is whatever the slot held and the case's
/// alignment offsets read 3838 at -O0 and 7 at -O2, not 4183. Only this corpus case reaches it,
/// and the corpus differential is not in the mutation pass (decision 15307).
#[test]
fn arena_zero_block_runs_as_interpreted() {
    accept_cases_in_slice(&["A-arena-zero-block"]);
}

/// Corpus accept cases `names`, each inside the slice and matching the interpreter.
fn accept_cases_in_slice(names: &[&str]) {
    let cases: Vec<(&str, String)> = (names.iter())
        .map(|n| {
            let path =
                Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/corpus/accept/{n}.w"));
            (*n, std::fs::read_to_string(&path).expect("read case"))
        })
        .collect();
    let cases: Vec<(&str, &str)> = (cases.iter()).map(|(n, s)| (*n, s.as_str())).collect();
    all_in_slice(&cases);
}

/// Decision 10385: the unit builders' inlining (`UnitEnv::inline`, src/native/lower.rs): a
/// closure literal's function, drop glue, a `finally` and a `tail` clause are `alwaysinline`; a
/// plain function and a clause that is neither `tail` nor a prelude `terminal` are not. Only the
/// emitted IR shows it, which no differential reads.
#[test]
fn unit_builders_inline_what_they_should() {
    let ir_of = |rel: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        let src = std::fs::read_to_string(&path).expect("read example");
        let an = file_analysis(&path, &src);
        native::emit_llvm(&typed(&an), EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir
    };
    let echo = ir_of("examples/echo.weir");
    let bounds = ir_of("examples/bounds.weir");
    for (ir, unit, inline) in [
        (&bounds, "clos_fn.", true),
        (&echo, "drop_Buf__std__buf_u8_.", true),
        (&echo, "finally_Blocking__std__net.", true),
        (&echo, "cl_Blocking__std__net_listen_errno.", true),
        (&echo, "cl_Display__std__string__u16_fmt.", true),
        (&echo, "cl_Blocking__std__net_park.", false),
        (&echo, "fn_port_arg.", false),
    ] {
        let defines: Vec<&str> = (ir.lines())
            .filter(|l| l.starts_with("define") && l.contains(&format!("@w.{unit}")))
            .collect();
        assert!(!defines.is_empty(), "no `@w.{unit}` defined");
        for l in defines {
            assert_eq!(l.ends_with(" alwaysinline {"), inline, "{l}");
        }
    }
}

/// Decision 10385: corpus accept cases that pin the lines of native lowering this tranche
/// rewrote, each inside the slice and matching the interpreter: a closure literal's function
/// takes its maker's type substitution (`UnitEnv::ty_subst` in `build_closure_fn`;
/// A-canon-callee-pool-closure) and region substitution (`UnitEnv::reg_subst`;
/// A-glue-body-lexical-free); a function's frames come from its `Alloc` capability
/// (`UnitEnv::frame_cap` in `instantiate_clause_spec`; A-cancel-cleanup-read-before); a
/// `bytes_storage` of an unsized `&Slice u8` is the view's address (`lower_bytes_storage`;
/// A-bytes-storage-named-borrow).
#[test]
fn unit_env_lines_pinned_by_corpus_cases() {
    accept_cases_in_slice(&[
        "A-canon-callee-pool-closure",
        "A-glue-body-lexical-free",
        "A-cancel-cleanup-read-before",
        "A-bytes-storage-named-borrow",
    ]);
}

/// Surface literal widening over binary operators (decision 445): both opt levels match the interpreter.
#[test]
fn literal_widen_binary_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/surface/accept/A-literal-widen-binary.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside("A-literal-widen-binary.weir", &file_analysis(&path, &src));
}

/// Shift amounts of another unsigned width than the shifted value, wider, as wide and narrower,
/// at the width boundary (decision 9422): both opt levels match the interpreter, so an amount
/// past the width traps natively too, a wide one whose low bits are in range included.
#[test]
fn shift_amounts_of_other_widths_differential() {
    in_slice("shift_amounts.w", include_str!("native/shift_amounts.w"));
}

/// A page-aligned value in one case of a `match`, by reference, by value and returned
/// (`mir.rs` `PAGE_ALIGN`): both opt levels match the interpreter, where LLVM jumped past the
/// prologue it had sunk into that case, and no `alloca` or `byval` states a page's alignment.
#[test]
fn page_aligned_storage_in_a_case_differential() {
    let ir = in_slice("page_match.w", include_str!("native/page_match.w")).ir;
    let stated =
        |l: &&str| (l.contains(" = alloca ") || l.contains("byval(")) && l.contains("align 4096");
    assert_eq!(ir.lines().find(stated), None);
}

/// `prefetch` and `prefetch_write` (decision 9423): one `llvm.prefetch` each, declared once,
/// whose second operand is 0 for a read and 1 for a write, in A-prefetch's statement order.
#[test]
fn prefetch_hints_name_read_or_write() {
    let ir = in_slice("A-prefetch.w", include_str!("corpus/accept/A-prefetch.w")).ir;
    let decl = "declare void @llvm.prefetch.p0(ptr, i32, i32, i32)";
    assert_eq!(ir.matches(decl).count(), 1, "{ir}");
    let rw: Vec<&str> = (ir.lines())
        .filter_map(|l| l.strip_prefix("  call void @llvm.prefetch.p0("))
        .map(|args| args.split(", ").nth(1).unwrap_or(args))
        .collect();
    assert_eq!(rw, ["i32 0", "i32 1", "i32 0", "i32 0", "i32 1"], "{ir}");
}

/// `size_of<T>()` and `align_of<T>()` read in a `const` are computed at check time, by the
/// interpreter over `Index::layout`; read in a body, native code makes each an immediate of its
/// own layout (`mir::Layouts`). Over scalars, structs with padding, `align(N)` structs, enums
/// and nested arrays, and through a generic function's instance, `main` counts the values that
/// disagree, natively as interpreted: so a verdict reading `size_of` through a `const` reads
/// the layout native code emits (Invariant 6, decision 9610).
#[test]
fn size_of_at_check_time_is_the_native_layout() {
    const TYPES: &[&str] = &[
        "u8",
        "u16",
        "u32",
        "u64",
        "i8",
        "i64",
        "usize",
        "Int",
        "Bool",
        "char",
        "f32",
        "f64",
        "Unit",
        "Str",
        "W",
        "P",
        "H",
        "E",
        "F",
        "Array[3] W",
        "Array[2] Array[3] u16",
        "Array[4] P",
        "Option<u8>",
        "Option<W>",
    ];
    let mut src = String::from(
        "struct W: forget copy { a: u8, b: u64, c: u16 }\n\
         struct P: forget copy align(64) { a: u8 }\n\
         struct H: forget copy { t: u8, p: P, w: Array[3] u16 }\n\
         enum E: forget copy { A(W), B(u8, P), C }\n\
         enum F: forget copy align(32) { X(u8), Y }\n\
         fn size<T>() -> usize { size_of<T>() }\n",
    );
    let mut body = String::from("fn main() -> usize {\n    let bad = 0usize;\n");
    for (i, t) in TYPES.iter().enumerate() {
        src += &format!("const S{i}: usize = size_of<{t}>();\n");
        src += &format!("const A{i}: usize = align_of<{t}>();\n");
        for (k, read) in [
            format!("S{i} == size_of<{t}>()"),
            format!("S{i} == size<{t}>()"),
            format!("A{i} == align_of<{t}>()"),
        ]
        .iter()
        .enumerate()
        {
            body += &format!("    let c{i}_{k} = if {read} {{ 0usize }} else {{ 1usize }};\n");
            body += &format!("    let bad = bad +% c{i}_{k};\n");
        }
    }
    src += &body;
    src += "    bad\n}\n";
    // The interpreter's `bad` is 0 (both reads are `Index::layout`), so native code's must be.
    inside("size_of_at_check_time", &analysis(&src));
}

/// The enum layouts `A-enum-layout.weir` states by `size_of` (decisions 12000–12002: tags of
/// one, two and no bytes, null niches, `align(N)`) and the values it builds and matches back
/// through them, natively as interpreted at both opt levels: a payload offset native code alone
/// got wrong reads the wrong bytes here.
#[test]
fn enum_layout_case_differential() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept/A-enum-layout.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside("A-enum-layout.weir", &file_analysis(&path, &src));
}

/// A by-value `match` that takes a struct or tuple apart and rebuilds a variant an earlier arm
/// tested (decision 5411) matches the interpreter at both opt levels, drops included.
#[test]
fn match_rebuild_under_struct_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/surface/accept/A-match-rebuild-under-struct.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside(
        "A-match-rebuild-under-struct.weir",
        &file_analysis(&path, &src),
    );
}

/// The wrapping, saturating, bitwise and shift compound assignments (decision 8410) on a local,
/// a field, an array element and through `&mut` match the interpreter at both opt levels.
#[test]
fn compound_assign_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-assign-compound-wrap-sat.weir",
        "A-assign-compound-bitwise.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// A `let` that shadows a local still in scope (decision 5960): each value is dropped at its
/// own scope's end, an exit or an abort, the newer first, at both opt levels as interpreted.
#[test]
fn shadow_drops_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = ["A-shadow-drops.weir", "A-shadow-drops-abort.weir"];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// A place through an index lowered for its use (decision 12615): `&mut self` methods on a field
/// of an element, through two index steps, a tuple field and a `Box`, and an element receiver
/// borrowed as the method its type picks takes it, at both opt levels as interpreted.
#[test]
fn index_place_use_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-index-field-mut-receiver.weir",
        "A-index-field-mut-receiver-self.weir",
        "A-index-elem-receiver-by-type.weir",
        "A-index-deref-field-mut.weir",
        "A-index-range-receiver.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// Slice patterns (round r12553): length tests, proved element and range reads, `&mut` element
/// binders borrowed in their arm, and byte-string literals among slice patterns match the
/// interpreter at both opt levels.
#[test]
fn slice_pattern_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = ["A-slice-patterns.weir", "A-slice-pattern-byte-strings.weir"];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// A literal of a homed type none of whose field values fixes its home (`Token { tok: Eof }`,
/// an enum payload `One(Eof)`, a `None` field) is in the ambient region, as the checker types
/// it: its glue, at a scope's end and on the unwind path past a call, frees through the row's
/// `Alloc` at both opt levels as interpreted (`tests/native/homed_literal_drop.weir`;
/// selfhost's `Parser::take` was refused, `no Free capability for drop of Buf`).
#[test]
fn homed_literal_drop_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/homed_literal_drop.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside("homed_literal_drop.weir", &file_analysis(&path, &src));
}

/// Canonical instances nest as deep as the checker resolved them (decision 15351): the impl
/// counter of `tests/native/canon_counter_deep.weir` nests 200, one canonical handler's clause
/// instance in another's per step, past `INSTANCE_DEPTH`, on `weir`'s own stack.
#[test]
fn canon_counter_deep_differential() {
    common::on_big_stack(|| {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/canon_counter_deep.weir");
        let src = std::fs::read_to_string(&path).expect("read case");
        inside("canon_counter_deep.weir", &file_analysis(&path, &src));
    });
}

/// `ptr_offset` is Rust's `wrapping_add` natively too (decision 15355): a `getelementptr`
/// without `inbounds`, so a null pointer stepped is not null and one stepped back is, and a
/// step out of a block and back reads it (`tests/native/ptr_offset_wraps.weir`; `inbounds`
/// made both poison, so a safe `ptr_is_null` of a stepped null branched on poison).
#[test]
fn ptr_offset_wraps_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/ptr_offset_wraps.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside("ptr_offset_wraps.weir", &file_analysis(&path, &src));
}

/// Values that own boxes and `Buf`s, dropped where an assignment overwrites a place that holds
/// one and where a `with` ends a handler's state, by its value, an abort across it and a
/// `return` out of its `finally` (surface.md §9.4, §9.9): every block is freed once, natively as
/// interpreted (the differential compares each run's live blocks), and the counts are stated.
#[test]
fn overwrites_and_handler_state_free_what_they_drop() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/overwrite_state_balance.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    let an = file_analysis(&path, &src);
    let inside = inside("overwrite_state_balance.weir", &an);
    let bin = Bin::compile(&inside.ir, BuildOpts::O0);
    let dir = Scratch::new("overwrite-balance");
    let file = dir.join("allocs");
    let count = ["--report", "--alloc-count-file", &file.to_string_lossy()];
    let out = (bin.command(Device::Sim, None).rt(&count))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: value 47\ntrace: \n"
    );
    let text = std::fs::read_to_string(&file).expect("allocation count written");
    let (made, live) = text.trim().split_once(' ').expect("two counts");
    assert_eq!((made, live), ("51", "0"), "allocations, live blocks");
}

/// Owning iteration under a user `Alloc` handler (`tests/native/alloc_handler_owning_iter.weir`):
/// the canonical `Iterator` of a `Buf`'s, a `HashMap`'s and a `Deque`'s owning iterator, bare,
/// through `filter`, `map`, `fold` and `extend`, dropped partly consumed and left by `break`,
/// takes the handler as its row's `Free` (`Alloc : Free`) under a tracing, an aborting and a
/// `resize`-declining handler. Lowering found that `Free` only in the root's or an arena's
/// `Alloc` and refused the program, "`canon …` without `Free`" (docs/research/selfhost.md
/// gap 34).
#[test]
fn alloc_handler_owning_iter_differential() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/alloc_handler_owning_iter.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    let inside = inside(
        "alloc_handler_owning_iter.weir",
        &file_analysis(&path, &src),
    );
    let out = Bin::compile(&inside.ir, BuildOpts::O0).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert!(
        got.starts_with("outcome: value 1891007579\n"),
        "as `weir run`: {got}"
    );
}

/// Derived impls (comptime C2, systems.md §12.8, §12.13): `canon` installations as static
/// frames, unrolled field and variant loops, reflected fields and names (as the program wrote
/// them, a module's and a shared variant's included: decision 8970), by-borrow variant
/// `match`es, an abort's destroyed prefix, reflected literals and `comptime match` written
/// in the surface match the interpreter at both opt levels.
#[test]
fn derive_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-derive-eq-tree.weir",
        "A-derive-format-names.weir",
        "A-derive-decode-prefix.weir",
        "A-derive-decode-enum.weir",
        "A-derive-decode-enum-prefix.weir",
        "A-derive-parse-exit-prefix.weir",
        "A-derive-clone-enum.weir",
        "A-derive-default-struct.weir",
        "A-reflect-names-written.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// By-value closures (decision 4078): a literal at an `F: Fn(…)` bound, a struct of copied,
/// `&` or `&mut` captures with a canonical `FnK` impl, held by an adapter or returned in one,
/// matches the interpreter at both opt levels, as does a literal at an `Option`/`Result`
/// combinator's callback parameter performing the caller's capabilities (decision 5010), and a
/// literal allocating or destroying an owned item through its row's `Alloc` or `Free`.
#[test]
fn closure_trait_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-closure-fn-bound-copy-capture.weir",
        "A-closure-fn-bound-borrow-capture.weir",
        "A-closure-fnmut-capture.weir",
        "A-closure-holder-returned.weir",
        "A-option-map-trapping-callback.weir",
        "A-result-map-err-logs.weir",
        "A-iter-closure-allocates.weir",
        "A-iter-map-closure-drops-item.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// `?` and `return` in a closure literal leave the closure whatever it is passed as (decision
/// 12635): at an `Fn` bound, as a `fn` callback, boxed, `let`-bound, stored by `map`, as
/// `try_fold`'s step, and through a `linear` value's `on_abort` at the exit, each dropping what
/// the body owns there, natively as in the interpreter at both opt levels; and from inside a
/// `with` block in a clause or in `drop` glue, whose body's exit slot is passed where the body
/// takes it (decision 12639).
#[test]
fn closure_exit_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-closure-exit-fn-bound.weir",
        "A-closure-exit-kinds.weir",
        "A-closure-exit-try-fold.weir",
        "A-closure-exit-linear-abort.weir",
        "A-closure-exit-with-body.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// `std::iter` (decisions 4088, 4098): L3's acceptance chain `map`/`filter`/`sum` over a range,
/// the provided adapters and consumers, a `where` on an associated type, and container
/// iterators match the interpreter at both opt levels.
#[test]
fn iterator_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-iter-chain-sum.weir",
        "A-iter-adapters.weir",
        "A-iter-consumers.weir",
        "A-where-assoc-bound.weir",
        "A-iter-map-deque.weir",
        "A-arith-proved-literal-right.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// Mutable iteration (research/lending-iteration.md): `iter_mut()`'s lending cursor over a
/// `Buf`, a slice and an array, the counted `for x in &d` / `&mut d` over an indexable `Deque`
/// with its `for_each_mut`, and the `Deque` and `HashMap` cursors with `for (k, v) in &mut m`
/// match the interpreter at both opt levels.
#[test]
fn iter_mut_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-surface-iter-mut.weir",
        "A-surface-for-indexable.weir",
        "A-surface-iter-mut-cursors.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// `lines`' `Iterator` and `std::lend`'s `iter_mut()` cursor (decisions 5360–5362) under `map`,
/// `filter`, `take` and `for_each`, alone and chained, match the interpreter at both opt levels.
#[test]
fn lend_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-lines-iter-adapters.weir",
        "A-lend-iter-mut-adapters.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// `std::char` and `std::str` (decisions 4975–4977): `char`'s methods, the ASCII family, UTF-8
/// encoding, `char`'s `std::cmp` impls and `Str::chars` decoding every width match the
/// interpreter at both opt levels.
#[test]
fn char_std_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-char-std-methods-unimported.weir",
        "A-char-ascii-predicates.weir",
        "A-char-encode-utf8.weir",
        "A-char-cmp-impls.weir",
        "A-str-chars.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// Match guards, range patterns and `x @ p` (decisions 5170–5174): a false guard falling
/// through, a guard's borrows of a payload with drop glue and of a linear one, a whole value
/// rebuilt for a guard, interval tests, a `u8`, an `i8` and every `char` covered by ranges, a
/// search over more than 32 intervals, open ranges, and indexes a guard or a range proved
/// match the interpreter at both opt levels.
#[test]
fn match_pattern_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/accept");
    let names = [
        "A-match-guard.weir",
        "A-match-range.weir",
        "A-match-range-open.weir",
        "A-match-guard-facts.weir",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
}

/// Field and variant loops natively (systems.md §12.8): `continue` and `break` in an unrolled
/// copy, `v.name`/`f.name`/`f.index`/`type_name<f>()` as constants, a struct's one variant,
/// an unequal derived `Eq` whose `return` crosses an ordinary `with` body, nested `canon`
/// instances (`Box` of the derived type).
#[test]
fn field_loop_differential() {
    all_in_slice(&[
        (
            "field-loop-names",
            r#"
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
enum Shape: forget copy { Dot, Pair(Int, Bool), Tri(Int, Int, Int) }
struct S: forget copy { a: Int, b: Bool, c: Int }
fn names<T: reflect>[o: Out](x: &T) -> Unit {
    o.put(type_name<T>());
    comptime for v in variants<T>() {
        match &*x {
            [v](p) => {
                o.put(v.name);
                comptime for f in v.fields() {
                    if f.index == 1usize { continue } else { () };
                    o.put(f.name);
                    o.put(type_name<f>());
                    if f.index == 2usize { break } else { () };
                };
            },
            _ => o.put("not"),
        }
    }
}
fn main() -> Unit {
    let a = Tri(1, 2, 3);
    let b = Pair(4, true);
    let s = S { a: 1, b: false, c: 2 };
    with o = Print {
        names<Shape>[o](&a);
        names<Shape>[o](&b);
        names<S>[o](&s);
        let d = Dot(); names<Shape>[o](&d)
    }
}
"#,
        ),
        (
            "field-loop-eq",
            r#"
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBool for Eq<Bool> { tail eq(__self: &Bool, o: &Bool) { if *__self { *o } else { if *o { false } else { true } } } }
canon Eq<Bool> = EqBool;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](a) => match &*o {
                    [v](b) => {
                        comptime for f in v.fields() {
                            let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                            if same { () } else {
                                with p = Print { p.put(v.name); p.put(f.name); return false }
                            }
                        };
                        return true
                    },
                    _ => return false,
                },
                _ => (),
            }
        };
        false
    }
}
enum Tree: destruct { Leaf(Int), Node(Box[home] Tree, Box[home] Tree), Pair(Bool, Int) }
canon Eq<Tree> = DeriveEq<Tree>;
struct Six: forget copy { a: Int, b: Int, c: Bool, d: Int, e: Bool, f: Int }
canon Eq<Six> = DeriveEq<Six>;
fn b2s(b: Bool) -> Str { if b { "t" } else { "f" } }
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 3));
    let u = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 4));
    let w = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 3));
    let x = new[al] Leaf(1);
    let s1 = Six { a: 1, b: 2, c: true, d: 4, e: false, f: 6 };
    let s2 = Six { a: 1, b: 2, c: true, d: 4, e: true, f: 6 };
    let r1 = with h = canon Eq<Tree> { h.eq(&*t, &*u) };
    let r2 = with h = canon Eq<Tree> { h.eq(&*t, &*w) };
    let r3 = with h = canon Eq<Tree> { h.eq(&*t, &*x) };
    let r4 = with h = canon Eq<Six> { h.eq(&s1, &s2) };
    let r5 = with h = canon Eq<Six> { h.eq(&s1, &s1) };
    event(b2s(r1)); event(b2s(r2)); event(b2s(r3)); event(b2s(r4)); event(b2s(r5));
    destroy t;
    destroy u;
    destroy w;
    destroy x;
    r2
}
"#,
        ),
    ]);
}

/// Decision 10327: where native code registers and runs glue by the capability's static
/// identity, which only `corpus_accept_differential` (too slow for the mutation pass) ran: a heap
/// `Rc` cell, which no arena registers; an arena cell whose glue a tracked release runs before
/// its last handle drops; a box whose user `Free` reaches an arena's; an arena-homed `Buf` freed
/// by its owner's glue; and an `Rc` made in a region-generic function through a user `Alloc`
/// handler whose second capability is the tracked arena's, so its registration follows the
/// handler's frame to that field (`backing_path`).
#[test]
fn glue_by_static_identity_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/accept");
    let names = [
        "A-rc-heap-payload-glue.w",
        "A-rc-release-glue-ran-handle.w",
        "A-glue-arena-box-user-free.w",
        "A-buf-arena-owner-free.w",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
    in_slice(
        "rc-through-arena-backed-handler",
        r#"
struct B: destruct { x: Int } drop { event("b") }
effect Note { tail op note() -> Unit; }
handler Quiet for Note { tail note() {} }
handler MyAlloc[nt: Note, up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { nt.note(); up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn mk<s: region>[al: Alloc[s]]() -> Rc[s] B { rc[al](B { x: 1 }) }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let n = with q = Quiet {
        with t { with m = MyAlloc[q, t.alloc] { let c = mk[m](); event("made"); let x = c.x; destroy c; x } }
    };
    event("end");
    destroy t;
    n
}
"#,
    );
}

/// Decision 10329: `main` returning a counted handle prints its tag natively as the interpreter
/// does (`value <rc>`, `value <arc>`, `shown_as`); without the `Arc` arm the native slice
/// refused the program (exit 2).
#[test]
fn main_returning_a_handle_differential() {
    for (label, src) in [
        (
            "main-rc",
            "fn main[al: Alloc]() -> Rc[heap] Int { rc[al](7) }\n",
        ),
        (
            "main-arc",
            "fn main[al: Alloc]() -> Arc[heap] Int { arc[al](7) }\n",
        ),
    ] {
        in_slice(label, src);
    }
}

/// Building reflected values natively (systems.md §12.13.2, decision 823): the B1 corpus
/// cases (derived `Decode` of an enum with and without its abort's destroyed prefix, the exit
/// prefix of a derived `Parse`, `Clone` through `comptime match`, an empty enum, linear
/// fields, a struct literal, a built-in's `Option`), and a struct literal whose third field
/// leaves it by a `break` and by a `return` across a `with` body, each destroying the two
/// fields evaluated, match the interpreter at both opt levels.
#[test]
fn reflected_literal_differential() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/accept");
    let names = [
        "A-derive-decode-enum.w",
        "A-derive-decode-enum-prefix.w",
        "A-derive-parse-exit-prefix.w",
        "A-derive-clone-enum.w",
        "A-derive-decode-empty-enum.w",
        "A-reflect-lit-linear-tail.w",
        "A-derive-default-struct.w",
        "A-reflect-match-builtin-option.w",
    ];
    common::par_map(&names, |name| {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    });
    all_in_slice(&[(
        "reflect-lit-exits",
        r#"
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
struct Res: destruct { n: Int } drop { event("drop") }
struct P: destruct { a: Res, b: Res, c: Int }
effect Mk<Self_> { tail op mk(n: Int) -> Self_; }
handler MkRes for Mk<Res> { tail mk(n: Int) { Res { n: n } } }
canon Mk<Res> = MkRes;
handler MkInt for Mk<Int> { tail mk(n: Int) { n } }
canon Mk<Int> = MkInt;
fn by_break<T: reflect struct(Mk)>(n: Int) -> Option<T> {
    loop {
        break Some<T>(T {
            [f]: {
                if f.index == 2usize { if n == 0 { break None<T> } else { () } } else { () };
                with h = canon Mk<f> { h.mk(n) }
            }
        })
    }
}
fn by_return<T: reflect struct(Mk)>(n: Int) -> Option<T> {
    Some<T>(T {
        [f]: with o = Print {
            if f.index == 2usize { if n == 0 { o.put("ret"); return None<T> } else { () } } else { () };
            with h = canon Mk<f> { h.mk(n) }
        }
    })
}
fn take(x: Option<P>) -> Int {
    match x { Some(p) => { let k = p.c; destroy p; k }, None => 100 }
}
fn main() -> Int {
    let a = take(by_break<P>(3));
    let b = take(by_break<P>(0));
    let c = take(by_return<P>(4));
    let d = take(by_return<P>(0));
    a +% b +% c +% d
}
"#,
    )]);
}

/// `panic_detail` at the root (decision 4885): the runtime copies the detail's first 4096 bytes as
/// trace text, a NUL and an invalid byte each U+FFFD, and ends the halt in `…` past them, as the
/// interpreter does; a 4096-byte detail is whole.
#[test]
fn panic_detail_bound_differential() {
    for n in [4096, 4097] {
        let src = format!(
            "fn main[p: Panic]() -> Int {{\n    let b = array_repeat(0u8, {n});\n    \
             byte_set(array_view_mut(&mut b), 1usize, 255u8);\n    byte_set(array_view_mut(&mut b), 2usize, 97u8);\n    \
             panic_detail[p](\"m\", array_view(&b))\n}}\n"
        );
        in_slice(&format!("panic-detail-{n}"), &src);
    }
}

/// A 1 MiB byte array inside a struct is built, passed by value and returned by value (decision
/// 395): both opt levels compile it, match the interpreter and allocate the same.
#[test]
fn bytes_at_max_by_value_differential() {
    let src = r#"
struct Holder: forget { tag: Int, buf: Array[1048576] u8 }
fn make(t: Int) -> Holder { Holder { tag: t, buf: array_repeat(0u8, 1048576) } }
fn take(h: Holder) -> Int { h.tag }
fn main() -> Int {
    let h = make(7);
    let n = bytes_len(array_view(&h.buf));
    let t = take(h);
    if n == 1048576usize { t +% 1 } else { t }
}
"#;
    in_slice("bytes-at-max-by-value", src);
}

/// An `Array[n] u8` is `copy` (decision 4865): one local used by value as an argument twice, a
/// struct field, a result, out of a box twice and out of a pool node, and read before a later
/// operand writes it, leaves every copy its own bytes; the box is freed once.
#[test]
fn bytes_copy_by_value_differential() {
    let src = r#"
struct K: forget copy { tag: u8, key: Array[4] u8 }
struct N: forget { b: Array[4] u8 }
fn first(a: Array[4] u8) -> Int { from<u8, Int>(byte_at(array_view(&a), 0usize)) }
fn mk(v: u8) -> Array[4] u8 { let b: Array[4] u8 = array_repeat(0u8, 4); byte_set(array_view_mut(&mut b), 0usize, v); b }
fn pick(c: Bool, a: Array[4] u8, b: Array[4] u8) -> Array[4] u8 { if c { a } else { b } }
fn poke(b: &mut Array[4] u8) -> Unit { byte_set(array_view_mut(b), 0usize, 9u8) }
fn both(a: Array[4] u8, u: Unit) -> Int { first(a) }
fn main[al: Alloc, pa: Panic]() -> Int {
    let a = mk(1u8);
    let b = mk(2u8);
    let x = pick(true, a, b);
    let y = pick(false, a, b);
    let k = K { tag: 1u8, key: a };
    let j = k;
    byte_set(array_view_mut(&mut j.key), 0usize, 3u8);
    let nx = new[al] N { b: b };
    let e: Array[4] u8 = (*nx).b;
    let f: Array[4] u8 = (*nx).b;
    destroy nx;
    let p = pool[al]();
    let g = gen_new(p, a);
    let c: Array[4] u8 = gen_get[pa](g);
    destroy p;
    let o = both(b, poke(&mut b));
    first(x) +% first(y) *% 10 +% first(k.key) *% 100 +% first(j.key) *% 1000 +% (first(e) +% first(f)) *% 10000 +% first(c) *% 100000 +% o *% 1000000 +% first(b) *% 10000000
}
"#;
    in_slice("bytes-copy-by-value", src);
}

/// A by-value copy of a `Array[n] u8` is an `llvm.memmove` of its `n` bytes (decision 4865): `dup`
/// copies `*b` for the `let`'s value, into `c` and for `take`'s second call, passes two of them
/// `byval`, loads no array whole and calls no runtime function (nothing is allocated or freed).
#[test]
fn bytes_copy_is_a_memmove_of_its_bytes() {
    let src = r#"
fn take(a: Array[4096] u8) -> u8 { byte_at(array_view(&a), 0usize) }
fn dup(b: &Array[4096] u8) -> u8 { let c = *b; take(c) +% take(*b) }
fn main() -> Int { let b: Array[4096] u8 = array_repeat(0u8, 4096); from<u8, Int>(dup(&b)) }
"#;
    let ir = in_slice("bytes-copy-memmove", src).ir;
    let body = (ir.split("\ndefine "))
        .find(|f| f.lines().next().is_some_and(|l| l.contains("@w.fn_dup.")))
        .unwrap_or_else(|| panic!("no `dup` in the IR"));
    let moves: Vec<&str> = (body.lines())
        .filter(|l| l.contains("@llvm.memmove"))
        .collect();
    assert!(
        moves.len() == 3 && moves.iter().all(|l| l.contains(", i64 4096, ")),
        "`dup` copies 4096 bytes three times:\n{body}"
    );
    assert_eq!(
        body.matches("byval([4096 x i8]) align 16").count(),
        2,
        "{body}"
    );
    assert!(
        !body.contains("load [4096 x i8]") && !body.contains("@weir_rt_"),
        "an array loaded whole or a runtime call in `dup`:\n{body}"
    );
}

/// An enum whose payload is a 1 MiB byte array is built and matched by value (decision 395).
#[test]
fn enum_bytes_at_max_by_value_differential() {
    let src = r#"
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Int {
    let m = Big(array_repeat(0u8, 1048576));
    match m { Big(b) => { let n = bytes_len(array_view(&b)); if n == 1048576usize { 1 } else { 0 } }, Small(x) => x }
}
"#;
    in_slice("enum-bytes-at-max-by-value", src);
}

/// A by-borrow `match` on an enum that holds a 1 MiB byte array binds a `&Slice u8` into the
/// scrutinee (decision 395).
#[test]
fn enum_bytes_at_max_by_borrow_differential() {
    let src = r#"
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Int {
    let a = Big(array_repeat(0u8, 1048576));
    let s = match &a { Big(b) => bytes_len(array_view(b)), Small(_) => 0usize };
    if s == 1048576usize { 1 } else { 0 }
}
"#;
    in_slice("enum-bytes-at-max-by-borrow", src);
}

/// The prelude `Result` with a 1 MiB byte array in its `Ok` payload is returned from a function and
/// matched by value (decision 395). The `Err` variant has its own test: one program holding both
/// would need more 1 MiB frames than the -O0 stack allows.
#[test]
fn result_bytes_ok_at_max_differential() {
    let src = r#"
fn get() -> Result<Array[1048576] u8, Int> {
    Ok<Array[1048576] u8, Int>(array_repeat(0u8, 1048576))
}
fn main() -> Int {
    match get() { Ok(b) => if bytes_len(array_view(&b)) == 1048576usize { 1 } else { 0 }, Err(e) => e }
}
"#;
    in_slice("result-bytes-ok-at-max", src);
}

/// A `Result` whose `Err` variant is built over a 1 MiB byte array payload type is returned and matched
/// by value (decision 395).
#[test]
fn result_bytes_err_at_max_differential() {
    let src = r#"
fn get() -> Result<Array[1048576] u8, Int> {
    Err<Array[1048576] u8, Int>(3)
}
fn main() -> Int {
    match get() { Ok(b) => if bytes_len(array_view(&b)) == 1048576usize { 1 } else { 0 }, Err(e) => e }
}
"#;
    in_slice("result-bytes-err-at-max", src);
}

/// A `main` whose result is an enum holding a 1 MiB byte array is written through the C wrapper's
/// out-pointer and printed from there (decision 395): both opt levels print what the interpreter does.
#[test]
fn enum_bytes_main_result_differential() {
    let src = r#"
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Msg {
    Big(array_repeat(0u8, 1048576))
}
"#;
    in_slice("enum-bytes-main-result", src);
}

/// C1 (systems.md §12.8): a `const` lowers as its literal twin. An integer, `Str` or struct and
/// enum value emits the IR its literal does, and matches the interpreter.
#[test]
fn const_lowers_as_literal_twin_differential() {
    // `A-const-bytes-len.w`'s program: `corpus_accept_differential` runs it.
    assert_eq!(
        emit_ir(
            "const N: usize = 1024usize;\nfn main() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); bytes_len(array_view(&b)) }\n"
        ),
        emit_ir(
            "fn main() -> usize { let b: Array[1024] u8 = array_repeat(0u8, 1024usize); bytes_len(array_view(&b)) }\n"
        ),
        "const-bytes-len: IR differs from the literal's"
    );
    let cases = [
        (
            "const-str",
            "const S: Str = \"weir\";\nfn main() -> Str { S }\n",
            "fn main() -> Str { \"weir\" }\n",
        ),
        (
            "const-zero-bytes",
            "const Z: Array[8] u8 = array_repeat(0u8, 8usize);\nfn main() -> usize { let b = Z; bytes_len(array_view(&b)) }\n",
            "fn main() -> usize { let b = array_repeat(0u8, 8usize); bytes_len(array_view(&b)) }\n",
        ),
        (
            "const-struct-enum",
            r#"
struct P: forget { a: u8, b: u8 }
const Q: P = P { a: 3u8, b: 4u8 };
const O: Option<u8> = Some<u8>(9u8);
fn main() -> u8 { let p = Q; match O { Some(x) => p.a +% p.b +% x, None => 0u8 } }
"#,
            r#"
struct P: forget { a: u8, b: u8 }
fn main() -> u8 { let p = P { a: 3u8, b: 4u8 }; match Some<u8>(9u8) { Some(x) => p.a +% p.b +% x, None => 0u8 } }
"#,
        ),
        (
            "const-enum-main-result",
            "const O: Option<u8> = None<u8>;\nfn main() -> Option<u8> { O }\n",
            "fn main() -> Option<u8> { None<u8> }\n",
        ),
    ];
    common::par_map(&cases, |&(label, src, twin)| {
        assert_eq!(
            in_slice(label, src).ir,
            emit_ir(twin),
            "{label}: IR differs from the literal's"
        );
    });
}

/// C1: a `Array[n] u8` const with contents is fresh at each use (writing one copy leaves the next
/// intact), alone and as a struct field.
#[test]
fn const_bytes_copies_read_only_global_differential() {
    let src = r#"
struct R: forget { tag: Str, buf: Array[4] u8 }
const T: Array[4] u8 = { let b = array_repeat(0u8, 4usize); byte_put(array_view_mut(&mut b), 0usize, 7u8); b };
const RT: R = R { tag: "r", buf: T };
fn first(b: &Array[4] u8) -> u8 { match byte_get(array_view(b), 0usize) { Some(x) => x, None => 0u8 } }
fn main() -> u8 {
    let a = T;
    byte_put(array_view_mut(&mut a), 0usize, 1u8);
    let b = T;
    let r = RT;
    first(&a) +% first(&b) +% first(&r.buf)
}
"#;
    in_slice("const-bytes-global", src);
}

/// An array `const` is a copy of one read-only global holding it (decisions 8930–8931): its
/// bytes laid out as the value's layout holds them, a `Str` element or a view's data the address
/// of its own global. Elements of every frozen kind (signed and narrow integers, `Bool`, `char`,
/// floats, `Unit`, a `&Slice u8` field, enums with payloads, `Option`, nested arrays of `Str`,
/// `Array[n] u8`) read back natively as interpreted.
#[test]
fn const_array_copies_read_only_global_differential() {
    let src = r#"
struct Key: forget copy { name: &Slice u8, id: i16 }
struct Mix: forget copy { b: Bool, c: char, f: f32, d: f64, s: i8, u: u16, w: Unit }
enum Cell: forget copy { Empty, Wall(u8), Door(Key, i32) }
const KEYS: Array[2] Key = [Key { name: b"ab", id: 0i16 -% 3i16 }, Key { name: str_bytes("xyz"), id: 7i16 }];
const MIX: Array[2] Mix = [
    Mix { b: true, c: 'é', f: 1.5f32, d: 2.25, s: 0i8 -% 5i8, u: 65535u16, w: () },
    Mix { b: false, c: 'z', f: 0.25f32, d: 8.0, s: 127i8, u: 2u16, w: () },
];
const CELLS: Array[3] Cell = [Empty, Wall(9u8), Door(Key { name: b"door", id: 2i16 }, 0i32 -% 40i32)];
const OPTS: Array[3] Option<u8> = [None<u8>, Some<u8>(4u8), Some<u8>(250u8)];
const GRID: Array[2] Array[2] Str = [["a", "bb"], ["ccc", "dddd"]];
const BS: Array[2] Array[3] u8 = [{ let b = array_repeat(0u8, 3usize); byte_put(array_view_mut(&mut b), 2usize, 5u8); b }, array_repeat(0u8, 3usize)];
fn byte(b: &Slice u8, i: usize) -> Int { match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 } }
fn main() -> Int {
    let n: Int = 0;
    let ks = KEYS;
    for i in 0usize..2usize {
        let k = array_get(&ks, i);
        n = n +% wrap<usize, Int>(bytes_len(k.name)) +% byte(k.name, 1usize) +% from<i16, Int>(k.id)
    };
    let ms = MIX;
    for i in 0usize..2usize {
        let m = array_get(&ms, i);
        let fb = if m.b { 1 } else { 0 };
        n = n +% fb +% from<char, Int>(m.c) +% from<i8, Int>(m.s) +% from<u16, Int>(m.u);
        n = n +% (if m.f < 1.0f32 { 100 } else { 200 }) +% (if m.d < 4.0 { 1000 } else { 2000 })
    };
    let cs = CELLS;
    for i in 0usize..3usize {
        n = n +% match array_get(&cs, i) { Empty => 1, Wall(x) => from<u8, Int>(x), Door(k, d) => byte(k.name, 3usize) +% from<i32, Int>(d) }
    };
    let os = OPTS;
    for i in 0usize..3usize {
        n = n +% match array_get(&os, i) { None => 3, Some(v) => from<u8, Int>(v) }
    };
    let g = GRID;
    let row = array_get(&g, 1usize);
    n = n +% wrap<usize, Int>(str_len(array_get(&row, 1usize)));
    let bs = BS;
    let b0 = array_get(&bs, 0usize);
    n +% byte(array_view(&b0), 2usize)
}
"#;
    in_slice("const-array-global", src);
}

/// Decision 8930: `TABLE[i]` in a loop reads the table's read-only global in place at -O2: the
/// copy each use makes is a `memcpy` from constant memory, which the optimiser replaces by the
/// global itself, so no alloca or `memcpy` is left in the function, only a load per element.
/// Its functions are made external first, so that no call's constant argument folds them away.
#[test]
fn const_array_index_reads_global_in_place_at_opt() {
    let src = r#"
const TABLE: Array[12] Int = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8];
const NAMES: Array[4] Str = ["left", "right", "top", "bottom"];
fn sum(k: usize) -> Int {
    let s: Int = 0;
    if k < 12usize { for i in 0usize..k { let t = TABLE; s = s +% array_get(&t, i) } } else { () };
    s
}
fn name_len(k: usize) -> usize { if k < 4usize { let t = NAMES; str_len(array_get(&t, k)) } else { 0usize } }
fn main() -> Int { sum(11usize) +% wrap<usize, Int>(name_len(2usize)) }
"#;
    let ir = emit_ir(src).replace("define internal ", "define ");
    let opt = optimised(&ir);
    for f in ["@w.fn_sum.", "@w.fn_name_len."] {
        let at = (opt
            .lines()
            .position(|l| l.starts_with("define") && l.contains(f)))
        .unwrap_or_else(|| panic!("no `{f}` in:\n{opt}"));
        let body: Vec<&str> = opt.lines().skip(at).take_while(|l| *l != "}").collect();
        let body = body.join("\n");
        assert!(
            !body.contains("memcpy") && !body.contains("alloca"),
            "`{f}` copies its table at -O2:\n{body}"
        );
        assert!(
            body.contains("load "),
            "`{f}` reads no table at -O2:\n{body}"
        );
    }
}

/// W-Const clause 7 (decision 16000): every borrow of one `const`, by any function, is the address
/// of one read-only global, and unoptimised code copies the table nowhere; an array literal of
/// constants has a global of its own.
#[test]
fn const_borrow_is_one_global_without_a_copy() {
    let src = r#"
const TABLE: Array[4] Int = [31, 41, 59, 26];
fn whole() -> &Slice Int { array_view(&TABLE) }
fn one(i: usize) -> &Int requires i < 4 { array_ref(&TABLE, i) }
fn written() -> &Array[2] Int { &[77, 78] }
fn main() -> Int {
    let w = whole();
    let o = one(1usize);
    let l = written();
    wrap<usize, Int>(w.len) +% *o +% array_get(l, 0usize)
}
"#;
    in_slice("const-borrow", src);
    let ir = emit_ir(src);
    let globals = |byte: &str| {
        (ir.lines())
            .filter(|l| l.starts_with("@.data.") && l.contains(" constant ") && l.contains(byte))
            .count()
    };
    assert_eq!((globals("\\1F\\00"), globals("M\\00")), (1, 1), "{ir}");
    for f in ["whole", "one", "written"] {
        let body = (ir.split("\ndefine "))
            .find(|d| (d.lines().next()).is_some_and(|h| h.contains(&format!("@w.fn_{f}."))))
            .unwrap_or_else(|| panic!("no `{f}` in:\n{ir}"));
        let body = &body[..body.find("\n}").expect("the function ends")];
        assert!(
            body.contains("@.data.") && !body.contains("memcpy") && !body.contains("[32 x i8]"),
            "`{f}` copies its table:\n{body}"
        );
    }
}

/// A `&Slice u8` `const` is a static view of a read-only byte string (`frozen_value`'s view arm,
/// decision 8931), alone and as a struct field. Before this test only
/// `corpus_accept_differential` (A-const-bytes-view) built one natively, so the mutation pass's
/// fast native tests left the arm unpinned (decision 9101).
#[test]
fn const_byte_view_differential() {
    let src = r#"
struct Tag: forget copy { name: &Slice u8, n: u8 }
const MAGIC: &Slice u8 = b"wasm";
const T: Tag = Tag { name: b"ab", n: 3u8 };
fn byte(b: &Slice u8, i: usize) -> Int { match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 } }
fn main() -> Int {
    let t = T;
    wrap<usize, Int>(bytes_len(MAGIC)) +% byte(MAGIC, 1usize) +% byte(t.name, 0usize) +% from<u8, Int>(t.n)
}
"#;
    in_slice("const-byte-view", src);
}

/// A `with` that a `raise` beside a `fallible` clause's `abort`, or either of two `raise`s, can
/// leave answers from the unwind that left, under a plain and a suspending handler
/// (`tests/native/raise_beside_abort.w`): the catch ran the first `raise` clause on every
/// unwind reaching it, so `std::codec`'s readers answered an abort with `invalid`'s value
/// (decision 5330).
#[test]
fn raise_beside_abort_differential() {
    in_slice(
        "raise_beside_abort.w",
        include_str!("native/raise_beside_abort.w"),
    );
}

/// A box a canonical handler's clause hands back lives in the region its installation wrote
/// (R-Canon clause 8), so `destroy` frees it there (`tests/native/canon_region_drop.w`): native
/// code read the op's result through the handler's own `Make<Box[_] V>`, the performer's ambient
/// region, so it freed a box an arena held on the heap (glibc's `double free or corruption
/// (out)`, generated seed 2644) and left a heap box made under an arena's ambient region
/// unfreed. Beside them, the box made by a plain function, by a non-canonical handler, in the
/// heap, by a canonical handler serving no region, and in a callee handed the canonical
/// capability, with its arena destroyed or released at its scope's end.
#[test]
fn canon_region_drop_differential() {
    in_slice(
        "canon_region_drop.w",
        include_str!("native/canon_region_drop.w"),
    );
}

/// `unbox[c](b)` loads the payload out of the box, then frees the block through the `Free`
/// serving its region without running the payload's glue (`tests/native/unbox.w`,
/// docs/research/unbox.md): payloads of one and five words, a box's box, a user `free` clause,
/// an arena's box and a list taken apart node by node, every block freed once.
#[test]
fn unbox_differential() {
    in_slice("unbox.w", include_str!("native/unbox.w"));
}

/// A call reaching two of the caller's pools passes their pointers after its capabilities, one
/// after the other, and a pool passed by value as a second parameter goes into the caller's cell
/// for it (`tests/native/pool_pointers_after_caps.w`).
#[test]
fn pool_pointers_after_caps_differential() {
    in_slice(
        "pool_pointers_after_caps.w",
        include_str!("native/pool_pointers_after_caps.w"),
    );
}

/// Decision 6761: a `with` whose constructor arguments never all return installs nothing: a
/// `return`, a `break` or a `fallible` clause's abort in an argument leaves past the `with`, its
/// handler's `finally` never runs, and an arena live across it, or moved into an earlier
/// argument (`Ha(mutex(a), …)`), goes back through its backing (`free`, traced) where the
/// interpreter releases it.
/// Roadmap "Native code against the interpreter" called the shape untested (decision 4782 left
/// it out); each runs natively as interpreted.
#[test]
fn with_constructor_argument_never_returns() {
    const PRE: &str = r#"
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op get() -> Int; }
handler H(n: Int) for E { tail get() { self.n } finally { event("finally") } }
handler Ha(m: Mutex[Arena], n: Int) for E { tail get() { self.n } finally { event("finally") } }
effect Fail { fallible op fail(m: Int) -> Int; }
handler Catch for Fail { fallible fail(m: Int) { abort(m) } }
fn mk[t: Alloc]() -> Arena { let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; }; a }
fn by_return[t: Alloc]() -> Int { let a = mk[t](); let r = with h = H(return 7) { h.get() }; r }
fn by_break[t: Alloc]() -> Int {
    loop { let a = mk[t](); let r = with h = H(break 30) { h.get() }; event("unreached") }
}
fn arena_then_return[t: Alloc]() -> Int { let a = mk[t](); with h = Ha(mutex(a), return 8) { h.get() } }
"#;
    let shapes = [
        ("return", "by_return[t]()"),
        ("break", "by_break[t]()"),
        (
            "abort",
            "with c = Catch { let a = mk[t](); let r = with h = H(c.fail(400)) { h.get() }; r }",
        ),
        ("arena-operand-return", "arena_then_return[t]()"),
        (
            "arena-operand-abort",
            "with c = Catch { let a = mk[t](); with h = Ha(mutex(a), c.fail(9)) { h.get() } }",
        ),
    ];
    let cases: Vec<(&str, String)> = (shapes.iter())
        .map(|&(label, body)| {
            let main = format!(
                "fn main[al: Alloc]() -> Int {{\n    with p = P(1) {{ with t = Tr[al, p] {{\n        {body}\n    }} }}\n}}\n"
            );
            (label, format!("{PRE}{main}"))
        })
        .collect();
    let cases: Vec<(&str, &str)> = cases.iter().map(|(l, s)| (*l, s.as_str())).collect();
    for (inside, (label, _)) in all_in_slice(&cases).iter().zip(&cases) {
        let out = Bin::compile(&inside.ir, O2).run(Device::Sim, &[]);
        let got = String::from_utf8_lossy(&out.stdout);
        assert!(got.ends_with("trace: free\n"), "{label}: {got}");
    }
}

/// A `par` whose branches throw only to handlers inside them (R-Par clause 9) runs as the
/// interpreter does, and an unwind a branch hands back to the `par` halts through
/// `weir_rt_par_escape`, as the interpreter's `K::ParBranch` does, instead of reaching an
/// enclosing `with` (decision 6171; the checker rejects every program that would take it, so
/// the halt is only read in the IR).
#[test]
fn par_branch_abort_halts() {
    let src = include_str!("corpus/accept/A-par-branch-throw-caught-inside.w");
    in_slice("par-branch-throw-caught-inside", src);
    let ir = emit_ir(src);
    assert!(
        ir.contains("call void @weir_rt_par_escape()"),
        "the `par` checks its branches' unwind against a halt"
    );
}

/// Every `examples/core/*.w` program inside the slice matches the interpreter on every explored path
/// (`kvd.w`'s `par` by outcome membership); `stream.w`, `kvd.w`, `kvd_blocking.w` (the same
/// `serve` under a blocking `Sys` handler, decision 387) and M3's exit programs must be inside.
#[test]
fn examples_differential() {
    let files = common::example_files("w");
    let results = common::par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).expect("read example");
        let r = claims_differential(&name, &weir::Analysis::new(&name, &src));
        (name, r)
    });
    let mut inside = Vec::new();
    for (name, r) in results {
        if let Diff::In(_) = r.unwrap_or_else(|e| panic!("{e}")) {
            inside.push(name);
        }
    }
    let must = ["stream.w", "kvd.w", "kvd_blocking.w"];
    let m3 = ["forkjoin.w", "audio.w", "fallible.w", "dlist.w"];
    for must in must.into_iter().chain(m3) {
        assert!(
            inside.iter().any(|n| n == must),
            "{must} should be inside the native slice; inside: {inside:?}"
        );
    }
}

/// The programs of `tests/std/`, over the embedded std (decision 825), are inside the native
/// slice and print the interpreter's outcome, at -O0 and -O2, reaching no false claim
/// (`claims_differential`); and some program tests a claim.
#[test]
fn std_programs_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = covered(common::case_files_ext(root, "tests/std", "weir"));
    let tested = common::par_map(&files, |path| {
        let src = std::fs::read_to_string(path).expect("read std program");
        let label = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        match claims_differential(&label, &file_analysis(path, &src)) {
            Ok(Diff::In(inside)) => tests_a_claim(&inside),
            Ok(d) => panic!("{label}: not inside the slice: {d:?}"),
            Err(e) => panic!("{e}"),
        }
    });
    assert!(tested.contains(&true), "no program tests a claim");
}

/// Decision 12640: `sum()` traps on overflow as `+` does. Two `u32`s past `u32::MAX`, summed by
/// `sum()` after a `sum()` that does not overflow, and by a `+=` loop, halt alike interpreted
/// and native at -O0 and -O2: the message, the trace, the exit status, and as the place the
/// user's call that overflowed, not the program's first `sum()`, where std's row copy of `sum`
/// is anchored (`Program::library_at`); `wrapping_sum()` answers the wrapped total.
#[test]
fn iter_sum_traps_as_plus_does() {
    let src = r#"
fn looped(a: &[u32]) -> u32 with Panic {
    let t: u32 = 0;
    for x in a { t += *x };
    t
}

fn mode() -> Int { 0 }

fn main() -> u32 with Panic {
    let small: [u32; 2] = [1, 2];
    let a: [u32; 2] = [4000000000, 300000000];
    let s = small.iter().copied().sum();
    let t = match mode() {
        0 => a.iter().copied().wrapping_sum(),
        1 => a.iter().copied().sum(),
        _ => looped(&a),
    };
    s +% t
}
"#;
    let halt = |at: &str| {
        format!("outcome: halt \"integer overflow\" at {at}\ntrace: fatal:integer overflow\n")
    };
    let cases = [
        (0, "outcome: value 5032707\ntrace: \n".to_string()),
        (1, halt("16:14")),
        (2, halt("4:18")),
    ];
    for (mode, want) in cases {
        let inside = inside(
            &format!("sum mode {mode}"),
            &surface_analysis(&with_mode(src, mode)),
        );
        let out = Bin::compile(&inside.ir, O2).run(Device::Sim, &[]);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "mode {mode}");
        assert_eq!(
            out.status.code(),
            native::report_status(&want),
            "mode {mode}"
        );
    }
}

/// std::unicode's lookup code over every scalar value: tests/std/unicode.weir with its `every`
/// as `main`, built with -O2, answers the hash of Rust's `char` answers (tests/unicode/tables.rs).
#[test]
fn unicode_every_scalar_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/unicode.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/unicode.weir");
    let src = (src.replace("fn main() -> u64 {", "fn probed() -> u64 {"))
        .replace("fn every() -> u64 {", "fn main() -> u64 {");
    let want = unicode_tables::every();
    let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        format!("outcome: value {want}\ntrace: \n")
    );
}

/// FIPS 180-4's million-`a` message under std::hash's SHA-256 and SHA-1, one-shot and split at
/// every offset of a block: tests/std/hash_sha.weir with its `million` as `main`, built with -O2
/// (15 625 blocks are past `weir run`'s step budget), answers 1.
#[test]
fn sha_million_a_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/hash_sha.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/hash_sha.weir");
    let main = "fn main() -> usize with Panic, Alloc {";
    let million = "fn million() -> Int with Panic, Alloc {";
    let src = (src.replace(main, "fn probed() -> usize with Panic, Alloc {"))
        .replace(million, "fn main() -> Int with Panic, Alloc {");
    let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value 1\ntrace: \n");
}

/// `std::btree` at the sizes its brief asks for (decision 10537): each tests/std/btree_*.weir
/// that takes its size from its arguments, built with -O2 and run with `full` (20 345 map
/// operations against sorted references with the structural check after each and every
/// rebalancing count nonzero, 3000 set operations, every pair of 83 range bounds), ends in a
/// value after its last line. The suite runs each with no argument, within its step budget.
#[test]
fn btree_long_native() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cases: &[(&str, &str)] = &[
        ("btree_random", "nodes 5, free 1"),
        ("btree_random_deep", "nodes 15, free 10"),
        ("btree_orders", "nodes 0, free 36, 0 entries"),
        ("btree_owned", "16 entries left, 129 kept by retain"),
        (
            "btree_set",
            "2 and 6 keys left; a was a subset of b 6 times",
        ),
        (
            "btree_range",
            "6889 pairs of bounds, 24640 entries yielded, 3529 ranges empty",
        ),
    ];
    common::par_map(cases, |(name, last)| {
        let path = root.join(format!("tests/std/{name}.weir"));
        let src = std::fs::read_to_string(&path).expect("read a btree program");
        let bin = Bin::of(&file_analysis(&path, &src), O2);
        let out = (bin.command(Device::Sim, None).arg("full"))
            .output_within(RUN_LIMIT)
            .expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        let want = format!("{last}\noutcome: value ()\ntrace: \n");
        assert!(got.ends_with(&want), "{name} full: got\n{got}");
    });
}

/// `std::calendar`'s day algorithms against a day-by-day walk over every day from year 1 to
/// 9999 (3 652 059 days, decision 10556): tests/std/calendar.weir with its `full_range` as
/// `main`, built with -O2 (the interpreter's step budget holds a few thousand days a test).
#[test]
fn calendar_full_range_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/calendar.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/calendar.weir");
    let main = "fn main() -> Int with Panic, Alloc {";
    let full = "fn full_range() -> Int with Panic {";
    let src = (src.replace(main, "fn probed() -> Int with Panic, Alloc {"))
        .replace(full, "fn main() -> Int with Panic {");
    let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value 1\ntrace: \n");
}

/// std::num's methods on every `u8` and `i8` value and pair against their naive definitions, and
/// `isqrt` at every width on every `u16` and a million drawn values against the digit-by-digit
/// loop: tests/std/num_u8.weir, num_i8.weir and num_isqrt.weir with their `exhaustive` as `main`,
/// built with -O2 (past a test's step budget), answer 0 differences and print none.
#[test]
fn num_exhaustive_native() {
    for name in ["num_u8", "num_i8", "num_isqrt"] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/std/{name}.weir"));
        let src = std::fs::read_to_string(&path).expect("read the program");
        let main = "fn main() -> Int with Stdout, Panic {";
        let every = "fn exhaustive() -> Int with Stdout, Panic {";
        assert!(src.contains(main) && src.contains(every), "{name}");
        let src =
            (src.replace(main, "fn probed() -> Int with Stdout, Panic {")).replace(every, main);
        let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
        let got = String::from_utf8_lossy(&out.stdout);
        assert_eq!(got, "outcome: value 0\ntrace: \n", "{name}");
    }
}

/// The programs design.md §1 excerpts from `tests/taste/` (§1.1, §1.2, §1.6 over `std::sim`, §1.7
/// over `std::retire`) and §1.3's `examples/audio.weir` are inside the native slice and print the
/// interpreter's outcome, at -O0 and -O2: roadmap M6's exit, natively.
#[test]
fn taste_programs_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::case_files_ext(root, "tests/taste", "weir");
    assert!(!files.is_empty(), "no programs in tests/taste/");
    files.push(root.join("examples/audio.weir"));
    common::par_map(&files, |path| {
        let src = std::fs::read_to_string(path).expect("read taste program");
        let label = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        inside(&label, &file_analysis(path, &src));
    });
}

/// The prelude's `Buf` primitives (decision 828), unchecked under facts and checked under
/// `Panic`, on `copy` and owning elements.
#[test]
fn buf_primitives_differential() {
    all_in_slice(&[
        (
            "buf-primitives-checked",
            r#"
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get_checked as buf_get_checked, Buf::swap_checked as buf_swap_checked, Buf::insert_checked as buf_insert_checked, Buf::remove_checked as buf_remove_checked, Buf::swap_remove_checked as buf_swap_remove_checked, Buf::truncate as buf_truncate, Buf::clear as buf_clear};
fn main[a: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_insert_checked<Int>[a, p](&mut v, 0usize, 9);
    buf_swap_checked<Int>[p](&mut v, 1usize, 3usize);
    let x = buf_remove_checked<Int>[p](&mut v, 1usize);
    let y = buf_swap_remove_checked<Int>[p](&mut v, 0usize);
    let n = v.len;
    buf_truncate<Int>[a](&mut v, 1usize);
    let z = buf_get_checked<Int>[p](&v, 0usize);
    buf_clear<Int>[a](&mut v);
    let m = v.len;
    destroy[a] v;
    x *% 10000 +% y *% 1000 +% z *% 100 +% wrap<usize, Int>(n) *% 10 +% wrap<usize, Int>(m)
}
"#,
        ),
        (
            "buf-primitives-owning",
            r#"
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::swap as buf_swap, Buf::insert as buf_insert, Buf::remove as buf_remove, Buf::swap_remove as buf_swap_remove, Buf::clear as buf_clear};
struct Cell: destruct { n: Int, b: Buf<u8>[home] }
fn cell[a: Alloc](n: Int) -> Cell {
    let b = buf_with_capacity<u8>[a](1usize);
    buf_push<u8>[a](&mut b, 1u8);
    Cell { n: n, b: b }
}
fn main[a: Alloc]() -> Int {
    let v = buf_with_capacity<Cell>[a](0usize);
    buf_push<Cell>[a](&mut v, cell[a](1));
    buf_push<Cell>[a](&mut v, cell[a](2));
    let c3 = cell[a](3);
    if 0usize <= v.len { buf_insert<Cell>[a](&mut v, 0usize, c3) } else { destroy[a] c3 };
    let s = 0;
    if 2usize < v.len {
        buf_swap<Cell>(&mut v, 0usize, 2usize);
        let c = buf_remove<Cell>(&mut v, 0usize);
        s = c.n;
        destroy[a] c;
    } else { () };
    if 0usize < v.len {
        let d = buf_swap_remove<Cell>(&mut v, 0usize);
        s = s *% 10 +% d.n;
        destroy[a] d;
    } else { () };
    let n = v.len;
    buf_clear<Cell>[a](&mut v);
    destroy[a] v;
    s *% 10 +% wrap<usize, Int>(n)
}
"#,
        ),
    ]);
}

/// Tutorial lesson 13 (research/alloc-storage.md §2.5): a `realtime` function's pool over
/// `FixedBuffer` places its values in the caller's buffer, so it performs no runtime allocation:
/// alone, the run allocates nothing; under `Counted`, only `main`'s own box.
#[test]
fn realtime_fixed_buffer_allocates_nothing() {
    let voice = "use std::alloc::{FixedBuffer};\nstruct Voice: forget {\n    id: Int,\n}\n";
    let audio = r#"
fn audio(buf: &mut [u8]) -> Int within realtime with Process {
    with pool = FixedBuffer(buf, 0) {
        let a = new[pool] Voice { id: 1 };
        let b = new[pool] Voice { id: 2 };
        event("two voices");
        let n = b.id;
        forget a;
        forget b;
        n
    }
}
"#;
    let alone = format!(
        "{voice}{audio}
fn main() -> Int with Process {{
    let buf = [0u8; 16];
    audio(&mut buf)
}}
"
    );
    let counted = format!(
        "{voice}{audio}
handler Counted for Alloc in up with up: Alloc {{
    fn alloc(l: Layout) {{
        event(\"heap alloc\");
        up.alloc(l)
    }}
    fn free(p: Mem) {{
        event(\"heap free\");
        up.free(p)
    }}
    fn resize(p: &mut Mem, l: Layout) {{
        up.resize(p, l)
    }}
}}

fn main() -> Int with Alloc, Process {{
    with h = Counted {{
        let tag = new[h] Voice {{ id: 10 }};
        let buf = [0u8; 16];
        let n = audio(&mut buf);
        destroy tag;
        n
    }}
}}
"
    );
    for (label, src, want) in [("alone", &alone, 0), ("counted", &counted, 1)] {
        let path = Path::new("lesson13.weir");
        let got = inside(label, &file_analysis(path, src));
        assert_eq!(got.counts, [want], "{label}: runtime allocations");
    }
}

/// R-FrameAlloc clause 6: a non-tail `resume` whose resumed body suspends outward nests the
/// clause's frame, which comes from Δ_inst's `Alloc`, here an arena: no run allocates more than
/// the arena's one chunk, and the clause of the `Alloc` is not run for it.
#[test]
fn nested_clause_frame_from_arena_alloc_differential() {
    let src = r#"
effect Park { once op park() -> Unit; }
handler P[al: Alloc] for Park { once park() cont k { event("in"); let r = resume k(()); event("out"); r } }
fn main[al: Alloc]() -> Unit {
    let ar = arena[al]();
    with ar {
        with io = LocalExecutor {
            with p = P[ar.alloc] { p.park(); io.readable(); p.park(); io.readable(); event("body") }
        }
    }
}
"#;
    let counts = in_slice("framealloc-arena", src).counts;
    assert!(
        counts.iter().all(|&c| c <= 1),
        "a nested clause frame came from the heap: allocation counts {counts:?}"
    );
}

/// Issue #11 (decision 10095): a recursion inside a `par` branch cannot suspend, so neither it
/// nor `main` is a step function: it builds, matches the interpreter at both opt levels (under
/// `--sequential-par`) and prints its one outcome on threads too. `main` was refused as one that
/// suspends.
#[test]
fn par_recursion_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/par_recursion.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    let inside = inside("par_recursion.weir", &file_analysis(&path, &src));
    let out = Bin::compile(&inside.ir, BuildOpts::O0).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value 6\ntrace: \n", "on threads");
}

/// Decision 10096: `main` refused as a function that would suspend names the place, each
/// function on the way from it down to `main` with where it calls the next (here the `with`
/// whose body calls a closure calling `g`'s unfinished recursion, then `main`'s call of `g`),
/// and what to write instead; written so, the program builds and matches the interpreter. The
/// way names a handler's clause and a `with` body as such.
#[test]
fn main_suspending_refusal_names_its_place() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    // Per case: the program, the way (unit, line:col) innermost first, and the program as the
    // refusal says to write it.
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], Option<&'a str>);
    let cases: [Case; 3] = [
        (
            "with_body_calls_recursive_closure.weir",
            &[("`g`", "9:13"), ("`main`", "17:5")],
            Some("with_beside_recursive_closure.weir"),
        ),
        (
            "with_body_calls_recursive_closure_clause.weir",
            &[
                ("`H.go`", "11:17"),
                ("a `with` body", "20:14"),
                ("`g`", "20:5"),
                ("`main`", "24:5"),
            ],
            None,
        ),
        (
            "with_body_calls_recursive_closure_in_closure.weir",
            &[("a closure", "7:17"), ("`g`", "13:5"), ("`main`", "17:5")],
            None,
        ),
    ];
    for (name, way, rewritten) in cases {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        let an = file_analysis(&path, &src);
        let o = match differential(name, &an) {
            Ok(Diff::Outside(o)) => o,
            d => panic!("{name}: expected outside the slice: {d:?}"),
        };
        let shown = an.sources().show(&o).to_string();
        let want: String = (way.iter())
            .map(|(unit, at)| format!(", in {unit} at {}:{at}", path.display()))
            .collect();
        let shown = shown.trim_end();
        assert!(
            o.what.starts_with("`main` would suspend where a `with`")
                && o.what
                    .contains("call the closure outside the `with`'s body")
                && shown.ends_with(&want),
            "{name}: {shown}"
        );
        if let Some(rewritten) = rewritten {
            let path = dir.join(rewritten);
            let src = std::fs::read_to_string(&path).expect("read case");
            inside(rewritten, &file_analysis(&path, &src));
        }
    }
}

/// Issue #11: a closure calling the recursion still being lowered, in scope at a `with` of a
/// suspending handler whose body does not name it, makes no step function of the `with`: its
/// body cannot call the closure (`FnBuilder::body_may_suspend_outward`), so each program
/// builds and matches the interpreter, the `with` in a function, in a handler's clause and in
/// a closure.
#[test]
fn with_beside_recursive_closure_builds() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    for name in [
        "with_beside_recursive_closure.weir",
        "with_beside_recursive_closure_clause.weir",
        "with_beside_recursive_closure_in_closure.weir",
        "with_before_recursive_closure.weir",
    ] {
        let path = dir.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        inside(name, &file_analysis(&path, &src));
    }
}

/// A closure in scope at a `with` whose body suspends, calling a mutual recursion that never
/// suspends: the two functions wait on each other until both are lowered, then settle as not
/// stepping (`LowerCtx::settle_waits`), so `main` is inside the slice and matches the
/// interpreter, where `main_suspending_refusal_names_its_place`'s recursion through the closure
/// itself is refused.
#[test]
fn with_beside_settled_recursion() {
    let name = "with_beside_settled_recursion.weir";
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/native")
        .join(name);
    let src = std::fs::read_to_string(&path).expect("read case");
    inside(name, &file_analysis(&path, &src));
}

/// A reflected literal's structured exits natively, as the interpreter runs them
/// (`A-reflect-literal-field-exits`, W-FieldLoop clause 5): a `break` inside a field's copy
/// destroys none of the fields evaluated, a `continue` of the loop around the literal destroys
/// each (`FnBuilder::exit_literal_fields`). `corpus_accept_differential` runs it too, but the
/// mutation pass does not run that test (no line of its `record.tsv`).
#[test]
fn reflect_literal_field_exits() {
    let name = "A-reflect-literal-field-exits.w";
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus/accept")
        .join(name);
    let src = std::fs::read_to_string(&path).expect("read case");
    inside(name, &file_analysis(&path, &src));
}

/// A tracked arena's or pool's release runs each value's glue with the capabilities in scope at
/// the release, as the interpreter resolves them, not with those at the allocation.
#[test]
fn release_glue_takes_release_site_capabilities() {
    let src = r#"
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsA for Fs { tail close(fd: Int) { event("a") } }
handler FsB(n: Int) for Fs { tail close(fd: Int) { if self.n == 7 { event("b7") } else { event("b?") } } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let p = pool[al]();
    with fa = FsA {
        let x = alloc_ref(t, File { fd: 1 });
        let g = gen_new(p, File { fd: 2 });
        ()
    };
    with fb = FsB(7) { destroy t; destroy p };
    0
}
"#;
    let inside = in_slice("release-glue", src);
    assert!(
        inside.ir.contains("@weir_rt_tracked_destroy(")
            && inside.ir.contains("@weir_rt_pool_destroy("),
        "glue that cannot suspend is run by the runtime's release loop"
    );
    assert!(
        !inside.ir.contains("@weir_rt_tracked_next(") && !inside.ir.contains("@weir_rt_pool_next("),
        "no release loop in the releasing function"
    );
}

/// Glue that performs a `linear` op of a handler whose body is on the stack beyond the release
/// runs from the releasing function, whose frame the suspension makes a step function: a tracked
/// arena's and a pool's release loop, an `Rc`'s or `Arc`'s last handle (decision 3590). `Q` holds
/// the continuation in its queue, so its clause suspends rather than run in place (decision 11020).
/// `body` releases a `D` in `main`; `next`, the release loop's runtime call, if it has one.
fn release_glue_case(label: &str, body: &str, next: Option<&str>) {
    const W: &str = r#"
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W {
    linear wait() cont k { event("q"); push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
struct D: destruct { v: Int } drop[w: W] { w.wait(); event("d") }
"#;
    // `main` takes `Alloc` only where the body uses it (R-UnusedCap).
    let al = if body.contains("[al") || body.contains(", al") {
        "[al: Alloc]"
    } else {
        ""
    };
    let src = format!("{W}fn main{al}() -> Int {{ with q = Q(queue()) {{ {body}; 1 }} }}\n");
    let inside = in_slice(label, &src);
    if let Some(next) = next {
        assert!(
            inside.ir.contains(next),
            "{label}: {next} in the releasing function"
        );
    }
    assert!(
        !inside.ir.contains("@weir_rt_tracked_destroy(")
            && !inside.ir.contains("@weir_rt_pool_destroy("),
        "{label}: no runtime release loop"
    );
}

/// `release_glue_case`'s pool, outside `NATIVE_SLOW` so the mutation pass runs it: its glue is
/// suspending glue by the capability it is handed (`LowerCtx::instantiate_pool_drop`).
#[test]
fn pool_release_glue_that_suspends_runs_from_the_releasing_frame() {
    release_glue_case(
        "pool",
        "let p = pool[al](); let g = gen_new(p, D { v: 1 }); destroy p",
        Some("@weir_rt_pool_next("),
    );
}

/// `release_glue_case`'s tracked arena, `Rc` and `Arc`.
#[test]
fn release_glue_that_suspends_runs_from_the_releasing_frame() {
    for (label, body, next) in [
        (
            "tracked",
            "let a = tracked_arena[al](); let x = alloc_ref(a, D { v: 1 }); destroy a",
            Some("@weir_rt_tracked_next("),
        ),
        ("rc", "let r = rc[al](D { v: 1 }); destroy r", None),
        (
            "arc",
            "let r = arc[al](D { v: 1 }); let s = arc_clone(&r); destroy r; destroy s",
            None,
        ),
    ] {
        release_glue_case(label, body, next);
    }
}

/// Corpus cases whose handler's clause now runs in place (decision 11020) took with them the
/// only native runs of three suspending paths; these copies hold the continuation in a queue,
/// so the path suspends again, and each names the step functions that show it does: a call
/// through a suspending `dyn` box (`A-dyn-suspend`), its recursion through one dispatcher whose
/// frames are the root's heap frames (`A-dyn-recursive-suspend`) or a counting `Alloc`'s
/// chunks, and release glue run from the releasing frame: a pool's release loop in a struct's
/// glue (`A-pool-release-glue-suspends`), an `Rc`'s last handle, a tracked arena's release.
#[test]
fn queued_suspensions_step_differential() {
    for (file, src, steps, counts) in [
        (
            "queued_dyn_suspend.w",
            include_str!("native/queued_dyn_suspend.w"),
            &["@w.dyn_fn.", "@w.dyn_call.", "@w.fn_a1."][..],
            None,
        ),
        (
            "queued_dyn_recursive_suspend.w",
            include_str!("native/queued_dyn_recursive_suspend.w"),
            &["@w.dyn_fn.", "@w.dyn_call."][..],
            Some(&[7u64][..]),
        ),
        (
            "queued_dyn_recursive_suspend_counted.w",
            include_str!("native/queued_dyn_recursive_suspend_counted.w"),
            &["@w.dyn_fn.", "@w.dyn_call."][..],
            None,
        ),
        (
            "queued_pool_release_glue.w",
            include_str!("native/queued_pool_release_glue.w"),
            &["@w.pool_drop_", "@w.drop_Holder."][..],
            None,
        ),
        (
            "queued_rc_last_handle_glue.w",
            include_str!("native/queued_rc_last_handle_glue.w"),
            &["@w.pool_drop_", "@w.fn_drop_last."][..],
            None,
        ),
        (
            "queued_tracked_release_glue.w",
            include_str!("native/queued_tracked_release_glue.w"),
            &["@w.pool_drop_", "@w.fn_release."][..],
            None,
        ),
    ] {
        let inside = in_slice(file, src);
        let stepping = step_fns(&inside.ir);
        for s in steps {
            assert!(
                stepping.iter().any(|d| d.contains(s)),
                "{file}: no step function {s}…:\n{}",
                stepping.join("\n")
            );
        }
        if let Some(counts) = counts {
            assert_eq!(inside.counts, counts, "{file}: root heap frames");
        }
    }
}

/// A clause re-entered under its own `cancel k` (a shielded perform in a `finally` the cancel
/// unwinds) nests a clause frame no `Alloc` names: the one named heap frame (R-FrameAlloc *Gap*).
#[test]
fn cancel_nested_clause_frame_differential() {
    let src = r#"
effect Ask { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
handler H[io: Io](mut first: Bool) for Ask shared {
    once op() cont k {
        shield { io.readable() };
        event("clause");
        if self.first { self.first = false; cancel k } else { resume k(()) }
    }
}
handler F[c: Ask] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main() -> Unit {
    with io = LocalExecutor {
        with c = H[io](true) {
            with f = F[c] { c.op() };
            ()
        }
    }
}
"#;
    in_slice("cancel-nested-clause", src);
}

/// `Can`'s `once readable` cancels its continuation on a coin: a cancel through a suspension a
/// `shield` lies between it and its `with` halts.
const SHIELD_CAN: &str = r#"
struct G: destruct {} drop { event("G") }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}
"#;

/// The differential on `body`, after `SHIELD_CAN` where it names `Can`.
fn shield_case(label: &str, body: &str) {
    let src = if body.contains("Can[") {
        format!("{SHIELD_CAN}{body}")
    } else {
        body.to_string()
    };
    in_slice(label, &src);
}

/// A `shield` covers a suspending capability a call inside it supplies, and a closure's
/// suspending capture where the call of the closure is inside it, in the callee too
/// (`FnBuilder::cap_arg_shielded`, `LowerCtx::suspending_captures`, `capture_shields`): the
/// cancel halts. The fast part of `shield_between_with_and_suspension_differential`, which the
/// mutation pass skips (`NATIVE_SLOW`).
#[test]
fn shield_covers_capability_arguments_and_captures_differential() {
    for (label, body) in [
        (
            "own capability parameter, closure called directly",
            r#"
fn main[al: Alloc]() -> Int { with c = Can[al] { let f = fn[i: Io] || -> Int { i.readable(); 2 }; shield { f[c]() } } }
"#,
        ),
        (
            "capture, closure handed to a callee inside the shield",
            r#"
fn run(f: fn() -> Int) -> Int { f() }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { run(|| -> Int { c.readable(); 2 }) } } }
"#,
        ),
        (
            "executor cancel: a capture, the callee shields the call",
            r#"
fn run(f: fn() -> Int) -> Int { shield { f() } }
fn main() -> Int { with io = LocalExecutor { let v = run(|| -> Int { io.readable(); 2 }); if coin() { v } else { 7 } } }
"#,
        ),
    ] {
        shield_case(label, body);
    }
}

/// A `shield` lies between a capability's `with` and a suspension through it however the code
/// that suspends reached the capability (core.md `shield` clause 3): a closure's own capability
/// parameter bound by a call inside the shield (generated seed 5466), a closure's capture where
/// the call, not the literal, is inside it (also in a callee, two calls down), a handler's Δ_inst
/// capability in a clause or `finally` of a `with` inside it, an outer capability in a `with`
/// body, a `dyn` box's capability parameter; so the handler's cancel halts, and a prelude
/// executor offers none. Where the shield is not between (the `with` inside it, or it ended
/// before the call), the cancel unwinds.
/// `shield_covers_capability_arguments_and_captures_differential` has three more such cases.
#[test]
fn shield_between_with_and_suspension_differential() {
    for (label, body) in [
        (
            "own capability parameter, closure handed to a callee (seed 5466)",
            r#"
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main[al: Alloc]() -> Int {
    with c = Can[al] {
        let g = G {};
        let v = shield { run[c](fn[i: Io] || -> Int { let h = G {}; i.readable() on_abort { destroy h }; destroy h; 2 }) };
        destroy g;
        v
    }
}
"#,
        ),
        (
            "capture, closure made outside the shield",
            r#"
fn main[al: Alloc]() -> Int { with c = Can[al] { let f = || -> Int { c.readable(); 2 }; shield { f() } } }
"#,
        ),
        (
            "capture, closure made inside the shield",
            r#"
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { let f = || -> Int { c.readable(); 2 }; f() } } }
"#,
        ),
        (
            "capture, the callee two calls down shields the call",
            r#"
fn run2(f: fn() -> Int) -> Int { shield { f() } }
fn run1(f: fn() -> Int) -> Int { run2(f) }
fn main[al: Alloc]() -> Int { with c = Can[al] { run1(|| -> Int { c.readable(); 2 }) } }
"#,
        ),
        (
            "own capability parameter, the callee shields the call",
            r#"
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { shield { f[q]() } }
fn main[al: Alloc]() -> Int { with c = Can[al] { run[c](fn[i: Io] || -> Int { i.readable(); 2 }) } }
"#,
        ),
        (
            "own capability parameter handed on to a function",
            r#"
fn inner[q: Io]() -> Int { q.readable(); 2 }
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { run[c](fn[i: Io] || -> Int { inner[i]() }) } } }
"#,
        ),
        (
            "Δ_inst capability in a clause, the `with` inside the shield",
            r#"
effect Ask { once op op() -> Int; }
handler P[al: Alloc, io: Io] for Ask shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(3) } }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { with p = P[al, c] { p.op() } } } }
"#,
        ),
        (
            "Δ_inst capability in `finally`, the `with` inside the shield",
            r#"
effect T { tail op t() -> Unit; }
handler F[c: Io] for T { tail t() { () } finally { c.readable(); event("finally") } }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { with f = F[c] { () } }; 1 } }
"#,
        ),
        (
            "an outer capability in a `with` body inside the shield",
            r#"
effect T { tail op t() -> Unit; }
handler F for T { tail t() { () } }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { with f = F { c.readable(); 1 } } } }
"#,
        ),
        (
            "own capability parameter of a `dyn` box",
            r#"
fn main[al: Alloc, fr: Free]() -> Int {
    with c = Can[al] {
        let d = dyn[al] fn[i: Io, a: Alloc] || -> Int { i.readable(); 2 };
        let v = shield { d[c, al]() };
        destroy[fr] d;
        v
    }
}
"#,
        ),
        (
            "no shield between: the `with` inside it",
            r#"
fn main[al: Alloc]() -> Int { shield { with c = Can[al] { let f = || -> Int { c.readable(); 2 }; f() } } }
"#,
        ),
        (
            "no shield between: it ended before the call",
            r#"
fn run2(f: fn() -> Int) -> Int { f() }
fn run1(f: fn() -> Int) -> Int { let x = shield { 1 }; run2(f) +% x }
fn main[al: Alloc]() -> Int { with c = Can[al] { let f = || -> Int { c.readable(); 2 }; let a = shield { 1 }; run1(f) +% a } }
"#,
        ),
        (
            "executor cancel: a closure's own capability parameter",
            r#"
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main() -> Int { with io = LocalExecutor { let v = shield { run[io](fn[i: Io] || -> Int { i.readable(); 2 }) }; if coin() { v } else { 7 } } }
"#,
        ),
    ] {
        shield_case(label, body);
    }
}

/// A `par` branch whose `with` runs a clause re-entered under its own `cancel` (R-FrameAlloc
/// clause 8): the branch's function counts as one that may suspend, its unfinished clause instance
/// being a callee, so the frame pass lays out a frame for the wrapper to step (it sized one it
/// never laid out: an internal error, decision 3581).
#[test]
fn par_branch_self_cancelling_clause_differential() {
    let src = r#"
handler Can[al: Alloc] for Io { once readable() cont k { if coin() { cancel k; 0 } else { resume k(()) } } }
effect T { tail op t() -> Unit; }
handler Fan[th: Threads, al: Alloc] for T shared strict cross {
    tail t() {
        par[th] i in 0..2 {
            with c = Can[al] { c.readable(); 1 };
            ()
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with f = Fan[th, al] { f.t() }; 1 }
"#;
    in_slice("par branch, self-cancelling clause", src);
}

/// A closure value a block-like expression's tail is (a block, `unsafe`, `shield`, region
/// activation, `with`, a canonical installation) is that literal (W-FnValue,
/// carried as the checker carries it): a call of the binding it initialises, or of the callback
/// it is passed as, runs the literal's function, stepped where it suspends (seed 468: a `once`
/// clause performed through a closure returned from a block segfaulted, called as a plain
/// function). Past a `shield` its captures are covered as here, so a cancel unwinds. A literal a
/// `with` body makes as the `with`'s value (decision 154) has its environment copied out of the
/// body's frame, which ends with the body, into the caller's.
#[test]
fn closure_value_out_of_block_differential() {
    let head = r#"
struct S: forget { r: &Int }
effect Hold { once op hold(x: &Int) -> Int; }
effect L { linear op l() -> Int; }
effect T { tail op t() -> Int; }
handler H for Hold { once hold(x: &Int) cont k { let v = *x; resume k(v +% 1) } }
handler HL for L { linear l() cont k { resume k(5) } }
handler HT for T { tail t() { 9 } }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}
fn apply(f: fn() -> Int) -> Int { f() }
"#;
    let seed468 = r#"
effect Get { once op get() -> Int; }
struct S: forget { r: &Int }
fn id(x: &Int) -> &Int { x }
effect Hold { once op hold(x: &Int) -> Int; }
struct P: forget copy { x: Int }
fn apply(f: fn() -> Int) -> Int { f() }
handler Holdh21 for Hold { once hold(x: &Int) cont k { let v = *x; resume k(v) } }
fn main() -> Int {
    let base1 = 0;
    with c22 = Holdh21 {
        let s24: S = S { r: &base1 };
        let v25 = P { x: 7 };
        let v29 = {
            let v28 = || -> Int { c22.hold(s24.r) };
            v28
        };
        v25.x = apply(v29);
    };
    7
}
"#;
    let mut cases = vec![("seed 468".to_string(), seed468.to_string())];
    for (label, body) in [
        (
            "block, called by name",
            "fn main() -> Int { let b = 3; with c = H { let s: S = S { r: &b }; let f = { let g = || -> Int { c.hold(s.r) }; g }; f() } }",
        ),
        (
            "block, passed",
            "fn main() -> Int { let b = 3; with c = H { let s: S = S { r: &b }; let f = { let g = || -> Int { c.hold(s.r) }; g }; apply(f) } }",
        ),
        (
            "block as the argument",
            "fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; apply({ g }) } }",
        ),
        (
            "literal as the tail",
            "fn main() -> Int { let b = 3; with c = H { let f = { || -> Int { c.hold(&b) } }; f() } }",
        ),
        (
            "nested blocks",
            "fn main() -> Int { let b = 3; with c = H { let f = { let h = { let g = || -> Int { c.hold(&b) }; g }; h }; f() +% apply(f) } }",
        ),
        (
            "linear op",
            "fn main() -> Int { with c = HL { let f = { let g = || -> Int { c.l() }; g }; f() } }",
        ),
        (
            "own capability parameter",
            "fn main() -> Int { let b = 3; with c = H { let f = { fn[i: Hold] || -> Int { i.hold(&b) } }; f[c]() } }",
        ),
        (
            "unsafe",
            "fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; let f = unsafe { g }; f() } }",
        ),
        (
            "region activation",
            "fn main[al: Alloc]() -> Int { let b = 3; let a = arena[al](); with c = H { let g = || -> Int { c.hold(&b) }; let f = with a { g }; f() } }",
        ),
        (
            "canonical installation",
            "effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; let f = with h = canon Eq<Int> { g }; let k = with h = canon Eq<Int> { || -> Int { c.hold(&b) } }; f() +% apply(f) +% k() } }",
        ),
        (
            "with, an outer binding",
            "fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; let f = with d = HT { g }; f() +% apply(f) } }",
        ),
        (
            "block in a with body, an outer binding",
            "fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; with d = HT { let f = { g }; f() +% d.t() } } }",
        ),
        (
            "shield, called past it: the cancel unwinds",
            "fn main[al: Alloc]() -> Int { with c = Can[al] { let g = || -> Int { c.readable(); 2 }; let f = shield { g }; f() } }",
        ),
        (
            "shield, a literal made inside called past it: the cancel unwinds",
            "fn main[al: Alloc]() -> Int { with c = Can[al] { let f = shield { || -> Int { c.readable(); 2 } }; f() } }",
        ),
        (
            "block, called inside a shield: the cancel halts",
            "fn main[al: Alloc]() -> Int { with c = Can[al] { let f = { let g = || -> Int { c.readable(); 2 }; g }; shield { f() } } }",
        ),
        (
            "with, a literal the body makes",
            "fn main() -> Int { let b = 3; with c = H { let f = with d = HT { let g = || -> Int { c.hold(&b) }; g }; f() +% apply(f) } }",
        ),
        (
            "with, a plain literal the body makes, frames reused after",
            "fn sum(n: Int) -> Int { let a = n +% 1; let b = a +% 2; b +% 3 }
fn main() -> Int { let b = 3; let q = 11; let f = with d = HT { d.t(); || -> Int { b +% q } }; let z = sum(5) +% sum(7); let y = with e = HT { e.t() +% sum(1) }; f() +% apply(f) +% z +% y }",
        ),
        (
            "with, a literal a suspending body makes",
            "fn main() -> Int { let b = 3; with c = H { let f = with d = H { d.hold(&b); || -> Int { c.hold(&b) } }; f() } }",
        ),
        (
            "with, a literal a nested body makes",
            "fn main() -> Int { let b = 3; with c = H { let f = with d = HT { with e = HT { let g = || -> Int { c.hold(&b) }; g } }; f() +% apply(f) } }",
        ),
        (
            "with, a literal with its own capability parameter",
            "fn main() -> Int { let b = 3; with c = H { let f = with d = HT { fn[i: Hold] || -> Int { i.hold(&b) } }; f[c]() } }",
        ),
    ] {
        cases.push((label.to_string(), format!("{head}{body}\n")));
    }
    let cases: Vec<(&str, &str)> = (cases.iter())
        .map(|(l, s)| (l.as_str(), s.as_str()))
        .collect();
    all_in_slice(&cases);
}

/// An exit out of a body a clause or `finally` resumed (W-Exit clause 6, decision 367): to the
/// clause an unwind aimed at the `with` (code after `resume` skipped, guards run), the exit again
/// past it; `break`, `continue` and `return`, and a body `finally` resumed.
#[test]
fn exit_out_of_resumed_body_differential() {
    let loops = r#"
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { event("park"); let r = resume k(()); event("after resume"); r }
    finally { event("fin") }
}
fn main[al: Alloc]() -> Int {
    let i = 0;
    let v = loop {
        i = i +% 1;
        with h = H[al](0) {
            h.park();
            if i < 2 { continue } else { () };
            if coin() { break 10 } else { () };
            break 20
        }
    };
    v +% i
}
"#;
    let fin = r#"
effect E { once op park() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once park() cont k { push(self.q, k); 0 }
    finally { let j = pop(self.q); resume j(()) on_abort { event("fin guard"); drop_empty(self.q) }; event("fin rest"); drop_empty(self.q) }
}
fn f() -> Int { let x = with h = H(queue()) { h.park(); event("body"); return 5 }; event("after"); x +% 1 }
fn main() -> Int { f() }
"#;
    let [loops, _] = all_in_slice(&[("exit-resumed-loop", loops), ("exit-finally-resumed", fin)])
        .try_into()
        .expect("two cases");
    assert_eq!(loops.counts.len(), 2);
}

/// A `with` whose body is `!` still has a value when a suspending clause answers it: one that
/// cancels (tail or not, generated seed 1870), or stores its continuation.
#[test]
fn diverging_body_answered_by_suspending_clause_differential() {
    let cases = [
        (
            "cancel-tail",
            r#"
effect Park { once op park() -> Unit; }
effect Fx { fallible op fx(x: Int) -> Int; }
handler H for Park { once park() cont k { if coin() { cancel k } else { resume k(()) } } }
handler F for Fx { fallible fx(x: Int) { if x > 2 { abort(0) } else { x } } }
fn main[t: Throw]() -> Int {
    with p = H { p.park(); if true { t.throw("e") } else { () } };
    let x = with c = F { c.fx(3) on_abort { event("g") }; 3 };
    x +% 8
}
"#,
        ),
        (
            "cancel-value",
            r#"
effect Park { once op park() -> Unit; }
handler H for Park { once park() cont k { cancel k; 5 } }
fn main[t: Throw]() -> Int { let x = with p = H { p.park(); t.throw("e") }; x +% 6 }
"#,
        ),
        (
            "stored",
            r#"
effect Park { once op park() -> Unit; }
handler Q(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k); 4 }
    finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
}
fn main[t: Throw]() -> Int { let x = with p = Q(queue()) { p.park(); t.throw("e") }; x +% 6 }
"#,
        ),
    ];
    all_in_slice(&cases);
}

/// A task parked and completed through the root `Reactor` `n` times: the slot table reuses the
/// completed slot, the in-flight FIFO is intrusive through the slots, so the run allocates the
/// task frame and the slot array once, whatever `n` is (decision 352).
#[test]
fn slots_wake_allocates_nothing_per_wake() {
    let prog = |n: i64, backing: &str| {
        format!(
            r#"
effect Exec {{
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}}
handler Pool[rx: Reactor](s: Slots[Unit, once]) for Exec shared strict cross {{
    once readable(src: Int) cont k {{ let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }}
    tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }}
    finally {{
        loop {{
            if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }}
            else if slot_inflight(self.s) > 0 {{ let n = slot_reap[rx](self.s); () }}
            else {{ break }}
        }};
        slot_drop(self.s)
    }}
}}
fn main[rx: Reactor, al: Alloc]() -> Int {{
    let ar = arena[al]();
    with ar {{
        with ex = Pool[rx](slots[{backing}]()) {{
            ex.spawn(|| -> Unit {{
                let i = 0;
                loop {{ if i < {n} {{ ex.readable(i); i = i +% 1 }} else {{ break }} }};
                event("done")
            }});
            ()
        }}
    }};
    0
}}
"#
        )
    };
    // An arena's `alloc` is thread-affine (decision 831), so a `cross` executor's table cannot use it.
    let cases: Vec<(String, String)> = (["al"].into_iter())
        .flat_map(|backing| [2, 40].map(|n| (format!("wake-{backing}-{n}"), prog(n, backing))))
        .collect();
    let counts = common::par_map(&cases, |(label, src)| in_slice(label, src).counts);
    for (pair, cases) in counts.chunks(2).zip(cases.chunks(2)) {
        assert_eq!(pair[0].len(), 1);
        assert_eq!(
            pair[0], pair[1],
            "allocations grow with the number of wakes ({})",
            cases[0].0
        );
    }
}

/// Under `--sequential-par` a branch waiting in `slot_next` (a task still running, none ready)
/// hands the run token to the other, and once neither can go on the run ends `inconclusive
/// deadlock`; on threads both branches block and the run ends the same way, as every interpreter
/// interleaving of this program does.
#[test]
fn par_branch_wait_yields_then_deadlocks() {
    let src = r#"
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()) } else { () };
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
"#;
    let an = analysis(src);
    let t = typed(&an);
    assert!(
        (Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS))
            .all(|p| matches!(p.result, RunResult::Inconclusive { .. })),
        "every interleaving deadlocks"
    );
    let bin = Bin::compile(
        &native::emit_llvm(&t, EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir,
        O0,
    );
    for args in [&["--sequential-par"][..], &[]] {
        assert_eq!(
            String::from_utf8_lossy(&bin.run(Device::Sim, args).stdout),
            "outcome: inconclusive (deadlock)\ntrace: t\n",
            "{args:?}"
        );
    }
}

/// rt.c calls a `par` branch wrapper as a `WeirBranchFn`, whose `int8_t` result Apple's arm64 C
/// caller reads as a whole register, so every wrapper, one call or stepped, is defined to
/// extend it (decision 15308).
#[test]
fn par_branch_wrappers_extend_their_result_for_rt_c() {
    let stepped = r#"
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()) } else { () }
        };
        par[th] i in 0..2 { event("p") };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
"#;
    let ir = emit_ir(stepped);
    let defs: Vec<&str> = (ir.lines())
        .filter(|l| l.starts_with("define") && l.contains(" @w.par."))
        .collect();
    assert_eq!(defs.len(), 2, "one wrapper per `par`:\n{ir}");
    for d in defs {
        assert!(d.starts_with("define internal signext i8 @w.par."), "{d}");
    }
}

/// Decision 626: a `Mutex` is its own lock word. Eight branches add to one mutex
/// 20,000 times each, so its holders hand it over by spinning and by parking: every increment
/// counts on threads, under `--sequential-par`, and built `--tsan`, where no race is reported.
#[test]
fn mutex_contended_counts_every_increment() {
    let src = r#"
effect E { tail op run() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail run() {
        let m = mutex(0);
        par[th] i in 0..8 {
            let j: Int = 0;
            loop {
                if j == 20000 { break } else { () };
                l.with_lock(&m, |p: &mut Int| -> Unit { *p = *p +% 1 });
                j = j +% 1
            }
        };
        l.with_lock(&m, |p: &mut Int| -> Int { *p })
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.run() } }
"#;
    let want = "outcome: value 160000\ntrace: \n";
    let bin = Bin::build(src, O2);
    for args in [&["--sequential-par"][..], &[], &[], &[], &[]] {
        let out = bin.run(Device::Sim, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{args:?}");
    }
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::build(src, O2_TSAN);
    for i in 0..3 {
        let out = (tsan.command(Device::Sim, Some(Sanitizer::Thread)))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "tsan run {i}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "tsan run {i}");
    }
}

/// Decision 1980: `std::cell`'s `OnceCell` on threads. `tests/std/cell.weir` (two setters race,
/// a third branch reads) prints its footer five times with its branches on threads and once
/// under `--sequential-par`; eight branches then each try to set one cell and read it back 2,000
/// times, so exactly one set wins and every read that finds a value sees the winner's whole value
/// (a read may find none while the winner is still writing: a losing `try_set` does not wait).
/// Built `--tsan`, the setter's `Release` store and the reader's `Acquire` load order the slot's
/// write before its reads: no race is reported.
#[test]
fn once_cell_on_threads() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/cell.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/cell.weir");
    let want: String = (src.lines())
        .filter_map(|l| l.strip_prefix("//> "))
        .map(|l| format!("{l}\n"))
        .collect();
    let race = r#"
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, f: Free] for E shared cross {
    tail run() {
        let c = once_new<Int>[al]();
        let wins = atomic(0);
        let bad = atomic(0);
        par[th] i in 0..8 {
            let j: Int = 0;
            loop {
                if j == 2000 { break } else { () };
                match once_try_set<Int>(&c, 7) { Ok(_) => { fetch_add(&wins, 1, SeqCst); () }, Err(_) => () };
                match once_get<Int>(&c) { Some(x) => if *x == 7 { () } else { fetch_add(&bad, 1, SeqCst); () }, None => () };
                j = j +% 1
            }
        };
        destroy[f] c;
        atomic_load(&wins, SeqCst) *% 10 +% atomic_load(&bad, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, f: Free]() -> Int { with c = C[th, al, f] { c.run() } }
"#;
    let race_want = "outcome: value 10\ntrace: \n";
    let an = file_analysis(&path, &src);
    let cell = Bin::of(&an, O2);
    let racing = Bin::build(race, O2);
    for args in [&["--sequential-par"][..], &[], &[], &[], &[], &[]] {
        let out = cell.run(Device::Sim, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "cell {args:?}");
        let out = racing.run(Device::Sim, args);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            race_want,
            "race {args:?}"
        );
    }
    if tsan_skipped() {
        return;
    }
    for (name, bin, want) in [
        ("cell", Bin::of(&an, O2_TSAN), want.as_str()),
        ("race", Bin::build(race, O2_TSAN), race_want),
    ] {
        for i in 0..3 {
            let out = (bin.command(Device::Sim, Some(Sanitizer::Thread)))
                .output_within(RUN_LIMIT)
                .expect("run");
            assert!(
                out.status.success() && out.stderr.is_empty(),
                "{name} tsan run {i}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                want,
                "{name} tsan run {i}"
            );
        }
    }
}

/// Decision 1200: tasks cancelled before they start, from two `par` branches of an executor's
/// `finally`, run their start guards, which suspend on the executor
/// (A-held-move-par-cancelled): every guard runs on threads, and built `--tsan` no race is
/// reported.
#[test]
fn held_move_start_guards_on_threads() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus/accept/A-held-move-par-cancelled.w");
    let src = std::fs::read_to_string(&path).expect("read case");
    let want = "outcome: value 4\ntrace: guard, guard, guard, guard\n";
    let bin = Bin::build(&src, O2);
    for args in [&["--sequential-par"][..], &[], &[], &[], &[]] {
        let out = bin.run(Device::Sim, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{args:?}");
    }
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::build(&src, O2_TSAN);
    for i in 0..3 {
        let out = (tsan.command(Device::Sim, Some(Sanitizer::Thread)))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "tsan run {i}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "tsan run {i}");
    }
}

/// Decision 2000: the Treiber stack over `Atomic[Ptr]` (A-atomic-ptr-treiber) pushes and pops on
/// threads, under `--sequential-par`, and built `--tsan`, where no race is reported: the
/// `Release` CAS publishing a node orders its fields before the `Acquire` load that reads them.
#[test]
fn atomic_ptr_treiber_on_threads() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/accept/A-atomic-ptr-treiber.w");
    let src = std::fs::read_to_string(&path).expect("read case");
    let want = "outcome: value 3\ntrace: \n";
    let bin = Bin::build(&src, O2);
    for args in [&["--sequential-par"][..], &[], &[], &[], &[]] {
        let out = bin.run(Device::Sim, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{args:?}");
    }
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::build(&src, O2_TSAN);
    for i in 0..3 {
        let out = (tsan.command(Device::Sim, Some(Sanitizer::Thread)))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "tsan run {i}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "tsan run {i}");
    }
}

/// Decision 2280: `std::lockfree`'s map on threads. `tests/std/lockfree.weir` (one branch removes
/// and collects while the other inserts and reads) prints its footer, and the prelude core under
/// contention (`tests/native/lockfree_stress.w`: four branches inserting, reading, removing and
/// collecting over eight buckets) frees every removed node exactly once and reads no stale value,
/// on threads and under `--sequential-par`. Built `--tsan`, no race is reported: a node's fields
/// are written before the `Release` that publishes it and freed two epochs after its unlink.
#[test]
fn lockfree_map_on_threads() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/lockfree.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/lockfree.weir");
    let want: String = (src.lines())
        .filter_map(|l| l.strip_prefix("//> "))
        .map(|l| format!("{l}\n"))
        .collect();
    let stress = include_str!("native/lockfree_stress.w");
    let stress_want = "outcome: value 20020000\ntrace: \n";
    let an = file_analysis(&path, &src);
    let map = Bin::of(&an, O2);
    let busy = Bin::build(stress, O2);
    for args in [&["--sequential-par"][..], &[], &[], &[], &[], &[]] {
        let out = map.run(Device::Sim, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "map {args:?}");
        let out = busy.run(Device::Sim, args);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            stress_want,
            "stress {args:?}"
        );
    }
    if tsan_skipped() {
        return;
    }
    for (name, bin, want) in [
        ("map", Bin::of(&an, O2_TSAN), want.as_str()),
        ("stress", Bin::build(stress, O2_TSAN), stress_want),
    ] {
        for i in 0..3 {
            let out = (bin.command(Device::Sim, Some(Sanitizer::Thread)))
                .output_within(RUN_LIMIT)
                .expect("run");
            assert!(
                out.status.success() && out.stderr.is_empty(),
                "{name} tsan run {i}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                want,
                "{name} tsan run {i}"
            );
        }
    }
}

/// Decision 626: a thread parked on a held lock word stays visible to the deadlock
/// check. Each branch holds one mutex, waits until the other holds its own, then asks for the
/// other's: on threads both park and the run ends `inconclusive deadlock`, as no explored path
/// ends in an outcome (each deadlocks or spins out its fuel).
#[test]
fn mutex_cycle_deadlocks_on_threads() {
    let src = r#"
effect E { tail op run() -> Int; }
handler C[th: Threads, l: Lock, l2: Lock] for E shared cross {
    tail run() {
        let a = mutex(0);
        let b = mutex(0);
        let fa = atomic(0);
        let fb = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                l.with_lock(&a, |x: &mut Int| -> Unit {
                    atomic_store(&fa, 1, SeqCst);
                    loop { if atomic_load(&fb, SeqCst) == 1 { break } else { () } };
                    l2.with_lock(&b, |y: &mut Int| -> Unit { *y = *y +% 1 })
                })
            } else {
                l.with_lock(&b, |x: &mut Int| -> Unit {
                    atomic_store(&fb, 1, SeqCst);
                    loop { if atomic_load(&fa, SeqCst) == 1 { break } else { () } };
                    l2.with_lock(&a, |y: &mut Int| -> Unit { *y = *y +% 1 })
                })
            }
        };
        l.with_lock(&a, |p: &mut Int| -> Int { *p })
    }
}
fn main[th: Threads, l: Lock, l2: Lock]() -> Int { with c = C[th, l, l2] { c.run() } }
"#;
    let an = analysis(src);
    let t = typed(&an);
    assert!(
        (Paths::new(&t, Limits::default(), Events::Skip).take(8))
            .all(|p| matches!(p.result, RunResult::Inconclusive { .. })),
        "no interleaving ends in an outcome"
    );
    let bin = Bin::compile(
        &native::emit_llvm(&t, EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir,
        O0,
    );
    for _ in 0..3 {
        assert_eq!(
            String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout),
            "outcome: inconclusive (deadlock)\ntrace: \n"
        );
    }
}

/// `accept` on a listener nobody connects to is never enabled: the only strand blocks in
/// `sys_run`, nothing else can run, and every interpreter interleaving (and the native run) ends
/// `inconclusive deadlock` (decision 389 B2).
#[test]
fn accept_without_connector_deadlocks() {
    let src = r#"
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0x7f000001u32, 9090u16, 4)) {
        Ok(l) => match sys_run[sy](op_accept(&l)) {
            Ok(s) => { sys_run[sy](op_close(s)); sys_run[sy](op_close(l)); 1 },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
"#;
    let an = analysis(src);
    let t = typed(&an);
    assert!(
        (Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS))
            .all(|p| matches!(p.result, RunResult::Inconclusive { .. })),
        "every interleaving deadlocks"
    );
    let bin = Bin::compile(
        &native::emit_llvm(&t, EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir,
        O0,
    );
    assert!(
        String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout)
            .starts_with("outcome: inconclusive (deadlock)"),
        "native run must deadlock"
    );
}

/// Decision 389 B2 (c) and 390 (b): two `par` branches block on each other's device ops
/// (`sys_run`). Every interpreter interleaving completes with `value 7`; native runs must too,
/// every time, threaded and under `--sequential-par` (decision 2540: the branches' serialised
/// threads hand the run token over where one waits), on the simulator and over real sockets on
/// each real backend. The program is in the `--sequential-par` differential, and built `--tsan`
/// it reports no race in either mode.
#[test]
fn par_device_echo_real_backends() {
    let port = reserve_port();
    let src = with_port(include_str!("native/sys_par_echo.w"), "8080", &port);
    let an = analysis(&src);
    let t = typed(&an);
    let mut paths = Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS);
    assert!(
        paths.next().is_some() && paths.all(|p| matches!(p.result, RunResult::Outcome { .. })),
        "every interleaving completes"
    );
    in_slice("sys_par_echo.w", &src);
    let want = "outcome: value 7\n";
    let bin = Bin::of(&an, O2);
    for args in [&[][..], &["--sequential-par"]] {
        for i in 0..50 {
            let out = bin.run(Device::Sim, args);
            assert!(
                out.stdout.starts_with(want.as_bytes()),
                "sim run {i} {args:?} must print value 7: {}",
                String::from_utf8_lossy(&out.stdout)
            );
        }
        run_real_backends(&bin, None, args, 20, want);
    }
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::of(&an, O2_TSAN);
    for args in [&[][..], &["--sequential-par"]] {
        for i in 0..3 {
            let mut run = tsan.command(Device::Sim, Some(Sanitizer::Thread));
            let out = run.rt(args).output_within(RUN_LIMIT).expect("run");
            let clean = out.status.success() && out.stderr.is_empty();
            assert!(
                clean && out.stdout.starts_with(want.as_bytes()),
                "tsan sim run {i} {args:?}: got:\n{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        run_real_backends(&tsan, Some(Sanitizer::Thread), args, 3, want);
    }
}

/// Decision 2560 (R-Sys clause 7): `slot_cancel_all` ends two `sys_run_in` waits on an `accept`
/// nothing enables (`tests/native/sys_run_in_cancel.w`): one on the installing thread, which owns
/// a device worker, so its `accept` is on that worker's ring; one on a branch thread with none,
/// so it is a blocking call that polls the table's cancel descriptor. Every interpreter path ends
/// `value 2`; threaded native runs must too, every time, on the simulator and on each real
/// backend, where they hung before the cancel could reach a blocked call.
#[test]
fn sys_run_in_cancel_real_backends() {
    let port = reserve_port();
    let src = with_port(include_str!("native/sys_run_in_cancel.w"), "8080", &port);
    let an = analysis(&src);
    let t = typed(&an);
    let mut paths = Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS);
    assert!(
        paths.next().is_some()
            && paths.all(|p| {
                matches!(&p.result, RunResult::Outcome { outcome: interp::Outcome::Value(v), .. } if v == "2")
            }),
        "every interleaving ends value 2"
    );
    let bin = Bin::compile(
        &native::emit_llvm(&t, EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir,
        O2,
    );
    for i in 0..20 {
        let out = bin.run(Device::Sim, &[]);
        assert!(
            out.stdout.starts_with(b"outcome: value 2\n"),
            "sim run {i} must print value 2: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
    run_real_backends(&bin, None, &[], 10, "outcome: value 2\n");
}

/// R-Device clause 7 of an op that answers `Unit`: a cancelled `op_timeout` of three seconds
/// unwinds its performer on each real backend, whose kernel grants the request at once, and
/// leaves the cancel to that performer alone (`A-io-cancel-timeout`: the guard's 10, then the
/// other task's 100). The simulated device's answer is the corpus differential's.
#[test]
fn cancelled_timeout_unwinds_real_backends() {
    let src = include_str!("corpus/accept/A-io-cancel-timeout.w");
    let want = "outcome: value 110\ntrace: resumed, guard, parked\n";
    for opts in [O0, O2] {
        run_real_backends(&Bin::build(src, opts), None, &[], 5, want);
    }
}

/// Decision 3994: a blocking `sys_run_in(op_connect)` that a cancel ends closes the socket it made
/// (`tests/native/run_in_connect_cancel.w`): 40 rounds, each a fresh table whose branch 1, on a
/// thread with no worker, connects to a listener with a full backlog and whose branch 0 cancels
/// the connect, under `RLIMIT_NOFILE` 32. With the socket leaked, 11 of the 40 connects failed
/// `EMFILE` (value 11027); the program returns the failed connects times 1000 plus the cancelled
/// ones, and the first one or two connects fill the backlog. Real backends only: the simulated
/// network refuses a connect past the backlog at once.
#[test]
fn run_in_cancelled_connect_closes_socket_real_backends() {
    let port = reserve_port();
    let src = with_port(
        include_str!("native/run_in_connect_cancel.w"),
        "8080",
        &port,
    );
    let bin = Bin::build(&src, O2);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let out = Command::new("sh")
            .arg("-c")
            .arg("ulimit -n 32 && exec \"$0\"")
            .rt(&["--report"])
            .arg(&bin.path)
            .env("WEIR_DEVICE", device.name())
            .output_within(RUN_LIMIT)
            .expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        let value = (got.strip_prefix("outcome: value "))
            .and_then(|r| r.lines().next())
            .and_then(|v| v.parse::<i64>().ok());
        assert!(
            out.status.success()
                && out.stderr.is_empty()
                && matches!(value, Some(v) if v / 1000 == 0 && v % 1000 >= 30),
            "{device:?} ({}): no connect may fail and most must be cancelled; got:\n{got}{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Decision 3994: a listed entry's completion wakes every waiter its device access may let go
/// (`tests/native/listed_wake.w`): branch 1 blocks in `sys_run(op_recv)` while branch 0 reaps the
/// ping's send from its table on the simulated device. Every interpreter path ends `value 8`; the
/// threaded native run hung on 20 of 20 tries while the reap woke reapers alone. Each run gets 10
/// s, well below `RUN_LIMIT`, so a lost wakeup fails fast.
#[test]
fn listed_completion_wakes_device_waiter() {
    let src = include_str!("native/listed_wake.w");
    let an = analysis(src);
    let t = typed(&an);
    let mut paths = Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS);
    assert!(
        paths.next().is_some()
            && paths.all(|p| {
                matches!(&p.result, RunResult::Outcome { outcome: interp::Outcome::Value(v), .. } if v == "8")
            }),
        "every interleaving ends value 8"
    );
    let bin = Bin::of(&an, O2);
    for args in [&[][..], &["--sequential-par"]] {
        for i in 0..30 {
            let out = (bin.command(Device::Sim, None).rt(args))
                .output_within(Duration::from_secs(10))
                .unwrap_or_else(|e| panic!("sim run {i} {args:?}: {e}"));
            assert!(
                out.stdout.starts_with(b"outcome: value 8\n"),
                "sim run {i} {args:?} must print value 8: {}",
                String::from_utf8_lossy(&out.stdout)
            );
        }
    }
    in_slice("listed_wake.w", src);
}

/// Decision 11523: a table gone quiet with a listed entry in flight wakes the threads blocked in
/// `slot_next`, whose answer is now "none" (`tests/native/quiet_wake.w`): each round's task, taken
/// by a worker that leaves on "none" without reaping, naps while the other worker waits in
/// `slot_next` for it, and only that sleeper can reap the nap. Every interpreter path ends
/// `value 1` on one round; before the fix the sleeper slept on, a listed nap (mode 0, on the
/// simulated network) ending `inconclusive (deadlock)` on 20 of 20 simulator runs, threaded and
/// serialised, and hanging on io_uring and epoll. A nap on a worker's ring (mode 1, listed on the
/// simulator) keeps decision 1740's path on a real backend: its owner's pump readies it and wakes
/// the sleeper. Each run gets 10 s, well below `RUN_LIMIT`, so a lost wakeup fails fast.
#[test]
fn quiet_table_wakes_next_sleepers() {
    for mode in [0, 1] {
        let src = with_mode(include_str!("native/quiet_wake.w"), mode);
        let rounds = "fn rounds() -> Int { 10 }";
        assert!(src.contains(rounds), "the program names its rounds");
        let an = analysis(&src.replace(rounds, "fn rounds() -> Int { 1 }"));
        let t = typed(&an);
        let mut paths = Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS);
        assert!(
            paths.next().is_some()
                && paths.all(|p| {
                    matches!(&p.result, RunResult::Outcome { outcome: interp::Outcome::Value(v), .. } if v == "1")
                }),
            "mode {mode}: every interleaving ends value 1"
        );
        let bin = Bin::build(&src, O2);
        let legs: [(Device, &[&str]); 4] = [
            (Device::Sim, &[]),
            (Device::Sim, &["--sequential-par"]),
            (Device::Uring, &[]),
            (Device::Epoll, &[]),
        ];
        for (device, args) in legs {
            if refused(device) {
                continue;
            }
            for i in 0..10 {
                let out = (bin.command(device, None).rt(args))
                    .output_within(Duration::from_secs(10))
                    .unwrap_or_else(|e| panic!("mode {mode} {device:?} {args:?} run {i}: {e}"));
                assert!(
                    out.stdout.starts_with(b"outcome: value 10\n"),
                    "mode {mode} {device:?} {args:?} run {i} must print value 10: {}",
                    String::from_utf8_lossy(&out.stdout)
                );
            }
        }
    }
}

/// Decisions 393 and 1370: a `par` of up to `MAX_PAR_BRANCHES` (256) branches runs each branch
/// once, threaded and under `--sequential-par`, its width a literal or a handler field. Branch `i`
/// adds `i`, so the sum of 0..256 is 32640.
#[test]
fn par_256_branches_run_each_once() {
    for width in [ParWidth::Literal, ParWidth::Field] {
        let bin = Bin::build(&par_fanout_src(256, width), O2);
        for args in [&["--sequential-par"][..], &[]] {
            let text = String::from_utf8_lossy(&bin.run(Device::Sim, args).stdout).into_owned();
            assert!(
                text.starts_with("outcome: value 32640\n"),
                "{width:?} {args:?}: {text}"
            );
        }
    }
}

/// Decision 1370: a `par` wider than 256 branches ends the run `inconclusive` in the interpreter
/// (`Limit::Threads`) and natively, threaded or not, whether its width is a literal or a value.
#[test]
fn par_257_branches_inconclusive() {
    for width in [ParWidth::Literal, ParWidth::Field] {
        let src = par_fanout_src(257, width);
        let an = analysis(&src);
        let t = typed(&an);
        let mut paths = Paths::new(&t, Limits::default(), Events::Skip);
        let first = paths.next().expect("one path");
        assert!(
            matches!(
                first.result,
                RunResult::Inconclusive {
                    limit: interp::Limit::Threads,
                    ..
                }
            ),
            "{width:?}: {:?}",
            first.result
        );
        let bin = Bin::build(&src, O2);
        for args in [&["--sequential-par"][..], &[]] {
            let text = String::from_utf8_lossy(&bin.run(Device::Sim, args).stdout).into_owned();
            assert_eq!(
                text, "outcome: inconclusive (threads limit exhausted)\ntrace: \n",
                "{width:?} {args:?}"
            );
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum ParWidth {
    Literal,
    Field,
}

fn par_fanout_src(branches: usize, width: ParWidth) -> String {
    let n = match width {
        ParWidth::Literal => branches.to_string(),
        ParWidth::Field => "self.n".to_string(),
    };
    format!(
        "effect Fan {{ tail op fill() -> Int; }}\nhandler Fanout[th: Threads](out: Atomic[Int], n: Int) for Fan shared strict cross {{\n    tail fill() {{\n        par[th] i in 0..{n} {{\n            fetch_add(&self.out, i, SeqCst);\n        }};\n        atomic_load(&self.out, SeqCst)\n    }}\n}}\nfn main[th: Threads]() -> Int {{\n    with f = Fanout[th](atomic(0), {branches}) {{ f.fill() }}\n}}\n"
    )
}

/// A `par` inside `unsafe { }` in a handler's `finally` still marks the handler's frame shared,
/// so the `Open` executor driven from outside keeps it on one thread, as without `unsafe`.
#[test]
fn par_inside_unsafe_keeps_its_verdict() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus/accept/A-io-accept-field-operand.w");
    let src = std::fs::read_to_string(path).expect("read case");
    // The case's one `par` statement, wrapped in `unsafe { }`.
    let (open, close) = ("par[th] i in 0..2 {", "        };\n        loop {");
    assert!(
        src.matches(open).count() == 1 && src.matches(close).count() == 1,
        "the case's `par` moved"
    );
    let wrapped = (src.replacen(open, &format!("unsafe {{ {open}"), 1)).replacen(
        close,
        "        } };\n        loop {",
        1,
    );
    let blockers = |src: &str| {
        let an = analysis(src);
        let pars = native::emit_llvm(&typed(&an), EmitOpts::new(an.sources()))
            .expect("in slice")
            .pars;
        pars.into_iter().map(|p| p.blocker).collect::<Vec<_>>()
    };
    let plain = blockers(&src);
    assert_eq!(plain, vec![Some("Open".to_string())]);
    assert_eq!(blockers(&wrapped), plain);
}

/// A handler whose clause holds a `par` keeps it on one thread only for a handler outside it that
/// drives (`FnBuilder::note_par_handler`): one whose clauses all run in place is no drive,
/// whether `tail` or a `linear` clause ending in `resume` (decision 11020), while one holding its
/// continuation in a queue is named. Both run as the interpreter does.
#[test]
fn par_kept_on_one_thread_only_by_a_driving_handler() {
    let fan = r#"
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int]) for Fan shared strict cross {
    tail fill() { par[th] i in 0..2 { fetch_add(&self.out, i, SeqCst); }; atomic_load(&self.out, SeqCst) }
}
"#;
    for (label, outer, install, blocker) in [
        (
            "tail",
            "effect T { tail op t() -> Unit; }\nhandler F for T { tail t() { () } }",
            "F",
            None,
        ),
        (
            "linear, in place",
            "effect T { linear op t() -> Unit; }\nhandler F for T { linear t() cont k { resume k(()) } }",
            "F",
            None,
        ),
        (
            "linear, queued",
            "effect T { linear op t() -> Unit; }\nhandler F(mut q: Queue[Unit, linear]) for T {\n    linear t() cont k { push(self.q, k); let j = pop(self.q); resume j(()) }\n    finally { drop_empty(self.q) }\n}",
            "F(queue())",
            Some("F"),
        ),
    ] {
        let src = format!(
            "{fan}{outer}\nfn main[th: Threads]() -> Int {{ with f = {install} {{ with g = Fanout[th](atomic(0)) {{ f.t(); g.fill() }} }} }}\n"
        );
        let an = analysis(&src);
        let pars = native::emit_llvm(&typed(&an), EmitOpts::new(an.sources()))
            .expect("in slice")
            .pars;
        let got: Vec<_> = pars.into_iter().map(|p| p.blocker).collect();
        assert_eq!(got, vec![blocker.map(str::to_string)], "{label}");
        in_slice(label, &src);
    }
}

/// Destroying a `Box[_]` frees it through the `Free` serving the ambient region, never through
/// an inner `Free` handler serving a region of its own (both opt levels match the interpreter).
#[test]
fn ambient_box_skips_inner_free_differential() {
    all_in_slice(&[
        (
            "ambient-box-in-main",
            r#"
struct N: forget { x: Int }
handler Leak for Free { tail free(p: Mem[_]) { discard p; event("leak") } }
fn main[al: Alloc, fr: Free]() -> Int {
    let p: Box[_] N = new[al] N { x: 1 };
    with f = Leak { destroy p };
    0
}
"#,
        ),
        (
            "ambient-box-op-result",
            r#"
struct R: destruct { n: Int }
effect Mk { tail op mk() -> Box[_] R; }
handler H[al: Alloc] for Mk { tail mk() { new[al] R { n: 3 } } }
handler Leak for Free { tail free(p: Mem[_]) { discard p; event("leak") } }
fn go[fr: Free, e: Mk]() -> Int {
    let b = e.mk();
    let n = b.n;
    with f = Leak { destroy b };
    n
}
fn main[al: Alloc]() -> Int {
    let frame = arena[al]();
    let v = with frame {
        with e = H[frame.alloc] { go[frame.free, e]() }
    };
    destroy frame;
    v
}
"#,
        ),
    ]);
}

/// A struct without a `drop` block holding an `Rc` or an arena owner: its glue destroys the
/// field exactly once.
#[test]
fn glue_destroys_rc_and_arena_fields_once_differential() {
    all_in_slice(&[
        (
            "glue-rc-field",
            r#"
struct B: destruct { x: Int } drop { event("b") }
struct L: destruct { x: Int, b: Rc[home] B }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { rc[t.alloc](B { x: 1 }) };
    let c = rc_clone(&b);
    let l = L { x: 2, b: b };
    destroy[] l;
    event("mid");
    destroy[] c;
    destroy t
}
"#,
        ),
        (
            "glue-arena-field",
            r#"
struct P: forget { x: Int }
struct Hold: destruct { o: Arena, n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let v = with a { let b = new[a.alloc] P { x: 5 }; let n = b.x; forget b; n };
    let h = Hold { o: a, n: v };
    destroy h;
    v
}
"#,
        ),
    ]);
}

/// Where a native binary does its I/O (`WEIR_DEVICE`, decision 390).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Device {
    Sim,
    Uring,
    Epoll,
}

impl Device {
    fn name(self) -> &'static str {
        match self {
            Device::Sim => "sim",
            Device::Uring => "uring",
            Device::Epoll => "epoll",
        }
    }
}

/// Decision 390: the real I/O backends.
const REAL_BACKENDS: [Device; 2] = [Device::Uring, Device::Epoll];

/// Decision 390: whether `device`'s runs are skipped because the kernel refuses it. Only io_uring
/// may be refused (`common::uring_refused`), and skipping it needs `WEIR_ALLOW_NO_URING=1`;
/// without it a refusal fails the test.
fn refused(device: Device) -> bool {
    let refused = device == Device::Uring && common::uring_refused();
    if refused {
        common::skip_or_fail(common::ALLOW_NO_URING, "the kernel refused io_uring");
    }
    refused
}

const O0: BuildOpts = BuildOpts::O0;
const O2: BuildOpts = BuildOpts {
    opt: OptLevel::O2,
    ..BuildOpts::O0
};
const O2_TSAN: BuildOpts = BuildOpts {
    opt: OptLevel::O2,
    sanitizer: Some(Sanitizer::Thread),
    ..BuildOpts::O0
};

/// A native binary, in a scratch dir removed on drop.
struct Bin {
    _dir: Scratch,
    path: PathBuf,
}

impl Bin {
    fn compile(ir: &str, opts: BuildOpts) -> Bin {
        let dir = Scratch::new("native-bin");
        let path = dir.join("bin");
        native::compile_llvm(ir, &path, opts).expect("compile");
        Bin { _dir: dir, path }
    }

    /// `src` lowered and compiled with `opts`.
    fn build(src: &str, opts: BuildOpts) -> Bin {
        Bin::of(&analysis(src), opts)
    }

    /// `an` lowered and compiled with `opts`, its instructions chosen for `opts.target` as
    /// `weir build` chooses them (`native::target_isa`).
    fn of(an: &weir::Analysis, opts: BuildOpts) -> Bin {
        let ir = native::emit_llvm(
            &typed(an),
            EmitOpts {
                sanitizer: opts.sanitizer,
                isa: native::target_isa(opts.target).expect("the target's features"),
                target_features: opts.target.features,
                confine: opts.confine,
                ..EmitOpts::new(an.sources())
            },
        )
        .expect("inside the slice")
        .ir;
        Bin::compile(&ir, opts)
    }

    /// The binary on `device` with `--report` (its outcome and trace after its output), under
    /// `TSAN_OPTIONS=halt_on_error=1` when built with tsan.
    fn command(&self, device: Device, sanitizer: Option<Sanitizer>) -> Command {
        let mut c = Command::new(&self.path);
        c.env("WEIR_DEVICE", device.name())
            .envs(sanitizer.map(|_| ("TSAN_OPTIONS", "halt_on_error=1")))
            .rt(&["--report"]);
        c
    }

    /// The binary on `device` with `--report` and the runtime flags `flags`.
    fn run(&self, device: Device, flags: &[&str]) -> Output {
        (self.command(device, None).rt(flags))
            .output_within(RUN_LIMIT)
            .expect("run")
    }
}

/// Decision 4503: a binary's runtime flags are the environment variable `WEIR_RT`'s, never its
/// arguments, which are all the program's.
trait RtFlags {
    /// Appends `flags` to the `WEIR_RT` the command sets.
    fn rt(&mut self, flags: &[&str]) -> &mut Self;
}

impl RtFlags for Command {
    fn rt(&mut self, flags: &[&str]) -> &mut Self {
        let set = self
            .get_envs()
            .find(|(k, _)| *k == "WEIR_RT")
            .and_then(|(_, v)| v);
        let mut all: Vec<String> = set
            .map(|v| v.to_string_lossy().into_owned())
            .into_iter()
            .collect();
        all.extend(flags.iter().map(|f| f.to_string()));
        self.env("WEIR_RT", all.join(" "))
    }
}

/// Decision 390: a loopback port held for one test, replacing a fixture's literal one. A port
/// number alone is not enough: a port found free by binding `127.0.0.1:0` and closing is free for
/// every process again, so a concurrent test run's server or a client's local end could take it
/// before this test's server binds it (`EADDRINUSE`, value 98). `_held` is a socket bound to the
/// port with `SO_REUSEADDR` that never listens: the kernel picks no port with a bound socket for
/// another bind to port 0 or for a connect's local end, while the server under test, which binds
/// with `SO_REUSEADDR` too (`listen_on` in `src/native/rt_dev.c`), may listen on it.
struct Port {
    n: u16,
    _held: std::os::fd::OwnedFd,
}

/// A held loopback port; see `Port`.
fn reserve_port() -> Port {
    let (held, n) = bind_loopback(0).unwrap_or_else(|e| panic!("hold a loopback port: {e}"));
    Port { n, _held: held }
}

/// A socket bound to `127.0.0.1:port` with `SO_REUSEADDR` that never listens, and the port it is
/// bound to (the kernel's pick for 0). The bind fails `EADDRINUSE` while a socket listens on the
/// port and succeeds beside sockets that are only bound, such as a `Port`'s.
fn bind_loopback(port: u16) -> std::io::Result<(std::os::fd::OwnedFd, u16)> {
    use std::ffi::{c_int, c_uint, c_void};
    use std::io::Error;
    use std::os::fd::{FromRawFd, OwnedFd};
    #[repr(C)]
    struct SockaddrIn {
        family: u16,
        port: [u8; 2],
        addr: [u8; 4],
        zero: [u8; 8],
    }
    unsafe extern "C" {
        fn socket(domain: c_int, ty: c_int, protocol: c_int) -> c_int;
        fn setsockopt(fd: c_int, level: c_int, name: c_int, v: *const c_void, n: c_uint) -> c_int;
        fn bind(fd: c_int, addr: *const SockaddrIn, n: c_uint) -> c_int;
        fn getsockname(fd: c_int, addr: *mut SockaddrIn, n: *mut c_uint) -> c_int;
    }
    const AF_INET: c_int = 2;
    const SOCK_STREAM: c_int = 1;
    const SOCK_CLOEXEC: c_int = 0o2000000;
    const SOL_SOCKET: c_int = 1;
    const SO_REUSEADDR: c_int = 2;
    let ok = |r: c_int| (r >= 0).then_some(r).ok_or_else(Error::last_os_error);
    // SAFETY: plain socket calls on a descriptor this function owns, with buffers of the sizes
    // passed.
    unsafe {
        let fd = ok(socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0))?;
        let bound = OwnedFd::from_raw_fd(fd);
        let one: c_int = 1;
        let (opt, size) = ((&raw const one).cast(), size_of::<c_int>() as c_uint);
        ok(setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, opt, size))?;
        let mut sa = SockaddrIn {
            family: AF_INET as u16,
            port: port.to_be_bytes(),
            addr: [127, 0, 0, 1],
            zero: [0; 8],
        };
        let mut len = size_of::<SockaddrIn>() as c_uint;
        ok(bind(fd, &sa, len))?;
        ok(getsockname(fd, &mut sa, &mut len))?;
        Ok((bound, u16::from_be_bytes(sa.port)))
    }
}

/// Decision 390: a fixture's source with its literal port `from` replaced by `port`.
fn with_port(src: &str, from: &str, port: &Port) -> String {
    src.replace(from, &port.n.to_string())
}

/// Decision 390: runs `bin` `runs` times on each real backend (a refused io_uring is skipped) and
/// checks that each run exits with the status its outcome names with empty stderr, and stdout
/// starting with `want`.
fn run_real_backends(
    bin: &Bin,
    sanitizer: Option<Sanitizer>,
    args: &[&str],
    runs: usize,
    want: &str,
) {
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for i in 0..runs {
            let out = (bin.command(device, sanitizer).rt(args))
                .output_within(RUN_LIMIT)
                .expect("run");
            let got = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.code() == native::report_status(&got)
                    && out.stderr.is_empty()
                    && got.starts_with(want),
                "{device:?} run {i} ({}): got:\n{got}{}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

/// Decision 4134: runs `bin` once on each real backend (a refused io_uring is skipped) with
/// program arguments `args` and environment `envs`, in a fresh directory `prepare` fills, its
/// working directory; each run prints exactly `want` with empty stderr and exits with the status
/// its outcome names (`native::report_status`), and `after` checks the directory the run left.
fn run_real_backends_in(
    bin: &Bin,
    args: &[&std::ffi::OsStr],
    envs: &[(&str, &str)],
    prepare: impl Fn(&Path),
    want: &str,
    after: impl Fn(&Path),
) {
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let dir = Scratch::new("native-cwd");
        prepare(dir.path());
        let out = (bin
            .command(device, None)
            .args(args)
            .envs(envs.iter().copied()))
        .current_dir(dir.path())
        .output_within(RUN_LIMIT)
        .expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.code() == native::report_status(want)
                && out.stderr.is_empty()
                && got == want,
            "{device:?} ({}): got:\n{got}{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        after(dir.path());
    }
}

/// The loopback fixture on `port` with `requests` requests per connection (`requests()`'s body).
fn loopback_src(port: &Port, requests: u32) -> String {
    with_port(include_str!("native/loopback_fanout.w"), "8081", port).replace(
        "fn requests() -> Int { 1 }",
        &format!("fn requests() -> Int {{ {requests} }}"),
    )
}

/// Decision 390 (a) and (c), 393: `accept_connections`-style per-connection tasks serve 100
/// concurrent loopback clients, each a task of the same program, on two device workers over real
/// sockets, on each real backend, threaded and under `--sequential-par` (serialised threads, each
/// releasing the run token while it waits on the kernel).
///
/// The allocation counts are taken on the deterministic schedule (`alloc_count`:
/// `--sequential-par`), where the table has one shard: a freed slot is reused before the slot
/// array grows, and one thread at a time grows it. There the simulator counts the same every run,
/// equal at `-O0` and `-O2`. Each real backend, whose completions come in the kernel's order,
/// counts within the slot table's growth bound of the simulator: a slot in use belongs to a live
/// task, and the array grows by a chunk (one `alloc` each, `slot_grow` in rt.c) where its length
/// passes 8, 16, 32, …, so a peak that crosses a power of two adds one growth. Both counts are the
/// same at 1 and 4 requests per connection, so no allocation scales with requests. A threaded
/// run's count is its schedule's, so it is not compared (decision 7329): each thread keeps its own
/// free slots, and two threads that find the array full at once each take a chunk, one giving its
/// back.
#[test]
fn loopback_fanout_real_backends() {
    // 100 clients and 100 serving tasks, plus the acceptor chain's two live tasks.
    const LIVE_TASKS: u64 = 2 * 100 + 2;
    let slack = slot_growths(LIVE_TASKS) - slot_growths(1);
    let port = reserve_port();
    let builds = [(1, O2), (1, O0), (4, O2), (4, O0)];
    let bins = common::par_map(&builds, |&(requests, opts)| {
        Bin::build(&loopback_src(&port, requests), opts)
    });
    let one = &bins[0];
    run_real_backends(one, None, &[], 3, "outcome: value 100\n");
    run_real_backends(one, None, &["--sequential-par"], 3, "outcome: value 100\n");
    let mut sim_counts = Vec::new();
    for (requests, bins) in [1, 4].into_iter().zip(bins.chunks(2)) {
        let (bin, bin0) = (&bins[0], &bins[1]);
        let sim = alloc_count(bin, Device::Sim, requests).expect("the simulator runs");
        assert_eq!(
            alloc_count(bin0, Device::Sim, requests),
            Some(sim),
            "sim allocation count differs between -O0 and -O2"
        );
        for device in REAL_BACKENDS {
            if let Some(m) = alloc_count(bin, device, requests) {
                assert!(
                    m.abs_diff(sim) <= slack,
                    "{device:?} allocates {m} at {requests} requests per connection, sim {sim}; \
                     the slot table's growth bound is {slack}"
                );
            }
        }
        sim_counts.push(sim);
    }
    assert!(
        sim_counts[1].abs_diff(sim_counts[0]) <= slack,
        "allocations grow with requests per connection: {sim_counts:?} at 1 and 4"
    );
}

/// Decision 390 (iii): the loopback fixture built `--tsan` reports no race on either real backend.
#[test]
fn loopback_fanout_tsan() {
    if tsan_skipped() {
        return;
    }
    let port = reserve_port();
    let bin = Bin::build(&loopback_src(&port, 1), O2_TSAN);
    run_real_backends(
        &bin,
        Some(Sanitizer::Thread),
        &[],
        3,
        "outcome: value 100\n",
    );
}

/// Decision 1764: a table whose `Reactor` ops are on a worker's ring and whose `Loopback` ops are
/// on the simulated network completes each as its own device does (`tests/native/mixed_devices.w`),
/// on each real backend, threaded and under `--sequential-par`, and TSan reports no race.
#[test]
fn mixed_devices_real_backends() {
    let src = include_str!("native/mixed_devices.w");
    let bin = Bin::build(src, O2);
    let want = "outcome: value 1011\n";
    run_real_backends(&bin, None, &[], 3, want);
    run_real_backends(&bin, None, &["--sequential-par"], 3, want);
    if !tsan_skipped() {
        let bin = Bin::build(src, O2_TSAN);
        run_real_backends(&bin, Some(Sanitizer::Thread), &[], 3, want);
    }
}

/// Decision 3792: a reaper whose table a sibling emptied answers 0 instead of waiting on it. On
/// `mixed_devices.w` the interpreter's path with preemptions at choices 56 and 64 (55 and 63
/// before the `par`'s start was a choice, decision 6620), one of the 162 of 28,003 sleep-set
/// paths that ended `inconclusive: deadlock` before, ends in the outcome, and the simulated
/// device, threaded and serialised, returns it every run.
#[test]
fn mixed_devices_reaper_wakes_on_empty_table() {
    let src = include_str!("native/mixed_devices.w");
    let an = analysis(src);
    let t = typed(&an);
    let forced: Vec<bool> = (0..65).map(|i| i == 56 || i == 64).collect();
    let path = Traced::run(&t, Limits::default(), &forced, Events::Skip);
    assert_eq!(
        path.head().as_deref(),
        Some("outcome: value 1011"),
        "{:?}",
        path.result
    );
    let bin = Bin::build(src, O2);
    for args in [&[][..], &["--sequential-par"]] {
        for _ in 0..20 {
            let out = bin.run(Device::Sim, args);
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                "outcome: value 1011\ntrace: \n",
                "{args:?}"
            );
        }
    }
}

/// Decision 5405: on the simulated device a positive `op_timeout` under `sys_run` or `sys_run_in`
/// waits until no thread but sleepers can run, the interpreter's `Sleep` (decision 5394), so a
/// ticker sleeping in a loop lets its siblings run and cancel it (it kept the run token forever
/// under `--sequential-par`), and sleepers wake in deadline order; threaded too, where the last
/// running thread that blocks or ends makes the earliest sleep due, and the clock ends at the
/// latest deadline, not the delays' sum (decision 11795); sleepers and table timers fall due in
/// one deadline order, a timer due first completed with no reap (decision 11797). Every run,
/// both modes.
#[test]
fn sim_sleeps_wait_their_turn() {
    // `false`: threaded, the order is the threads' and only an outcome is pinned, as when a
    // sleeper woken at 1 µs races the reaper of a 5 µs timer for its rank on a real backend.
    for (src, want, threaded_exact) in [
        (
            include_str!("corpus/accept/A-io-sys-run-in-timer-waits.w"),
            "outcome: value 7\ntrace: \n",
            true,
        ),
        (
            include_str!("corpus/accept/A-io-sys-run-sleepers-wake-in-deadline-order.w"),
            "outcome: value 201\ntrace: \n",
            true,
        ),
        (
            include_str!("native/sleepers_clock.w"),
            "outcome: value 3000201\ntrace: \n",
            true,
        ),
        (
            include_str!("corpus/accept/A-io-sleeper-timer-deadline-order.w"),
            "outcome: value 1000132\ntrace: \n",
            true,
        ),
        (
            include_str!("corpus/accept/A-io-timer-waits-for-sleeper.w"),
            "outcome: value 500021\ntrace: \n",
            false,
        ),
        (
            include_str!("corpus/accept/A-io-sleepers-blocked-fire-timer.w"),
            "outcome: value 2000321\ntrace: \n",
            true,
        ),
        (
            include_str!("corpus/accept/A-io-sleep-alone-fires-timer.w"),
            "outcome: value 0\ntrace: \n",
            true,
        ),
        (
            include_str!("native/sleeper_readied_stops.w"),
            "outcome: value 100050\ntrace: \n",
            true,
        ),
        (
            include_str!("native/branch_end_fires_timer.w"),
            "outcome: value 1000111\ntrace: \n",
            true,
        ),
        (
            include_str!("native/sleepers_sixteen.w"),
            "outcome: value 1251032\ntrace: \n",
            false,
        ),
        (
            include_str!("native/sleepers_forty.w"),
            "outcome: value 8782080\ntrace: \n",
            false,
        ),
        (
            include_str!("native/timers_before_sleeper.w"),
            "outcome: value 0\ntrace: C, B, A\n",
            true,
        ),
    ] {
        let bin = Bin::build(src, O2);
        for args in [&[][..], &["--sequential-par"]] {
            for _ in 0..50 {
                let out = bin.run(Device::Sim, args);
                let got = String::from_utf8_lossy(&out.stdout);
                if threaded_exact || !args.is_empty() {
                    assert_eq!(got, want, "{args:?}");
                } else {
                    assert!(got.starts_with("outcome: value "), "{args:?}: {got}");
                }
            }
        }
    }
}

/// Table growths (each one allocation, rt.c's `slot_grow`) to hold `n` live slots: capacities 8,
/// 16, 32, ….
fn slot_growths(n: u64) -> u64 {
    let (mut cap, mut growths) = (0u64, 0u64);
    while cap < n {
        cap = if cap == 0 { 8 } else { cap * 2 };
        growths += 1;
    }
    growths
}

/// The allocation count of an `--alloc-count-file` (`<allocations> <live root-heap blocks>`).
fn alloc_field(text: &str) -> Option<u64> {
    text.split_whitespace().next()?.parse().ok()
}

/// Decision 393: runs `bin` on `device` on the deterministic schedule (`--sequential-par`, where
/// a table has one shard and one thread grows it at a time; decision 7329) and returns its
/// allocation count, or `None` when the kernel refused io_uring. The run must print
/// `100 × requests`.
fn alloc_count(bin: &Bin, device: Device, requests: u32) -> Option<u64> {
    if refused(device) {
        return None;
    }
    let dir = Scratch::new("native-allocs");
    let file = dir.join("allocs");
    let out = (bin.command(device, None).rt(&[
        "--sequential-par",
        "--alloc-count-file",
        &file.to_string_lossy(),
    ]))
    .output_within(RUN_LIMIT)
    .expect("run");
    let got = String::from_utf8_lossy(&out.stdout);
    let want = format!("outcome: value {}\n", 100 * requests);
    assert!(
        out.status.success() && out.stderr.is_empty() && got.starts_with(&want),
        "{device:?}: got:\n{got}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = std::fs::read_to_string(&file).expect("allocation count written");
    Some(alloc_field(&text).expect("allocation count"))
}

/// A server process's run on a backend thread.
type Server = std::thread::JoinHandle<std::io::Result<Output>>;

/// Decision 390 (c): runs `bin` as a server on each real backend while `clients` talks to it,
/// and checks that the clients succeed and the server exits 0 by itself with empty stderr and
/// stdout starting with `want`. What the clients hold (their connections) lives until the server
/// exits. A refused io_uring is skipped.
fn serve_real_backends<T>(bin: &Bin, want: &str, clients: impl Fn(&Server) -> Result<T, String>) {
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let server = {
            let mut cmd = bin.command(device, None);
            std::thread::spawn(move || cmd.output_within(RUN_LIMIT))
        };
        let talked = clients(&server);
        let out = server.join().expect("server thread").expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        assert!(
            talked.is_ok()
                && out.status.success()
                && out.stderr.is_empty()
                && got.starts_with(want),
            "{device:?}: clients {:?}, server {}:\n{got}{}",
            talked.err(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Decision 390 (c): a server runs as its own process on each real backend and serves two
/// connections from this test's `TcpStream`s. Each echoes the byte it was sent, and the server
/// exits by itself with `outcome: value 0`.
#[test]
fn serve_external_client_real_backends() {
    let port = reserve_port();
    let bin = Bin::build(
        &with_port(include_str!("native/serve_external.w"), "8082", &port),
        O2,
    );
    serve_real_backends(&bin, "outcome: value 0\n", |server| {
        echo_two_clients(port.n, server)
    });
}

/// Decision 394 (1): 128 `par` branches each block in `accept` (a `sys_run`) on their own thread,
/// and each thread then needs no device worker. The clients connect from this test; each of the
/// 128 accepts must succeed, so `main` returns 128 on each real backend.
#[test]
fn sys_run_pool_128_threads_real_backends() {
    let port = reserve_port();
    let bin = Bin::build(
        &with_port(include_str!("native/sys_pool.w"), "18931", &port),
        O2,
    );
    serve_real_backends(&bin, "outcome: value 128\n", |server| {
        (0..128)
            .map(|i| connect_when_listening(port.n, server).map_err(|e| format!("client {i}: {e}")))
            .collect::<Result<Vec<TcpStream>, _>>()
    });
}

/// Decision 4420: `std::sync::Notify::notify_all` wakes 200 tasks parked under `Blocking`, and
/// each woken task then holds its thread (blocking sleeps of 1 ms) until every task has started
/// or 30 s have passed (a lost wake never arrives; a saturated host has taken over 3 s to start
/// them all); the program answers how many timed out. Woken tasks are queued on the
/// waker's shard and taken, in batches, by the sleepers its pushes chose. A task left on the
/// queue of a thread that holds it can start only if another thread takes it, so a lost or
/// deferred wake times every task out. NewbieChat's C4 (Blocking slow at 24 or more watchers)
/// was not one: its stale rounds came from a backup reused across runs, and its slow rounds
/// from the program's own unbounded wake loop. This guards the property the report doubted, on
/// both backends, and built `--tsan`, where no race is reported (decision 4585).
#[test]
fn notify_all_reaches_free_threads_real_backends() {
    let src = "use std::net::{Net, Blocking};
use std::sync::{Notify};

const W: Int = 200;
const LIMIT: Int = 30000000000;

fn waiter(n: &Notify, waiting: &Atomic<Int>, started: &Atomic<Int>, woke_at: &Atomic<Int>, stuck: &Atomic<Int>) with
    Net,
    Lock,
    Alloc,
    Panic,
{
    let _ = waiting.fetch_add(1, SeqCst);
    n.notified();
    let _ = started.fetch_add(1, SeqCst);
    while started.load(SeqCst) < W && now() - woke_at.load(SeqCst) < LIMIT { sleep(1000000) };
    if started.load(SeqCst) < W { let _ = stuck.fetch_add(1, SeqCst); };
}

// Notifies once every waiter is counted, and again each millisecond until every one has started
// (a waiter counts itself before it queues its key) or the limit passes.
fn setter(n: &Notify, waiting: &Atomic<Int>, started: &Atomic<Int>, woke_at: &Atomic<Int>) with
    Net,
    Lock,
    Panic,
{
    while waiting.load(SeqCst) < W { sleep(1000000) };
    woke_at.store(now(), SeqCst);
    while started.load(SeqCst) < W && now() - woke_at.load(SeqCst) < LIMIT {
        n.notify_all();
        sleep(1000000)
    }
}

fn main() -> Int with Alloc, Lock, Reactor, Sys, Threads, Panic {
    let n = Notify::new();
    let waiting = atomic(0);
    let started = atomic(0);
    let woke_at = atomic(0);
    let stuck = atomic(0);
    with Blocking(slots(), atomic(false)) {
        for i in 0..W {
            spawn(|| waiter(&n, &waiting, &started, &woke_at, &stuck))
        };
        spawn(|| setter(&n, &waiting, &started, &woke_at))
    };
    stuck.load(SeqCst)
}
";
    let dir = Scratch::new("native-notify-all");
    let file = dir.join("waiters.weir");
    std::fs::write(&file, src).expect("write waiters.weir");
    let an = file_analysis(&file, src);
    run_real_backends(&Bin::of(&an, O2), None, &[], 3, "outcome: value 0\n");
    if tsan_skipped() {
        return;
    }
    let tsan = Bin::of(&an, O2_TSAN);
    run_real_backends(&tsan, Some(Sanitizer::Thread), &[], 3, "outcome: value 0\n");
}

/// Decision 560: device operands at the edges of their domain (`read_at`/`write_at`
/// offsets at and past `i64::MAX`, port 0, a backlog of 0, an address a listener holds or none
/// has, poll masks with no or foreign bits, a `how` of 3, a `peer` of 2, a short address record)
/// and positional ops on a socket, each submitted through a slot so the real backends run it on
/// their worker, and the addresses `op_sockname` reads back of a listener and both ends of a
/// connection (systems.md §27.7). The interpreter, the simulator and each real backend answer
/// every one alike (`device_edges.w` traces the checks that fail), and the file `f` it makes
/// beneath its working directory keeps the bytes the in-range write put at offset 0.
#[test]
fn device_operand_edges_real_backends() {
    let port = reserve_port();
    let src = with_port(include_str!("native/device_edges.w"), "18411", &port);
    let inside = in_slice("device_edges.w", &src);
    let bin = Bin::compile(&inside.ir, O2);
    let want = "outcome: value 0\ntrace: \n";
    assert_eq!(
        String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout),
        want
    );
    run_real_backends_in(
        &bin,
        &[],
        &[],
        |_| {},
        want,
        |dir| {
            assert_eq!(std::fs::read(dir.join("f")).expect("the file"), b"AB");
        },
    );
}

/// Systems.md §27.7 as Linux's TCP answers (`native/shutdown.w`; the step-1 review's points 1, 2,
/// 7 and 8): after a read shutdown an empty inbox reads end of file at once and a byte the peer
/// sends later is still read; data reaching an end shut both ways resets the connection
/// (`ECONNRESET` to it, `EPIPE` to the sender's next send, `ENOTCONN` to the sender's peer name
/// and shutdown); a listener's write shutdown answers 0 and its read shutdown stops it; a listen on
/// a connection's own port is `EADDRINUSE`. The interpreter, the simulator (rt.c) and each real
/// backend print the same checks.
#[test]
fn shutdown_real_backends() {
    let inside = in_slice("shutdown.w", include_str!("native/shutdown.w"));
    let bin = Bin::compile(&inside.ir, O0);
    let sim = String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout).into_owned();
    assert!(
        sim.starts_with("outcome: value 0\ntrace: port picked, ") && !sim.contains("wrong"),
        "{sim}"
    );
    run_real_backends_in(&bin, &[], &[], |_| {}, &sim, |_| {});
}

/// The counts `native/park_stress.w` answers: rounds whose park and wake disagree (a lost or a
/// doubled completion), then rounds woken in flight (11), before the park's submit (21), and
/// after its timer (22).
fn park_counts(out: &Output) -> [u64; 4] {
    let v = report_value(out);
    [
        v / 1_000_000_000_000,
        v / 100_000_000 % 10_000,
        v / 10_000 % 10_000,
        v % 10_000,
    ]
}

/// Systems.md §27.6 on real threads (`native/park_stress.w`): 500 rounds of a timed park whose
/// key a second task wakes after a random 0 to 4.2 ms, on a two-worker executor shaped so the
/// waker runs on the other worker than the park's timer, every wake crossing workers through the
/// owner's cancel queue (`park_wake`; before decision 11703 every wake came from the owner's own
/// thread). Every round completes its park and its wake exactly once with answers R-Device
/// clause 6 allows (a wake answering `true` beside a park answering `false`, or a count off, is a
/// bad round): on the simulator, threaded (until decision 11523 one run in about 20 ended
/// `inconclusive (deadlock)` there, a worker left asleep in `slot_next` with ops in flight); on
/// io_uring and epoll racing a 2 ms timer, where the wake both wins and loses; on both parked for
/// 10^15 ns, where only the wake completes the park, so a woken park whose timer was left armed
/// would hang the run; and built `--tsan` on both, where no race is reported.
#[test]
fn park_timeout_real_backends() {
    let src = include_str!("native/park_stress.w");
    let deadline = "fn deadline() -> Int { 2000000 }";
    assert!(src.contains(deadline), "the program names its deadline");
    let long = src.replace(deadline, "fn deadline() -> Int { 1000000000000000 }");
    let (bin, long_bin) = (Bin::build(src, O2), Bin::build(&long, O2));
    for b in [&bin, &long_bin] {
        let [bad, woke, early, late] = park_counts(&b.run(Device::Sim, &[]));
        assert!(bad == 0 && woke + early + late == 500, "the simulator");
    }
    let tsan = (!tsan_skipped()).then(|| Bin::build(src, O2_TSAN));
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let [bad, woke, early, late] = park_counts(&bin.run(device, &[]));
        assert!(
            bad == 0 && woke + early + late == 500 && woke > 0 && late > 0,
            "{device:?}: bad {bad}, woken {woke}, before {early}, timer first {late}"
        );
        let [bad, woke, early, late] = park_counts(&long_bin.run(device, &[]));
        assert!(
            bad == 0 && woke + early == 500 && late == 0,
            "{device:?} parked 10^15 ns: bad {bad}, woken {woke}, before {early}, timer first {late}"
        );
        if let Some(tsan) = &tsan {
            let out = (tsan.command(device, Some(Sanitizer::Thread)))
                .output_within(RUN_LIMIT)
                .expect("run");
            assert!(
                out.status.success() && out.stderr.is_empty(),
                "{device:?} --tsan: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let [bad, ..] = park_counts(&out);
            assert_eq!(bad, 0, "{device:?} --tsan");
        }
    }
}

/// The value a `--report` run answers, or a panic naming what it printed.
fn report_value(out: &Output) -> u64 {
    let got = String::from_utf8_lossy(&out.stdout);
    (got.strip_prefix("outcome: value "))
        .and_then(|r| r.lines().next()?.parse().ok())
        .unwrap_or_else(|| panic!("got:\n{got}{}", String::from_utf8_lossy(&out.stderr)))
}

/// Decision 11700: a cancel queued for a key whose op then completes dies with the key
/// (`tests/native/cancel_key_reuse.w`). A timed park woken from another worker while its owner sat
/// between issuing the queued cancels and applying the park's timer completion left the park's
/// cancel listed past the key's free, and the next drain issued it against the owner's next op on
/// the reused key: a poll answered `Err(ECANCELED)` (125), which no interpreter path gives (on one
/// round each ends `value 0` or `value 1`). `WEIR_RT=--stress-drain-us 50` widens that window: before
/// the fix 81 to 101 of 200 rounds on io_uring and 6 to 8 on epoll answered so, after it none.
/// Built `--tsan` too, where no race is reported.
#[test]
fn queued_cancel_dies_with_its_key_real_backends() {
    let src = include_str!("native/cancel_key_reuse.w");
    let rounds = "fn rounds() -> Int { 200 }";
    assert!(src.contains(rounds), "the program names its rounds");
    let an = analysis(&src.replace(rounds, "fn rounds() -> Int { 1 }"));
    let t = typed(&an);
    let mut paths = Paths::new(&t, Limits::default(), Events::Skip).take(PAR_MAX_PATHS);
    assert!(
        paths.next().is_some()
            && paths.all(|p| {
                matches!(&p.result, RunResult::Outcome { outcome: interp::Outcome::Value(v), .. } if v == "0" || v == "1")
            }),
        "every interleaving ends value 0 or 1"
    );
    let bin = Bin::build(src, O2);
    let tsan = (!tsan_skipped()).then(|| Bin::build(src, O2_TSAN));
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for i in 0..2 {
            let out = (bin.command(device, None).rt(&["--stress-drain-us", "50"]))
                .output_within(RUN_LIMIT)
                .expect("run");
            let v = report_value(&out);
            assert!(
                v < 1_000_000,
                "{device:?} run {i}: {} polls cut short by a stale cancel, {} failed otherwise",
                v / 1_000_000_000,
                v / 1_000_000 % 1000
            );
        }
        if let Some(tsan) = &tsan {
            let out = (tsan.command(device, Some(Sanitizer::Thread)))
                .rt(&["--stress-drain-us", "50"])
                .output_within(RUN_LIMIT)
                .expect("run");
            assert!(
                out.status.success() && out.stderr.is_empty(),
                "{device:?} --tsan: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(report_value(&out) < 1_000_000, "{device:?} --tsan");
        }
    }
}

/// Decisions 14670 and 14671 (round r14500): a scope's cancel against its tasks' parks and joins
/// on `Pool`'s four workers (`tests/native/scope_cancel_stress.weir`), 3000 rounds of each mode,
/// with a task always ready so the pool's sweep never ends a task the cancel missed: `park`, the
/// cancel racing two tasks' starts and parks (a key in a re-check loop, `Notify::notified`); `walk`,
/// the cancel's walk meeting inner scopes joined, closed and reopened while two tasks churn scopes
/// of their own, whose tasks a walk acting on a reused group slot would cancel (the review of
/// f32577a64: before the group's close took the runtime lock). On the simulator and each real
/// backend every round ends and no churned task is cancelled; built `--tsan`, once a mode on
/// each, no race is reported.
#[test]
fn scope_cancel_stress_real_backends() {
    let src = include_str!("native/scope_cancel_stress.weir");
    let at = "fn mode() -> Int {\n    0\n}";
    assert!(src.contains(at), "the program names its mode");
    let want = "outcome: value 3000\n";
    let tsan = !tsan_skipped();
    for mode in [0, 1] {
        let an =
            surface_analysis(&src.replace(at, &format!("fn mode() -> Int {{\n    {mode}\n}}")));
        let bin = Bin::of(&an, O2);
        let out = bin.run(Device::Sim, &[]);
        assert!(
            String::from_utf8_lossy(&out.stdout).starts_with(want),
            "mode {mode} on Sim: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        run_real_backends(&bin, None, &[], 2, want);
        if tsan {
            run_real_backends(
                &Bin::of(&an, O2_TSAN),
                Some(Sanitizer::Thread),
                &[],
                1,
                want,
            );
        }
    }
}

/// `src` with its `fn mode() -> Int { 0 }` answering `mode`.
fn with_mode(src: &str, mode: u32) -> String {
    let at = "fn mode() -> Int { 0 }";
    assert!(src.contains(at), "the program names its mode");
    src.replace(at, &format!("fn mode() -> Int {{ {mode} }}"))
}

/// Decision 6760: a completed op's continuation keeps its completion until it is driven, however
/// often its executor parks it again first (`tests/native/parked_completion.w`): resumed, its
/// perform site reads the completion (rt.c `slot_take` used to hand it to the taking thread
/// alone, so a second take read `Ok(Fd 0)`); cancelled, the run halts as the interpreter's does
/// (R-Device clause 7; natively it unwound the body, a made `Fd` leaked). Interpreted, on the
/// simulator and on each real backend.
#[test]
fn parked_completion_stays_with_its_continuation() {
    let halt = "outcome: halt \"cancel of a completed op's continuation\"\ntrace: \n";
    let cases = [(0, "outcome: value 1\ntrace: \n"), (1, halt), (2, halt)];
    for (mode, want) in cases {
        let src = with_mode(include_str!("native/parked_completion.w"), mode);
        let inside = in_slice(&format!("parked_completion.w mode {mode}"), &src);
        let bin = Bin::compile(&inside.ir, O2);
        let out = bin.run(Device::Sim, &[]);
        let got = String::from_utf8_lossy(&out.stdout);
        assert_eq!(got, want, "mode {mode}");
        assert_eq!(
            out.status.code(),
            native::report_status(want),
            "mode {mode}"
        );
        run_real_backends_in(&bin, &[], &[], |_| {}, want, |_| {});
    }
}

/// Decision 6760: completions held across other takes (`tests/native/held_completions.w`): two
/// tasks' continuations parked again on two threads, so another thread may take one, and held
/// in a `Queue` across the next take on one thread. Each task closes the descriptor its own
/// `cwd` made (natively a perform site read the last completion its thread took, or none).
/// Interpreted, on the simulator, on each real backend, and built `--tsan` on threads.
#[test]
fn held_completions_cross_takes_and_threads() {
    let want = "outcome: value 2\ntrace: \n";
    for mode in [0, 1] {
        let src = with_mode(include_str!("native/held_completions.w"), mode);
        let inside = in_slice(&format!("held_completions.w mode {mode}"), &src);
        let bin = Bin::compile(&inside.ir, O2);
        for i in 0..3 {
            let out = bin.run(Device::Sim, &[]);
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                want,
                "mode {mode} run {i}"
            );
        }
        run_real_backends(&bin, None, &[], 3, want);
        if mode == 0 && !tsan_skipped() {
            let tsan = Bin::build(&src, O2_TSAN);
            for i in 0..3 {
                let out = (tsan.command(Device::Sim, Some(Sanitizer::Thread)))
                    .output_within(RUN_LIMIT)
                    .expect("run");
                assert!(
                    out.status.success() && out.stderr.is_empty(),
                    "tsan run {i}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(String::from_utf8_lossy(&out.stdout), want, "tsan run {i}");
            }
            run_real_backends(&tsan, Some(Sanitizer::Thread), &[], 3, want);
        }
    }
}

/// A listener bound to `0.0.0.0` on a port of the kernel's ephemeral range (`reserve_port`) takes
/// a connection made to `127.0.0.1` and echoes its byte, and once it is closed a connect to the
/// port is refused on `127.0.0.1` and on `127.0.0.2` (`tests/native/listen_any.w`): `value 7`
/// with an empty trace interpreted and on the simulator (the differential), and over real
/// sockets on each real backend.
#[test]
fn listen_any_serves_loopback_real_backends() {
    let port = reserve_port();
    let src = with_port(include_str!("native/listen_any.w"), "8084", &port);
    let inside = in_slice("listen_any.w", &src);
    let bin = Bin::compile(&inside.ir, O2);
    run_real_backends(&bin, None, &[], 5, "outcome: value 7\ntrace: \n");
}

/// Decision 4336: `sys_run(op_getrandom(b))` on the simulator writes the interpreter's stream
/// (the differential), and on each real backend getrandom(2)'s bytes: a draw of 64 KiB, past one
/// call's 256-byte guarantee, and one of 8, answered as one `Int`, differ from the simulator's and
/// from one run to the next.
#[test]
fn getrandom_real_backends() {
    let src = "fn main[sy: Sys]() -> Int {
    let big: Array[65536] u8 = array_repeat(0u8, 65536);
    let w: Array[8] u8 = array_repeat(0u8, 8);
    sys_run[sy](op_getrandom(array_view_mut(&mut big)));
    sys_run[sy](op_getrandom(array_view_mut(&mut w)));
    let x = bit_xor(load_le<u64>(array_view(&big), 0), load_le<u64>(array_view(&big), 65528));
    wrap<u64, Int>(bit_xor(x, load_le<u64>(array_view(&w), 0)))
}
";
    let bin = Bin::compile(&in_slice("getrandom", src).ir, O2);
    let value = |device: Device| {
        let out = bin.run(device, &[]);
        let got = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{device:?}: got:\n{got}{}",
            String::from_utf8_lossy(&out.stderr)
        );
        got
    };
    let sim = value(Device::Sim);
    assert_eq!(sim, value(Device::Sim), "the simulator's stream is fixed");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let (a, b) = (value(device), value(device));
        assert!(
            a != b && a != sim && b != sim,
            "{device:?}: {a}, then {b}; the simulator {sim}"
        );
    }
}

/// Decision 390 (c): two connections to the server on `port`, each sending one byte and checking
/// its echo.
fn echo_two_clients(port: u16, server: &Server) -> Result<(), String> {
    use std::io::{Read, Write};
    for i in 0..2 {
        let mut s = connect_when_listening(port, server).map_err(|e| format!("client {i}: {e}"))?;
        let timeout = Some(Duration::from_secs(120));
        s.set_read_timeout(timeout).map_err(|e| e.to_string())?;
        s.set_write_timeout(timeout).map_err(|e| e.to_string())?;
        s.write_all(&[7])
            .map_err(|e| format!("client {i}: send: {e}"))?;
        let mut echo = [0u8];
        s.read_exact(&mut echo)
            .map_err(|e| format!("client {i}: recv: {e}"))?;
        if echo[0] != 7 {
            return Err(format!("client {i}: echoed {}, expected 7", echo[0]));
        }
    }
    Ok(())
}

/// Calls `f` every 10 ms until it answers, for at most 120 s, which a hang alone passes on a
/// loaded host; then the error is `what` timed out.
fn poll<T>(what: &str, mut f: impl FnMut() -> Option<Result<T, String>>) -> Result<T, String> {
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        if let Some(r) = f() {
            return r;
        }
        if Instant::now() >= deadline {
            return Err(format!("{what}: no answer within 120s"));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// Decision 390 (c): connects to the server on `port`, retrying until it listens. A server that
/// exits first is an error.
fn connect_when_listening(port: u16, server: &Server) -> Result<TcpStream, String> {
    poll("connect", || {
        match TcpStream::connect(("127.0.0.1", port)) {
            Ok(s) => Some(Ok(s)),
            Err(e) if server.is_finished() => {
                Some(Err(format!("the server exited before it listened: {e}")))
            }
            Err(_) => None,
        }
    })
}

/// Every generated program the checker accepts and native lowers runs as the interpreter does:
/// the full generator's and the I/O mode's (`tests/generator/io.rs`) for each seed. The floors
/// keep that from passing vacuously, as fractions so that a change to a generator's stream does
/// not move them: the full generator accepts about 15% of seeds and the I/O mode about 70%,
/// and native lowers about 95% of what either accepts. Seeds `WEIR_NATIVE_START` (default 0)
/// onward, `WEIR_NATIVE_N` (default 1000) of them; a landing's, a tenth of those (`Landing`).
#[test]
fn generated_programs_differential() {
    let tenth = LANDING.as_ref().and_then(|l| l.tenth);
    let (first, count) = tenth.map_or((0, 1000), |t| (100 * t, 100));
    let start = common::env_num("WEIR_NATIVE_START").unwrap_or(first);
    let n = common::env_num("WEIR_NATIVE_N").unwrap_or(count) as usize;
    let jobs: Vec<(bool, u64)> = [false, true]
        .into_iter()
        .flat_map(|io| (start..start + n as u64).map(move |s| (io, s)))
        .collect();
    // Each program's tally slot, not its `Diff`: an inside program's `Inside` holds its IR.
    let results = common::par_map(&jobs, |&(io, seed)| {
        let src = match io {
            false => generate(SplitMix::new(seed)),
            true => generate_io(SplitMix::new(seed)),
        };
        let label = format!("{}seed {seed}", if io { "io " } else { "" });
        let slot = differential(&label, &analysis(&src)).map(|d| match d {
            Diff::Rejected => None,
            Diff::In(_) => Some(1),
            Diff::Outside(_) => Some(2),
            Diff::NoOutcome => Some(3),
        });
        (io, slot)
    });
    let mut failures = Vec::new();
    // Per mode (full, I/O): accepted, inside the slice, outside, with no outcome.
    let mut tally = [[0usize; 4]; 2];
    for (io, r) in results {
        let t = &mut tally[usize::from(io)];
        match r {
            Ok(None) => continue,
            Ok(Some(slot)) => t[slot] += 1,
            Err(e) => failures.push(e),
        }
        t[0] += 1;
    }
    for (name, [accepted, inside, outside, no_outcome]) in ["", "io "].into_iter().zip(tally) {
        println!(
            "native generated: {name}{inside} in slice of {accepted} accepted ({outside} outside the slice, {no_outcome} with no outcome; {n} total seeds)"
        );
    }
    if !failures.is_empty() {
        panic!(
            "{} generated failures:\n{}",
            failures.len(),
            failures.join("\n---\n")
        );
    }
    // Too few seeds make the fractions noise.
    if n >= 1000 {
        for (name, [accepted, inside, ..], floor) in [("full", tally[0], 20), ("io", tally[1], 2)] {
            assert!(
                accepted * floor >= n,
                "the {name} generator should give at least 1/{floor} accepted programs, got {accepted} of {n}"
            );
            assert!(
                inside * 4 >= accepted * 3,
                "native should take at least 3/4 of the {name} generator's accepted programs, got {inside} of {accepted}"
            );
        }
    }
}

/// A `with` inside a recursive function: its instance is keyed by the handler and what it is
/// supplied, not by installation, or monomorphisation never terminates; each abort still finds
/// its own `with` by frame pointer.
#[test]
fn recursive_with_instantiates_once() {
    let src = r#"
effect Counter { tail op tick() -> Int; }
handler Count(mut n: Int) for Counter { tail tick() { self.n = self.n +% 1; self.n } }
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
fn rec[c: Counter, t: Throw](d: Int) -> Int {
    if d == 0 { if coin() { t.throw("deep") } else { c.tick() } } else {
        with k = Count(d +% 10) { with u = Catch { rec[k, u](d -% 1) } +% c.tick() }
    }
}
fn main() -> Int { with c = Count(0) { with t = Catch { rec[c, t](3) } } }
"#;
    in_slice("recursive with", src);
}

/// The differential's allocation counter is live: one arena chunk, heap boxes, a pool's objects and
/// slot table, and an `Rc` cell each count once, at -O0 and -O2, and a halt still reports.
#[test]
fn runtime_allocation_count_matches_across_profiles() {
    let src = r#"
struct P: forget { x: Int }
struct Node: forget copy { val: Int }
fn kill<r: region>[f: Free[r]](b: Box[r] P) -> Int { let v = b.x; destroy b; v }
fn main[al: Alloc, fr: Free, f: Fatal]() -> Int {
    let a = arena[al]();
    let b1 = with a { new[a.alloc] P { x: 1 } };
    let b2 = with a { new[a.alloc] P { x: 2 } };
    let h1 = new[al] P { x: 10 };
    let p = pool[al]();
    let g1 = gen_new(p, Node { val: 100 });
    let g2 = gen_new(p, Node { val: 200 });
    destroy p;
    let r = rc[al](P { x: 5 });
    let base = kill[a.free](b1) +% kill[a.free](b2) +% kill[fr](h1) +% (*r).x;
    destroy r;
    if coin() {
        let h2 = new[al] P { x: 20 };
        if coin() { f.fatal("stop") } else { base +% kill[fr](h2) }
    } else {
        base
    }
}
"#;
    // Paths `false`, `true,false`, `true,true` (halt): 1 chunk + 1 box + 2 pool objects + 1 slot
    // table + 1 `Rc` cell, then the second box on the `true` paths.
    assert_eq!(in_slice("allocation count", src).counts, vec![6, 7, 7]);
}

/// One heap `Rc`: its cell comes from the root heap, and the last `destroy` frees it. It counts
/// once, at -O0 and -O2.
#[test]
fn heap_rc_allocates_once() {
    let src = r#"
fn main[al: Alloc, fr: Free]() -> Int {
    let r = rc[al](7);
    let v = *r;
    destroy r;
    v
}
"#;
    assert_eq!(in_slice("heap-rc", src).counts, vec![1]);
}

/// `destroy` of a box frees its block whatever its payload, and runs the payload's own
/// destruction: a scalar (nothing), a box (its glue, then its block), an array (each element's
/// glue). The differential's live-block check pins each free; the IR calls the root's free.
#[test]
fn box_destroy_frees_every_payload() {
    let s = "struct S: destruct { v: Int } drop { event(\"drop\") }\n";
    let cases = [
        (
            "box of a scalar",
            "fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = *b; destroy b; v }\n"
                .to_string(),
        ),
        (
            "box of a box of S",
            format!(
                "{s}fn main[al: Alloc]() -> Int {{ let b = new[al] (new[al] (S {{ v: 1 }})); destroy b; 1 }}\n"
            ),
        ),
        (
            "box of [S; 2]",
            format!(
                "{s}fn main[al: Alloc]() -> Int {{ let b = new[al] ([S {{ v: 1 }}, S {{ v: 2 }}]); destroy b; 1 }}\n"
            ),
        ),
    ];
    let cases: Vec<(&str, &str)> = cases.iter().map(|(l, s)| (*l, s.as_str())).collect();
    for ((label, _), inside) in cases.iter().zip(all_in_slice(&cases)) {
        assert!(
            inside.ir.contains("call void @weir_rt_heap_free("),
            "{label}: no root-heap free in\n{}",
            inside.ir
        );
    }
}

/// Roadmap exit check 1: at `-O`, a bump allocation in an activated arena compiles to a pointer
/// bump on the fast path (`icmp` + `getelementptr` + `store`), with only the slow-path refill
/// calling into the runtime (`@weir_rt_arena_refill`) and no `@weir_rt_heap_alloc` call.
#[test]
fn exit_check_arena_bump_at_opt() {
    let src = r#"
struct Ast: forget { n: Int }
fn parse_ast[a: Alloc](src: Int) -> Box[_] Ast { new[a] Ast { n: src } }
fn main[al: Alloc]() -> Int {
    let scratch = arena[al]();
    let ast = with scratch { parse_ast[scratch.alloc](7) };
    let n = ast.n;
    destroy ast;
    n
}
"#;
    let opt_ir = optimised(&emit_ir(src));

    // In `main`, `parse_ast` and `destroy ast` (arena free is a no-op) are inlined; no call to
    // `parse_ast` or `weir_rt_heap_alloc` remains, and the fast path is an inline pointer compare
    // + bump with `@weir_rt_arena_refill` only on the cold slow branch.
    assert!(
        !opt_ir.contains("call ptr @weir_rt_heap_alloc"),
        "arena allocation should not call heap_alloc:\n{opt_ir}"
    );
    assert!(
        !opt_ir.contains("parse_ast"),
        "parse_ast should be inlined into main at -O2:\n{opt_ir}"
    );
    assert!(
        opt_ir.contains("@weir_rt_arena_refill"),
        "expected cold refill call in IR:\n{opt_ir}"
    );
    // A chunkless arena's null `cur` and `end` leave no room, so the fit test needs no null test.
    assert_eq!(
        opt_ir.matches(" icmp ").count(),
        1,
        "expected one compare on the bump fast path:\n{opt_ir}"
    );
}

/// Decisions 2908, 3000: a user handler's op result is typed through the regions its
/// installation fixed (R-Home clauses 4, 14), so a `Box[_]` result of an instance installed with an
/// arena's `alloc` is the arena's, and its `destroy` frees nothing. Before, the result read the
/// performer's `_` (`heap` in `main`), and the binary freed arena storage through the heap and
/// aborted. Each route a result takes is one program: the perform itself, a callee whose `_` its
/// capability fixes, a forwarding handler, a resumed value, a type argument, and a pool's `alloc`
/// (a heap free of a pool node, a double free when the pool released it).
#[test]
fn op_result_frees_through_installed_region() {
    const MK: &str = "struct V: forget { x: Int }
effect Mk { tail op mk() -> Box[_] V; }
handler H[a1: Alloc] for Mk { tail mk() { new[a1] V { x: 5 } } }
";
    let take = |body: &str| {
        format!(
            "{MK}fn main[al: Alloc]() -> Int {{
    let a = arena[al]();
    let p = with a {{ {body} }};
    let n = p.x;
    destroy p;
    destroy a;
    n
}}
"
        )
    };
    let probe = take("with h = H[a.alloc] { h.mk() }");
    let callee = format!(
        "fn get[h: Mk]() -> Box[_] V {{ h.mk() }}\n{}",
        take("with h = H[a.alloc] { get[h]() }")
    );
    let forward = format!(
        "handler Fwd[m: Mk] for Mk {{ tail mk() {{ m.mk() }} }}\n{}",
        take("with h = H[a.alloc] { with f = Fwd[h] { f.mk() } }")
    );
    let resumed = take("with h = R[a.alloc] { h.mk() }").replace(
        "effect Mk { tail op mk() -> Box[_] V; }\n",
        "effect Mk { tail op mk() -> Box[_] V; }
effect MkOnce { once op mk() -> Box[_] V; }
handler R[a1: Alloc] for MkOnce { once mk() cont k { let b = new[a1] V { x: 5 }; resume k(b) } }
",
    );
    let targ = take("let b = new[a.alloc] V { x: 5 }; with h = Pass<Box[a] V> { h.take(b) }")
        .replace(
            "effect Mk {",
            "effect Take<S> { tail op take(v: S) -> S; }
handler Pass<S> for Take<S> { tail take(v: S) { v } }
effect Mk {",
        );
    let pooled = take("with h = H[a.alloc] { h.mk() }").replace("arena[al]", "pool[al]");
    // An arena: its one chunk, the box bumped in it; a pool: its slot table and the box's node.
    let cases = [
        ("op-box-arena", probe.as_str(), 1),
        ("op-box-arena-callee", callee.as_str(), 1),
        ("op-box-arena-forward", forward.as_str(), 1),
        ("op-box-arena-resumed", resumed.as_str(), 1),
        ("op-box-arena-targ", targ.as_str(), 1),
        ("op-box-pool", pooled.as_str(), 2),
    ];
    let srcs: Vec<(&str, &str)> = cases.iter().map(|&(l, s, _)| (l, s)).collect();
    for ((label, _, want), inside) in cases.iter().zip(all_in_slice(&srcs)) {
        assert_eq!(inside.counts, vec![*want], "{label}");
    }
}

/// Decision 3002: a store into an owner field of a local declared `uninit` releases nothing
/// (R-Init, decision 704: there is no old value), so the local starts zeroed, as a moved-out place
/// is. Before, the first store destroyed whatever the stack held there as an arena: this program
/// ended on `SIGSEGV` at -O0 and -O2.
#[test]
fn uninit_owner_field_store_releases_nothing() {
    let src = r#"
struct Two: forget { a: Arena, b: Arena }
fn main[al: Alloc]() -> Int {
    let i = 0;
    loop {
        if i == 3 { break i } else { () };
        let h: Two = uninit;
        h.a = arena[al]();
        h.b = arena[al]();
        i = i +% 1;
        forget h;
    }
}
"#;
    in_slice("uninit-owner-fields", src);
}

/// Decision 4782: an arena dropped without a `destroy` hands its chunks back through its
/// backing wherever the interpreter's `dropped` releases it, not only at a binding's scope end.
/// Each program's backing traces its `free`; before, the binary of every one traced none there
/// and left the chunk. Beside the shapes of `A-implicit-release-loan-ended`: an arena in a
/// `Mutex` binding or `Mutex` handler state; a `return` out of a plain function, which ran no
/// scope end at all (its locals', its parameter's, a loop body's, a call's evaluated argument);
/// a `match` arm of several variants; a loop body's value; and an evaluated operand of a struct
/// or variant literal, a perform, a closure call or an outer call when a later one unwinds.
#[test]
fn dropped_arena_goes_back_through_its_backing() {
    const PRE: &str = r#"
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
effect E { tail op e() -> Unit; }
effect Tk { tail op take(a: Arena, n: Int) -> Int; }
handler TkH for Tk { tail take(a: Arena, n: Int) { forget a; n } }
handler Km(m: Mutex[Arena]) for E { tail e() { () } }
struct Hold: forget { o: Arena, n: Int }
enum Two: forget { T(Arena, Int), N }
enum Three: forget { A(Arena), B(Arena), C }
fn take2(a: Arena, n: Int) -> Int { forget a; n }
fn mk[t: Alloc]() -> Arena { let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; }; a }
fn ret_local[t: Alloc]() -> Int { let a = mk[t](); if coin() { 1 } else { return 2 } }
fn ret_inner[t: Alloc]() -> Int { let a = mk[t](); { let b = a; return 2 } }
fn ret_param(a: Arena) -> Int { return 2 }
fn ret_loop[t: Alloc]() -> Int { loop { let a = mk[t](); return 2 } }
fn ret_args(a: Arena) -> Int { take2(a, { return 3 }) }
"#;
    let shapes = [
        ("mutex-binding", "let m = mutex(a); 1"),
        ("mutex-state", "with k = Km(mutex(a)) { k.e() }; 1"),
        ("return-local", "destroy a; ret_local[t]()"),
        ("return-inner", "destroy a; ret_inner[t]()"),
        ("return-param", "ret_param(a)"),
        ("return-loop", "destroy a; ret_loop[t]()"),
        ("return-args", "ret_args(a)"),
        (
            "several-variants",
            "let o = if coin() { A(a) } else { B(a) }; match o { A(_) | B(_) => 1, C => 0 }",
        ),
        (
            "loop-body-value",
            "destroy a; let i = 0; loop { if i == 2 { break 5 } else { () }; i = i +% 1; mk[t]() }",
        ),
        (
            "struct-literal-operand",
            "with c = Catch { let h = Hold { o: a, n: c.boom() }; forget h; 1 }",
        ),
        (
            "variant-literal-operand",
            "with c = Catch { let v = T(a, c.boom()); forget v; 1 }",
        ),
        (
            "perform-operand",
            "with c = Catch { with k = TkH { let r = k.take(a, c.boom()); r } }",
        ),
        (
            "closure-call-operand",
            "let f = |x: Arena, n: Int| -> Int { forget x; n }; with c = Catch { f(a, c.boom()) }",
        ),
        (
            "nested-call-operands",
            "let b = mk[t](); with c = Catch { take2(a, take2(b, c.boom())) }",
        ),
    ];
    let cases: Vec<(&str, String)> = (shapes.iter())
        .map(|&(label, body)| {
            let main = format!(
                "fn main[al: Alloc]() -> Int {{\n    with p = P(1) {{ with t = Tr[al, p] {{\n        let a = mk[t]();\n        {body}\n    }} }}\n}}\n"
            );
            (label, format!("{PRE}{main}"))
        })
        .collect();
    let cases: Vec<(&str, &str)> = cases.iter().map(|(l, s)| (*l, s.as_str())).collect();
    all_in_slice(&cases);
}

/// Decision 3000: a handler's region parameter is what its installation fixes it to, so the op
/// result of `P<r: region>[a1: Alloc[r], …] for MkAt<Box[r] V>` installed with the root's `Alloc`
/// is a heap box its `destroy` frees. Before, `r` was read as a region of the performer's, which
/// no capability served, so the box was never freed.
#[test]
fn op_result_region_parameter_frees() {
    let src = r#"
struct V: forget { x: Int }
effect MkAt<S> { tail op mk() -> S; }
handler P<r: region>[a1: Alloc[r]] for MkAt<Box[r] V> { tail mk() { new[a1] V { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let p = with h = P[al] { h.mk() };
    let n = p.x;
    destroy p;
    n
}
"#;
    let inside = in_slice("op-box-region-param", src);
    assert_eq!(inside.counts, vec![1]);
    assert!(
        inside.ir.contains("call void @weir_rt_heap_free"),
        "the heap box is freed:\n{}",
        inside.ir
    );
}

/// Decision 5212: a handler instance's type arguments were erased, so in its clauses and
/// `finally` `T = P<Box[heap] V>` read `P<Box[_] V>`: `destroy` of it handed `_` to `P`'s glue,
/// which binds no `_`, and the glue skipped the box's `free` (one root-heap block left) where the
/// interpreter frees it through the clause's `fr`. Where the instance's `_` is an arena's
/// (`a: Alloc` from `r.alloc`), reading `_` as the instance's would take the box for the arena's.
#[test]
fn clause_glue_frees_in_the_installed_region() {
    let pre = "struct V: forget { x: Int }\nstruct P<U>: destruct { u: U }\n\
effect Consume<S> { tail op consume(x: S) -> Unit row { Free }; }\n";
    let clause = format!(
        "{pre}handler DropIt<T: drops {{fr}}>[fr: Free] for Consume<T> {{ tail consume(x: T) {{ destroy x }} }}
fn main[al: Alloc, fr: Free]() -> Int {{
    let p = P<Box[heap] V> {{ u: new[al] V {{ x: 5 }} }};
    with h = DropIt<P<Box[heap] V>>[fr] {{ h.consume(p) }};
    1
}}
"
    );
    let finally = format!(
        "{pre}effect Get {{ tail op get() -> Int; }}
handler H<T: drops {{fr}}>[fr: Free](w: T) for Get destruct {{
    tail get() {{ 1 }}
    finally {{ let w: T = self.w; destroy w }}
}}
fn main[al: Alloc, fr: Free]() -> Int {{
    with h = H<P<Box[heap] V>>[fr](P<Box[heap] V> {{ u: new[al] V {{ x: 5 }} }}) {{ h.get() }}
}}
"
    );
    let arena = format!(
        "{pre}handler DropIt<T: drops {{fr}}>[a: Alloc, fr: Free[heap]] for Consume<T> {{
    tail consume(x: T) {{ destroy x }}
}}
fn main[al: Alloc, fr: Free]() -> Int {{
    let p = P<Box[heap] V> {{ u: new[al] V {{ x: 5 }} }};
    let r = arena[al]();
    with r {{ with h = DropIt<P<Box[heap] V>>[r.alloc, fr] {{ h.consume(p) }} }};
    destroy r;
    1
}}
"
    );
    all_in_slice(&[
        ("clause-glue-free", &*clause),
        ("finally-glue-free", &*finally),
        ("arena-instance-glue-free", &*arena),
    ]);
}

/// Decision 7298: a struct glue's fields' glue takes its capabilities as the destroy site
/// resolves them (the interpreter's `DropCaps::Site`), not from the `drop` block's own. `D[a]`'s
/// block takes `Alloc[heap]` (`TL`), and the glue of its field `U[a]`, whose parameter names no
/// region, the site's innermost `Alloc` (`TR`, the arena's): native glue passed no site
/// capability of an effect the block's had and bound the block's innermost, so `U`'s glue
/// allocated and freed through `TL` (`L+, L-` where the interpreter traces `R+`). With
/// `destroy[tl]` the site's is `TL`; `E[heap]`'s field `B[heap]` needs `Alloc[heap]`, which the
/// site's innermost (`TR`) does not serve and the block's own does.
#[test]
fn field_glue_takes_the_sites_capability() {
    const PRE: &str = r#"
handler TL[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("L+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("L-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler TR[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("R+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("R-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct B: destruct { c: Box[home] Int } drop[al: Alloc[home]] { let t = new[al] (7); destroy t; event("B") }
struct U: destruct { c: Box[home] Int } drop[al: Alloc] { let t = new[al] (7); destroy t; event("U") }
struct D: destruct { u: Box[home] U[home] } drop[ah: Alloc[heap]] { let t = new[ah] (9); destroy t; event("D") }
struct E: destruct { b: Box[home] B[home] } drop[ah: Alloc[home]] { let t = new[ah] (9); destroy t; event("E") }
"#;
    let main = |value: &str, destroy: &str| {
        format!(
            "{PRE}fn main[al: Alloc]() -> Int {{
    let a = arena[al]();
    with a {{ with tl = TL[al] {{ with tr = TR[a.alloc] {{
        let x: {value};
        {destroy} x; 0
    }} }} }}
}}
"
        )
    };
    let d = "D[a] = D { u: new[tr] U { c: new[tr] (1) } }";
    let e = "E[heap] = E { b: new[tl] B { c: new[tl] (1) } }";
    all_in_slice(&[
        ("own-cap-beside-unregioned", &*main(d, "destroy")),
        ("explicit-beside-unregioned", &*main(d, "destroy[tl]")),
        ("own-cap-serves-field", &*main(e, "destroy")),
    ]);
}

/// Roadmap exit check 2: at `-O`, a static `tail` op is inlined into its caller (no call to the
/// clause function remains).
#[test]
fn exit_check_static_tail_op_inlined_at_opt() {
    let src = r#"
effect Math { tail op add_one(x: Int) -> Int; }
handler Adder(delta: Int) for Math { tail add_one(x: Int) { x +% self.delta } }
fn work[m: Math](v: Int) -> Int { m.add_one(v) +% m.add_one(v +% 1) }
fn main() -> Int { with m = Adder(10) { work[m](5) } }
"#;
    let opt_ir = optimised(&emit_ir(src));
    assert!(
        !opt_ir.contains("cl_Adder_add_one"),
        "tail clause call should be completely inlined at -O2:\n{opt_ir}"
    );
    assert!(
        opt_ir.contains("call void @weir_rt_out_int(i64 31)")
            || opt_ir.contains("weir_rt_out_int(i64 noundef 31)"),
        "expected constant-folded result 31 in main after tail clause inlining:\n{opt_ir}"
    );
}

/// Exit check (M5 Phase 2): a k4-shaped generator, a `linear` `yield` resumed in tail position
/// inside a loop, is a plain loop at `-O2`: the step function is inlined into its `with`'s drive
/// loop, so no `switch` on the frame's state tag and no indirect call remains.
#[test]
fn exit_check_tail_resumed_generator_is_plain_loop_at_opt() {
    let src = r#"
effect Yield { linear op yield(x: u64) -> Unit; tail op total() -> u64; }
handler Hash(mut acc: u64) for Yield {
    linear yield(x: u64) cont k { self.acc = self.acc *% 31u64 +% x; resume k(()) }
    tail total() { self.acc }
}
fn main() -> u64 {
    let n = if coin() { 100u64 } else { 10u64 };
    with g = Hash(0u64) {
        let i = 0u64;
        loop {
            if i == n { break () } else { () };
            g.yield(i);
            i = i +% 1u64
        };
        g.total()
    }
}
"#;
    let opt_ir = optimised(&emit_ir(src));
    assert!(
        !opt_ir.contains("switch i32"),
        "the state-tag switch should fold away at -O2:\n{opt_ir}"
    );
    assert!(
        !opt_ir.contains("with_body_Hash") && !opt_ir.contains("cl_Hash_yield"),
        "the body's step and the clause should be inlined into the drive loop:\n{opt_ir}"
    );
    let indirect = opt_ir.lines().any(|l| {
        l.split("call ")
            .nth(1)
            .and_then(|c| c.split('(').next())
            .is_some_and(|c| c.contains(" %"))
    });
    assert!(!indirect, "no indirect call should remain:\n{opt_ir}");
    assert!(
        opt_ir.contains("mul i64") && opt_ir.contains("br i1"),
        "expected the hash loop in main:\n{opt_ir}"
    );
}

/// Direct resumption (`mir::Direct`) serves a chain of forwarding calls that may reach a
/// recursion of them, and no other: stepping a chain of fixed depth costs less (decision 10980).
/// Only such a chain's functions get a direct step, and only its drive reads the notes. `Sum`
/// holds each continuation in its queue, so its clause suspends rather than run in place
/// (decision 11020).
#[test]
fn direct_steps_only_on_chains_reaching_a_recursion() {
    let pre = r#"
effect Yield { linear op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int, mut q: Queue[Unit, linear]) for Yield {
    linear yield_(v: Int) cont k { self.n = self.n +% v; push(self.q, k); let j = pop(self.q); resume j(()) }
    tail total() { self.n }
    finally { drop_empty(self.q) }
}
fn leaf[y: Yield](i: Int) -> Unit { y.yield_(i); y.yield_(i +% 1) }
fn mid[y: Yield](i: Int) -> Unit { leaf[y](i); leaf[y](i +% 2) }
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn outer[y: Yield, a: Alloc](i: Int) -> Unit { even[y, a](i); y.yield_(0) }
"#;
    let direct = |caps: &str, call: &str| -> (BTreeSet<String>, bool) {
        let src = format!(
            "{pre}fn main{caps}() -> Int {{ with s = Sum(0, queue()) {{ {call}; s.total() }} }}\n"
        );
        // A deadline, so a walk that never ends fails here rather than at the mutant timeout.
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || tx.send(emit_ir(&src)));
        let ir = (rx.recv_timeout(Duration::from_secs(20))).expect("lowering ends within 20 s");
        let steps = (ir.lines())
            .filter_map(|l| {
                l.strip_prefix("define internal i8 @w.fn_")?
                    .split_once(".direct(")
            })
            .filter_map(|(f, _)| Some(f.rsplit_once('.')?.0.to_string()))
            .collect();
        (steps, ir.contains("call ptr @weir.inner()"))
    };
    let cases: [(&str, &str, &[&str], &str); 4] = [
        ("", "leaf[s](1)", &[], "one forwarding call"),
        ("", "mid[s](1)", &[], "two forwarding calls"),
        (
            "[a: Alloc]",
            "even[s, a](4)",
            &["even", "odd"],
            "a recursion",
        ),
        (
            "[a: Alloc]",
            "outer[s, a](4)",
            &["even", "odd", "outer"],
            "a call reaching a recursion",
        ),
    ];
    for (caps, call, want, what) in cases {
        let want: BTreeSet<String> = want.iter().map(|f| f.to_string()).collect();
        let reads = !want.is_empty();
        assert_eq!(direct(caps, call), (want, reads), "{what}");
    }
}

/// The step functions `ir` defines: those taking a frame and the cancel flag.
fn step_fns(ir: &str) -> Vec<&str> {
    (ir.lines())
        .filter(|l| l.starts_with("define") && l.contains("(ptr %frame, i8 %cancel)"))
        .collect()
}

/// A three-stage pipeline of `linear` ops whose every clause is tail-resumptive (bench/iter's
/// `yield_linear`; core.md §1.3, decision 11020): each perform calls its clause in place, as a
/// `tail` clause's perform does, so no function steps. So does a recursion installing a
/// tail-resumptive handler at each level, whose one instance every installation shares
/// (`growing_instances_refused` holds the continuation instead), and a handler with an `Alloc`
/// in Δ_inst; and `produce` does not step where another clause of the handler drives outside
/// its tail position with no `Alloc` (R-FrameAlloc clause 8: no clause run nests there).
#[test]
fn tail_resumptive_pipeline_steps_nothing() {
    let pipeline = r#"
effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut t: Int) for Push {
    linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) }
    tail total() { self.t }
}
handler Square[down: Push] for Push shared {
    linear yield(x: Int) cont k { down.yield(x *% x); resume k(()) }
    tail total() { down.total() }
}
handler Small[down: Push] for Push shared {
    linear yield(x: Int) cont k { if x < 10 { down.yield(x) } else { () }; resume k(()) }
    tail total() { down.total() }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int {
    with s = Sum(0) { with f = Small[s] { with q = Square[f] { produce[q](6); q.total() } } }
}
"#;
    let recursion = "effect Push {\n    linear fn yield(x: Int);\n}\n\
        handler Sum(mut t: Int) for Push {\n    fn yield(x) cont k {\n        self.t +%= x;\n        resume k(())\n    }\n}\n\
        handler Drop0 for Push {\n    fn yield(x) cont k {\n        resume k(())\n    }\n}\n\
        fn lvl(n: Int) -> Int with Push, Alloc {\n    yield(n);\n    if n == 0 { 0 } else { let w = with Drop0 { lvl(n -% 1) }; w +% 1 }\n}\n\
        fn main() -> Int with Alloc {\n    with Sum(0) { lvl(10) }\n}\n";
    let alloc = r#"
effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }
handler Sum[a: Alloc](mut t: Int) for Push {
    linear yield(x: Int) cont k { let b = new[a] (x); self.t = self.t +% unbox[a](b); resume k(()) }
    tail total() { self.t }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main[a: Alloc]() -> Int { with s = Sum[a](0) { produce[s](6); s.total() } }
"#;
    let drive = r#"
effect Push { linear op yield(x: Int) -> Unit; once op stop() -> Unit; tail op total() -> Int; }
handler Sum(mut t: Int) for Push {
    linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) }
    once stop() cont k { cancel k; self.t }
    tail total() { self.t }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int { with s = Sum(0) { produce[s](6); s.stop(); s.total() } }
"#;
    let arms = r#"
effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }
enum Opt: forget copy { Full(Int), Empty }
fn pick(x: Int) -> Opt { if x == 0 { Empty } else { Full(x) } }
handler Sum(mut t: Int) for Push {
    linear yield(x: Int) cont k {
        if x > 2 { { self.t = self.t +% x; resume k(()) } } else { match pick(x) { Full(v) => { self.t = self.t +% v; resume k(()) }, Empty => resume k(()) } }
    }
    tail total() { self.t }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int { with s = Sum(0) { produce[s](6); s.total() } }
"#;
    for (label, an, steps_nothing) in [
        ("pipeline", analysis(pipeline), true),
        ("recursion", surface_analysis(recursion), true),
        ("a handler with an Alloc", analysis(alloc), true),
        (
            "resumes behind a block, `if` and `match`",
            analysis(arms),
            true,
        ),
        (
            "beside a cancel outside tail position",
            analysis(drive),
            false,
        ),
    ] {
        let ir = inside(label, &an).ir;
        let steps = step_fns(&ir);
        let shown = steps.join("\n");
        assert!(
            !steps.iter().any(|l| l.contains("@w.fn_produce")),
            "{label}: `produce` steps:\n{shown}"
        );
        assert!(
            !steps_nothing || steps.is_empty(),
            "{label}: step functions:\n{shown}"
        );
    }
}

/// A clause that must suspend is not run in place (decision 11020), so its op's performer stays
/// a step function: one that holds its continuation in a queue, parks it on one path, resumes it
/// outside its tail position, may cancel it or resumes it inside a `shield` on one path (the body
/// runs inside it); and a tail-resumptive one where the interpreter's suspension does more than a
/// call: beside a clause of its handler that drives outside its tail position over an `Alloc`
/// (each clause run under that drive takes a frame chunk), in a prelude executor (which may
/// cancel a `once` suspension) and in a task-making handler.
#[test]
fn suspending_clauses_stay_suspensions() {
    let push = "effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }";
    let produce = "fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }";
    let cases = [
        (
            "holds its continuation",
            format!("{push}\nhandler Sum(mut t: Int, mut q: Queue[Unit, linear]) for Push {{ linear yield(x: Int) cont k {{ self.t = self.t +% x; push(self.q, k); let j = pop(self.q); resume j(()) }} tail total() {{ self.t }} finally {{ drop_empty(self.q) }} }}"),
            "fn main() -> Int { with s = Sum(0, queue()) { produce[s](6); s.total() } }",
        ),
        (
            "parks its continuation on one path",
            "effect Push { once op yield(x: Int) -> Unit; tail op total() -> Int; }\nhandler Sum(mut t: Int, mut q: Queue[Unit, once]) for Push { once yield(x: Int) cont k { if x == 3 { push(self.q, k); self.t } else { self.t = self.t +% x; resume k(()) } } tail total() { self.t } finally { let j = pop(self.q); resume j(()); drop_empty(self.q) } }".to_string(),
            "fn main() -> Int { with s = Sum(0, queue()) { produce[s](4); s.total() } }",
        ),
        (
            "resumes outside its tail position",
            format!("{push}\nhandler Sum[a: Alloc](mut t: Int) for Push {{ linear yield(x: Int) cont k {{ let r = resume k(()); self.t = self.t +% x; r }} tail total() {{ self.t }} }}"),
            "fn main[a: Alloc]() -> Int { with s = Sum[a](0) { produce[s](6); s.total() } }",
        ),
        (
            "may cancel",
            "effect Push { once op yield(x: Int) -> Unit; tail op total() -> Int; }\nhandler Sum(mut t: Int) for Push { once yield(x: Int) cont k { if x > 100 { cancel k; self.t } else { self.t = self.t +% x; resume k(()) } } tail total() { self.t } }".to_string(),
            "fn main() -> Int { with s = Sum(0) { produce[s](6); s.total() } }",
        ),
        (
            "resumes inside a shield on one path",
            format!("{push}\nhandler Sum(mut t: Int) for Push {{ linear yield(x: Int) cont k {{ self.t = self.t +% x; if x > 2 {{ resume k(()) }} else {{ shield {{ resume k(()) }} }} }} tail total() {{ self.t }} }}"),
            "fn main() -> Int { with s = Sum(0) { produce[s](6); s.total() } }",
        ),
        (
            "beside a clause driving outside its tail position over an Alloc",
            "effect Push { linear op yield(x: Int) -> Unit; linear op flush() -> Unit; tail op total() -> Int; }\nhandler Sum[a: Alloc](mut t: Int) for Push { linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) } linear flush() cont k { let r = resume k(()); r } tail total() { self.t } }".to_string(),
            "fn main[a: Alloc]() -> Int { with s = Sum[a](0) { s.flush(); produce[s](6); s.total() } }",
        ),
        (
            "in a prelude executor",
            push.to_string(),
            "fn wait[p: Io](n: Int) -> Unit { for x in 0..n { p.readable() } }\nfn main() -> Int { with s = LocalExecutor { wait[s](3) }; 1 }",
        ),
        (
            "in a task-making handler",
            "effect Push { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(x: Int) -> Unit; }\nhandler Sum(s: Slots[Unit, once]) for Push shared strict cross { tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } once yield(x: Int) cont k { event(\"y\"); resume k(()) } finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) } }".to_string(),
            "fn main[al: Alloc]() -> Int { with s = Sum(slots[al]()) { s.spawn(|| -> Unit { produce[s](2) }); produce[s](1) }; 0 }",
        ),
    ];
    for (what, items, main) in cases {
        let producer = if what == "in a prelude executor" {
            "@w.fn_wait"
        } else {
            "@w.fn_produce"
        };
        let ir = in_slice(what, &format!("{items}\n{produce}\n{main}\n")).ir;
        assert!(
            step_fns(&ir).iter().any(|l| l.contains(producer)),
            "{what}: the performer is no step function:\n{}",
            step_fns(&ir).join("\n")
        );
    }
}

/// A `resume` in the `finally` of a handler with no suspending clause and no `Slots` field
/// lowers to a halt (core.md §1.3, decision 3712), as one in a handler whose clauses all run in
/// place: its queue holds no continuation, so the `pop` before it halts, natively as in the
/// interpreter, and the `resume` has no drive to lower to (`FnBuilder::undriven_drive`).
#[test]
fn resume_in_a_handler_that_drives_nothing_halts() {
    let src = r#"
effect T { tail op t() -> Unit; }
handler H(mut q: Queue[Unit, once]) for T {
    tail t() { () }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Int { with h = H(queue()) { h.t() }; 0 }
"#;
    in_slice("undriven resume", src);
}

/// Exit check 3: at `-O2`, a `match` on a local enum of known variant folds to the arm (no
/// `switch` remains).
#[test]
fn exit_check_known_variant_match_folds_at_opt() {
    let src = r#"
enum Opt: forget copy { Full(Int), Empty }
fn step(x: Int) -> Int {
    let o = Full(x +% 10);
    match o {
        Full(v) => v +% 5,
        Empty => 0,
    }
}
fn main() -> Int { step(27) }
"#;
    let opt_ir = optimised(&emit_ir(src));
    assert!(
        !opt_ir.contains("switch i8"),
        "match on a known local variant should fold away the switch at -O2:\n{opt_ir}"
    );
    assert!(
        opt_ir.contains("call void @weir_rt_out_int(i64 42)")
            || opt_ir.contains("weir_rt_out_int(i64 noundef 42)"),
        "expected constant-folded result 42 in main after match folding:\n{opt_ir}"
    );
}

/// A stored tag is the smallest unsigned integer that numbers its enum's variants, and every
/// load of it states their range (core.md §1.3): an `i8` in `[0, 3)` for three variants, an
/// `i16` in `[0, 300)` for 300, and none for 256, which fill the `i8` (LLVM refuses a full
/// range); each `match` switches on the tag's own type.
#[test]
fn tag_loads_state_the_variants_range() {
    let names = |p: &str, n: usize| (0..n).map(|i| format!("{p}{i}")).collect::<Vec<_>>();
    let (big, full) = (names("B", 300), names("F", 256));
    let src = format!(
        "enum Three: forget copy {{ A, B, C }}\n\
         enum Big: forget copy {{ {} }}\n\
         enum Full: forget copy {{ {} }}\n\
         fn three(t: Three) -> Int {{ match t {{ A => 1, B => 2, C => 3 }} }}\n\
         fn big(b: Big) -> Int {{ match b {{ B0 => 1, {} => 2 }} }}\n\
         fn full(f: Full) -> Int {{ match f {{ F0 => 1, {} => 2 }} }}\n\
         fn main() -> Int {{ three(C) +% big(B299) +% full(F255) }}\n",
        big.join(", "),
        full.join(", "),
        big[1..].join(" | "),
        full[1..].join(" | "),
    );
    let ir = emit_ir(&src);
    for want in [
        "align 1, !range !{i8 0, i8 3}",
        "align 2, !range !{i16 0, i16 300}",
        "switch i16 ",
    ] {
        assert!(ir.contains(want), "no `{want}`:\n{ir}");
    }
    assert!(!ir.contains("i8 256}"), "a full `i8` range:\n{ir}");
    assert_eq!(in_slice("tag ranges", &src).counts, vec![0]);
}

/// An `Option` of a borrow or a `Box` is its pointer, null for `None` (`layout::Tag::Null`),
/// and every reader asks whether it is null: a `match`, an `unwrap` (which compares the read
/// with `None`'s tag), a `?`, and the glue freeing a `Some` box. Natively as interpreted, with
/// the box freed on each path, and no tag in the IR type.
#[test]
fn null_niche_options_read_as_null_or_not() {
    let src = r#"
fn first(o: Option<&u64>) -> Option<u64> with Panic {
    let v = o?;
    Some(*v + 1)
}
fn main() -> u64 with Panic, Alloc {
    let x = 5u64;
    let r = Some(&x).unwrap();
    let b = Some(Box::new(7u64)).unwrap();
    let none: Option<Box<u64>> = None;
    let kept: Option<Box<u64>> = Some(Box::new(9u64));
    let m = match none {
        Some(v) => *v,
        None => 100,
    };
    let k = match &kept {
        Some(v) => **v,
        None => 1000,
    };
    let f = match (first(Some(&x)), first(None)) {
        (Some(a), None) => a,
        _ => 10000,
    };
    *r + *b + m + k + f
}
"#;
    let ir = inside("null niche", &surface_analysis(src)).ir;
    assert!(
        ir.contains("= type { [1 x i64] }"),
        "no untagged `Option`:\n{ir}"
    );
}

/// A variant literal is its whole layout zeroed, then its tag and fields (core.md §1.3, decision
/// 902), so a loop storing a payload-less variant within capacity is one `memset` at `-O2`:
/// `std::map`'s table fill depends on it.
#[test]
fn payload_less_variant_fill_is_memset_at_opt() {
    let src = r#"
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::push_within_capacity as buf_push_within_capacity};
enum Slot: forget copy { Empty, Full(Int, Int) }
fn main[a: Alloc]() -> Int {
    let v = buf_with_capacity<Slot>[a](64usize);
    let i = 0usize;
    loop {
        if i == 64usize { break () } else { () };
        if v.len < v.cap { buf_push_within_capacity<Slot>(&mut v, Empty) } else { break () };
        i = i +% 1usize;
    };
    buf_push<Slot>[a](&mut v, Full(1, 2));
    let n = v.len;
    destroy[a] v;
    wrap<usize, Int>(n)
}
"#;
    let opt_ir = optimised(&emit_ir(src));
    assert!(
        opt_ir.contains("@llvm.memset.p0.i64(ptr noundef nonnull align 1 dereferenceable(1536)"),
        "the `Empty` fill should be one memset at -O2:\n{opt_ir}"
    );
    assert_eq!(in_slice("payload-less-fill", src).counts, vec![2]);
}

/// Exit check 4: at `-O2`, a loop with an early `break` and no `with` compiles to a plain loop
/// with no calls into the runtime, and a `with` body that never exits pays nothing extra after
/// `-O2` (inlined with no `switch` or exit-slot alloca remaining).
#[test]
fn exit_check_loop_early_break_plain_at_opt() {
    let src = r#"
fn search(limit: Int) -> Int {
    let i = 0;
    let acc = 0;
    loop {
        if i >= limit {
            break acc
        } else {
            acc = acc +% i;
            if acc > 50 {
                break acc +% 100
            } else {
                ()
            }
        };
        i = i +% 1
    }
}
fn main() -> Int {
    if coin() { search(20) } else { search(5) }
}
"#;
    let opt_ir = optimised(&emit_ir(src));

    for rt_fn in [
        "@weir_rt_event",
        "@weir_rt_signal",
        "@weir_rt_stderr",
        "@weir_rt_halt",
        "@weir_rt_fatal",
        "@weir_rt_unwind",
        "@weir_rt_heap_alloc",
        "@weir_rt_heap_free",
        "@weir_rt_frame_alloc",
        "@weir_rt_frame_free",
        "@weir_rt_arena_refill",
        "@weir_rt_arena_destroy",
    ] {
        assert!(
            !opt_ir.contains(&format!("call void {rt_fn}"))
                && !opt_ir.contains(&format!("call ptr {rt_fn}")),
            "loop with early break and no `with` must not call `{rt_fn}` at -O2:\n{opt_ir}"
        );
    }

    // A `with` body that never exits pays nothing extra after `-O2`: the `{ i64, ptr, T }`
    // return convention folds away completely when inlined.
    let with_src = r#"
effect Tick { tail op step(x: Int) -> Int; }
handler H(d: Int) for Tick {
    tail step(x: Int) { x +% self.d }
    finally { event("done") }
}
fn main() -> Int {
    with h = H(3) {
        h.step(10) +% h.step(20)
    }
}
"#;
    let wopt_ir = optimised(&emit_ir(with_src));
    assert!(
        !wopt_ir.contains("with_body") && !wopt_ir.contains("switch i64"),
        "`with` body without structured exits should inline with no switch or wrapper at -O2:\n{wopt_ir}"
    );
}

#[test]
fn nested_labelled_loops_and_with_exits_differential() {
    let src = r#"
effect Log { tail op mark(s: Str) -> Unit; }
handler HOuter(tag: Str) for Log {
    tail mark(s: Str) { event(s) }
    finally { event(self.tag) }
}
handler HInner(tag: Str) for Log {
    tail mark(s: Str) { event(s) }
    finally { event(self.tag) }
}

fn run_nested() -> Int {
    let i = 0;
    let total = 0;
    let outer_val = loop 'outer {
        i = i +% 1;
        with o = HOuter("fin_outer") {
            o.mark("enter_outer_with");
            let j = 0;
            let inner_val = loop 'inner {
                j = j +% 1;
                with w = HInner("fin_inner") {
                    w.mark("enter_inner_with");
                    if i == 1 {
                        if j < 2 {
                            total = total +% 1;
                            continue 'inner
                        } else {
                            break 'inner total +% 10
                        }
                    } else if i == 2 {
                        total = total +% 100;
                        continue 'outer
                    } else {
                        if coin() {
                            break 'outer total +% 1000
                        } else {
                            return total +% 5000
                        }
                    }
                }
            };
            total = total +% inner_val;
            if coin() {
                continue 'outer
            } else {
                break 'outer total +% 200
            }
        }
    };
    outer_val +% 7
}

fn main() -> Int {
    let r = run_nested();
    if coin() {
        return r
    } else {
        r +% 1
    }
}
"#;
    in_slice("nested labelled loops and with exits", src);
}

#[test]
fn main_early_return_outcomes_differential() {
    let cases = [
        (
            "main returning Unit via return",
            "fn main() -> Unit { event(\"before\"); return; event(\"after\") }\n",
        ),
        (
            "main returning Int via return",
            "fn main() -> Int { if coin() { return 99 } else { () }; 10 }\n",
        ),
        (
            "main returning Str via return",
            "fn main() -> Str { if coin() { return \"early\" } else { \"late\" } }\n",
        ),
        (
            "main returning struct via return",
            "struct S: forget { x: Int }\nfn main() -> S { return S { x: 1 } }\n",
        ),
        (
            "main returning enum via return across with",
            r#"
enum E: forget copy { A(Int), B }
effect Tick { tail op ping() -> Unit; }
handler H for Tick { tail ping() { event("ping") } finally { event("fin") } }
fn main() -> E {
    with h = H {
        h.ping();
        if coin() { return A(7) } else { B }
    }
}
"#,
        ),
    ];
    for (label, src) in cases {
        in_slice(label, src);
    }
}

#[test]
fn enum_outcomes_and_arena_boxes_differential() {
    let cases = [
        (
            "main returning nullary enum",
            "enum E: forget copy { A(Int), B }\nfn main() -> E { B }\n",
        ),
        (
            "main returning payload enum",
            "enum E: forget copy { A(Int), B }\nfn main() -> E { A(42) }\n",
        ),
        (
            "enum in arena box and handler state with active-variant glue",
            r#"
struct G: destruct { tag: Str } drop { event(self.tag) }
enum E: destruct { Full(G, Int), Empty }
struct BoxedE: destruct { inner: E }
effect Poke { tail op flip() -> Int; }
handler H(st: E) for Poke {
    tail flip() {
        let prev = match &self.st { Full(_, n) => *n, Empty => 0 };
        prev
    }
    finally {
        let s = self.st;
        destroy s
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a {
        new[a.alloc] BoxedE {
            inner: if coin() { Full(G { tag: "box_g" }, 10) } else { Empty }
        }
    };
    let v = with h = H(Full(G { tag: "st_g" }, 5)) { h.flip() };
    destroy b;
    v
}
"#,
        ),
    ];
    for (label, src) in cases {
        in_slice(label, src);
    }
}

/// Sub-word fields at sub-word offsets, in a local, a box, a nested struct and a boxed enum
/// variant: -O0 and -O2 agree with the interpreter.
#[test]
fn sub_word_field_alignment_differential() {
    let src = r#"
struct Inner: forget copy { tag: u8, w: u16, v: i32 }
struct Mixed: forget copy { a: i32, b: i32, c: u8, d: u16, e: Bool, n: Inner, z: i64 }
enum Wrap: forget copy { One(Inner, u8), Two(u8, u16) }
struct Holder: forget { k: u16, w: Wrap }
fn total(m: &Mixed) -> i64 {
    let s = from<i32, i64>(m.a) +% from<i32, i64>(m.b) +% from<u8, i64>(m.c) +% from<u16, i64>(m.d);
    let t = from<u8, i64>(m.n.tag) +% from<u16, i64>(m.n.w) +% from<i32, i64>(m.n.v);
    if m.e { s +% t +% m.z } else { s -% t +% m.z }
}
fn main[al: Alloc]() -> i64 {
    let m = Mixed { a: 1i32, b: 2i32, c: 3u8, d: 4u16, e: true, n: Inner { tag: 5u8, w: 6u16, v: 7i32 }, z: 100i64 };
    m.b = m.b +% 10i32;
    m.d = m.d +% 20u16;
    m.n.w = m.n.w +% 30u16;
    let ar = arena[al]();
    let r = with ar {
        let b = new[ar.alloc] Mixed { a: m.a, b: m.b, c: m.c, d: m.d, e: m.e, n: m.n, z: m.z };
        b.c = b.c +% 40u8;
        b.n.v = b.n.v +% 50i32;
        b.e = false;
        let h = new[ar.alloc] Holder { k: 9u16, w: if coin() { One(b.n, 11u8) } else { Two(12u8, 13u16) } };
        h.k = h.k +% 1u16;
        let x = match &h.w {
            One(q, t) => from<u8, i64>(q.tag) +% from<u16, i64>(q.w) +% from<i32, i64>(q.v) +% from<u8, i64>(*t),
            Two(p, q) => from<u8, i64>(*p) +% from<u16, i64>(*q)
        };
        let y = total(&*b) +% x +% from<u16, i64>(h.k);
        destroy b;
        destroy h;
        y
    };
    total(&m) +% r
}
"#;
    in_slice("sub-word field alignment", src);
}

/// `alloc_raw<T>[a](n, A)` and `realloc_raw[a](p, n, m, A)` (W-Align clause 5, decision 9560):
/// natively each block's address is a multiple of `A`, read by `ptr_align_offset` at `A` from 32
/// to the page, on the root heap (`malloc` at 16 or below, `posix_memalign` past it, a
/// `realloc_raw` past a page through rt.c's aligned move) and in an arena (padded, past 128 a
/// dedicated chunk); every offset is 0 and the slots read back, as in the interpreter.
#[test]
fn alloc_raw_aligned_differential() {
    let src = r#"
fn grow[c: Alloc](n: usize, m: usize) -> usize {
    let p = alloc_raw<u64>[c](n, 128usize);
    unsafe { ptr_write(p, 5u64) };
    let o = ptr_align_offset(p, 128usize);
    let q = unsafe { realloc_raw[c](p, n, m, 128usize) };
    let v = unsafe { ptr_read(q) };
    let o2 = ptr_align_offset(q, 128usize);
    unsafe { free_raw[c](q, m) };
    o *% 1000usize +% o2 *% 100usize +% wrap<u64, usize>(v)
}
fn offs[c: Alloc]() -> usize {
    let a = alloc_raw<u8>[c](3usize, 32usize);
    let b = alloc_raw<u32>[c](5usize, 512usize);
    let d = alloc_raw<u16>[c](7usize, 4096usize);
    let o = ptr_align_offset(a, 32usize) +% ptr_align_offset(b, 512usize) +% ptr_align_offset(d, 4096usize);
    unsafe { free_raw[c](a, 3usize); free_raw[c](b, 5usize); free_raw[c](d, 7usize) };
    o
}
fn main[al: Alloc]() -> usize {
    let root = offs[al]() +% grow[al](4usize, 8usize) +% grow[al](4usize, 2048usize);
    let ar = arena[al]();
    let r = with ar {
        let x = alloc_raw<u8>[ar.alloc](1usize);
        offs[ar.alloc]() +% grow[ar.alloc](4usize, 8usize) +% grow[ar.alloc](4usize, 2048usize)
    };
    destroy ar;
    root +% r
}
"#;
    in_slice("alloc_raw aligned", src);
}

/// Exit check 5: at `-O2`, `max<Int>[o](a, b)` with a static `Ord<Int>` handler whose `cmp` is a
/// comparison compiles to a compare/select with no call, and `Option<Int>` construction + an
/// immediate `match` fold away.
#[test]
fn exit_check_generic_max_and_option_match_at_opt() {
    let max_src = r#"
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
handler IntOrd for Ord<Int> {
    tail cmp(a: &Int, b: &Int) { if *a < *b { 0 -% 1 } else if *a > *b { 1 } else { 0 } }
}
fn max<T: copy>[o: Ord<T>](a: T, b: T) -> T {
    if o.cmp(&a, &b) >= 0 { a } else { b }
}
fn pick(a: Int, b: Int) -> Int {
    with o = IntOrd { max<Int>[o](a, b) }
}
fn main() -> Int {
    if coin() { pick(10, 25) } else { pick(30, 12) }
}
"#;
    let opt_ir = optimised(&in_slice("generic max", max_src).ir);
    assert!(
        !opt_ir.contains("cl_IntOrd_cmp") && !opt_ir.contains("fn_max"),
        "max<Int>[o] and IntOrd.cmp should be inlined away at -O2:\n{opt_ir}"
    );
    assert!(
        opt_ir.contains("select i1") || opt_ir.contains("llvm.smax"),
        "expected compare/select (or smax) in -O2 IR for max<Int>[o](a, b):\n{opt_ir}"
    );

    let opt_src = r#"
fn wrap_and_unwrap(x: Int) -> Int {
    let o = Some<Int>(x +% 10);
    match o {
        Some(v) => v +% 5,
        None => 0,
    }
}
fn main() -> Int { wrap_and_unwrap(27) }
"#;
    let oopt_ir = optimised(&emit_ir(opt_src));
    assert!(
        !oopt_ir.contains("switch i8"),
        "Option<Int> construction and immediate match should fold away at -O2:\n{oopt_ir}"
    );
    assert!(
        oopt_ir.contains("call void @weir_rt_out_int(i64 42)")
            || oopt_ir.contains("weir_rt_out_int(i64 noundef 42)"),
        "expected constant-folded result 42 in main after Option<Int> match folding:\n{oopt_ir}"
    );
}

#[test]
fn generic_handlers_throw_and_arena_boxes_differential() {
    let cases = [
        (
            "generic handler HId<T: copy>(tag: Str) for Id<T> and IntOrd for Ord<Int>",
            r#"
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
effect Id<T> { tail op id(x: T) -> T; }
handler IntOrd for Ord<Int> { tail cmp(a: &Int, b: &Int) { *a -% *b } }
handler HId<T: copy>(tag: Str) for Id<T> {
    tail id(x: T) { event(self.tag); x }
}
fn max<T: copy>[o: Ord<T>](a: T, b: T) -> T {
    if o.cmp(&a, &b) >= 0 { a } else { b }
}
fn main() -> Int {
    with o = IntOrd {
        with i = HId<Int>("id_int") {
            with s = HId<Str>("id_str") {
                let _ = s.id("hello");
                max<Int>[o](i.id(10), i.id(25))
            }
        }
    }
}
"#,
        ),
        (
            "Option<Box[r] N>, Result<T, E> and generic Throw<Int>",
            r#"
struct N: forget { x: Int }
struct G: destruct { tag: Str } drop { event(self.tag) }
handler CatchInt for Throw<Int> { raise throw(e: Int) { event("caught"); e +% 100 } }
fn may_fail[t: Throw<Int>](x: Int) -> Result<Int, Str> {
    if x < 0 { t.throw(0 -% x) } else if x == 0 { Err<Int, Str>("zero") } else { Ok<Int, Str>(x) }
}
fn main[alloc: Alloc]() -> Int {
    let a = arena[alloc]();
    let ob = with a {
        if coin() { Some<Box[a] N>(new[a.alloc] N { x: 7 }) } else { None<Box[a] N> }
    };
    let base = match ob {
        Some(b) => { let v = b.x; destroy b; v },
        None => 3,
    };
    let og = if coin() { Some<G>(G { tag: "drop_g" }) } else { None<G> };
    destroy og;
    let res = with t = CatchInt {
        let r = may_fail[t](if coin() { 0 -% 5 } else { base });
        match r {
            Ok(n) => n,
            Err(_) => 0,
        }
    };
    res
}
"#,
        ),
    ];
    all_in_slice(&cases);
}

/// Exit check 6: `shield { b }` compiles to its body: the same IR as `{ b }`, so no extra runtime
/// calls or branches at any opt level. Its runs are `tracked_rc_extern_shield_differential`'s.
#[test]
fn exit_check_shield_zero_cost_at_opt() {
    let shield_src = r#"
fn compute(x: Int, y: Int) -> Int {
    let a = shield { x +% y };
    shield { a +% 10 }
}
fn main() -> Int { compute(15, 17) }
"#;
    let plain_src = r#"
fn compute(x: Int, y: Int) -> Int {
    let a = { x +% y };
    { a +% 10 }
}
fn main() -> Int { compute(15, 17) }
"#;
    assert_eq!(
        emit_ir(shield_src),
        emit_ir(plain_src),
        "shield {{ b }} should emit identical LLVM IR to {{ b }}"
    );
}

/// Exit check 6, `extern`: an `extern "C"` function returns its value alone, so its call sites
/// test no unwind flag, while a `"C-unwind"` one whose callback may unwind keeps the `{ ptr, τ }`
/// flag pair (core.md §1.3, decision 188). Its runs are `tracked_rc_extern_shield_differential`'s.
#[test]
fn exit_check_extern_c_has_no_unwind_flag() {
    let ir = emit_ir(
        r#"
extern "C" fn add_c(a: Int, b: Int) -> Int with {} { a +% b }
extern "C-unwind" fn run_cu(x: Int, cb: fn(Int) -> Int) -> Int { cb(x) }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
fn main() -> Unit {
    with cp = CatchPanic {
        let s = add_c(20, 22);
        let r = run_cu(s, |n: Int| -> Int { if n > 100 { cp.panic("big") } else { n +% 1 } });
        ()
    }
}
"#,
    );
    let returns = |name: &str| {
        let at = format!(" @w.ext_{name}.");
        (ir.lines()).find_map(|l| Some(l.strip_prefix("define internal ")?.split_once(&at)?.0))
    };
    assert_eq!(returns("add_c"), Some("i64"), "{ir}");
    assert_eq!(returns("run_cu"), Some("{ ptr, i64 }"), "{ir}");
}

/// The text of each function `@w.fn_<name>.N` defines in `ir`, from its `define` line to its
/// closing brace.
fn defined<'a>(ir: &'a str, name: &str) -> Vec<&'a str> {
    let at = format!(" @w.fn_{name}.");
    (ir.match_indices("define internal "))
        .filter(|&(i, _)| ir[i..].lines().next().is_some_and(|l| l.contains(&at)))
        .map(|(i, _)| &ir[i..i + ir[i..].find("\n}\n").expect("a function's end")])
        .collect()
}

const SHAPES: &str = r#"use std::string::{String};

handler Catch for Panic -> Int {
    raise fn panic(m: Str) {
        event("caught");
        -1
    }
}

fn step(i: Int) -> Result<Int, String> with Alloc {
    if i > 5 { Err(String::from_str("big")) } else { Ok(i +% 1) }
}

fn ladder(i: Int) -> Result<Int, String> with Alloc {
    let a = String::from_str("a");
    let x = step(i)?;
    let b = String::from_str("b");
    let y = step(x)?;
    let c = String::from_str("c");
    let z = step(y)?;
    Ok(z)
}

fn risky(x: Int) -> Int with Panic {
    if x > 100 { panic("big") } else { x +% 1 }
}

fn guarded(x: Int) -> Int with Alloc, Panic {
    let a = String::from_str("a");
    let u = risky(x);
    let v = risky(u);
    let w = risky(v);
    u +% v +% w
}

effect Ask { tail fn ask() -> Int; }

handler Fixed for Ask { tail fn ask() { 7 } }

fn asks() -> Int with Ask {
    ask() +% 1
}

fn installs() -> Int {
    with Fixed { asks() }
}

fn main() -> Int with Alloc {
    let s = match ladder(1) {
        Ok(v) => v,
        Err(_) => 0,
    };
    let t = match ladder(4) {
        Ok(v) => v,
        Err(_) => 100,
    };
    let g = with Catch { guarded(3) };
    let h = with Catch { guarded(99) };
    s +% t +% g +% h +% installs()
}
"#;

/// Decisions 10617–10619, pinned on the IR they leave (the runs are the differential's): a
/// function no call of which can return an unwind is plain and its callers test none (`step`,
/// `ladder`, and `installs`, which writes a null for its `with` body's unwind), one
/// under a catching handler keeps the flag (`risky`, `guarded`); `ladder`'s three `?` exits and
/// its end share the `destroy`s of the bindings they leave alike (9 unshared; the end's ladder
/// joins the exits'), `guarded`'s three calls that may unwind one copy of the guard destroying `a`
/// (4 unshared); a block's temporaries share their stack slots. The counts are a function of
/// each function's own text: a read is copied only where its own unit writes the name
/// (`copied_reads`), so neither the program's other functions (`OTHER`, writing `ladder`'s
/// names, leaves its IR as it is) nor the std bodies it loads move them.
#[test]
fn unwind_shapes_and_shared_exits() {
    let ir = inside("shapes and exits", &surface_analysis(SHAPES)).ir;
    let one = |name: &str| match defined(&ir, name)[..] {
        [f] => f,
        ref fs => panic!("{} definitions of `{name}`:\n{ir}", fs.len()),
    };
    for name in ["step", "ladder", "installs"] {
        assert!(
            !one(name).starts_with("define internal { ptr"),
            "{}",
            one(name)
        );
    }
    for name in ["risky", "guarded"] {
        assert!(
            one(name).starts_with("define internal { ptr"),
            "{}",
            one(name)
        );
    }
    let count = |name: &str, pat: &str| one(name).matches(pat).count();
    assert_eq!(count("ladder", "icmp ne ptr"), 0, "{}", one("ladder"));
    assert_eq!(count("ladder", "@w.drop_String"), 5, "{}", one("ladder"));
    assert_eq!(count("ladder", " = alloca "), 27, "{}", one("ladder"));
    assert_eq!(count("guarded", "icmp ne ptr"), 3, "{}", one("guarded"));
    assert_eq!(count("guarded", "@w.drop_String"), 2, "{}", one("guarded"));
    const OTHER: &str = "
fn other(i: Int) -> Int {
    let x = i;
    let y = x;
    let z = y;
    x = 1;
    y = 2;
    z = 3;
    i = 4;
    x +% y +% z +% i
}
";
    let more = format!("{SHAPES}{OTHER}");
    let ir2 = inside("shapes and a writer", &surface_analysis(&more)).ir;
    assert_eq!(defined(&ir2, "ladder"), [one("ladder")]);
}

const HELD_FRAMES: &str = r#"use std::sched::{drop_empty, pop, push, queue};

effect Push {
    linear fn yield(x: Int);
    fn total() -> Int;
}

handler Sum(mut t: Int, mut q: Queue<Unit, linear>) for Push {
    fn yield(x) cont k {
        self.t +%= x;
        push(self.q, k);
        let j = pop(self.q);
        resume j(())
    }
    fn total() {
        self.t
    }
    finally {
        drop_empty(self.q)
    }
}

handler Square: shared for Push with down: Push {
    fn yield(x) cont k {
        down.yield(x *% x);
        resume k(())
    }
    fn total() {
        down.total()
    }
}

fn produce(n: Int) with Push {
    for x in 0..n { yield(x) }
}

fn twice(x: Int) with Push {
    yield(x);
    yield(x +% 1)
}

fn main() -> Int {
    with Sum(0, queue()) {
        with Square {
            produce(7);
            twice(3);
            total()
        }
    }
}
"#;

/// Decisions 11342–11344, pinned on the IR (the runs are the differential's): `produce`, with one
/// resume point and started only by calls, keeps no state (no state load, no state store at its
/// suspension), starts the in-place clause's frame linked (its first step passes `STEP_START`,
/// 2, and no header store) and keeps no pointer to that frame, whose address its resume takes
/// again: its frame is the header, its capability, `n`, the counter, the bound and the call area.
/// `twice`, with two resume points, keeps its state.
#[test]
fn suspension_frames_keep_only_what_a_resume_reads() {
    let ir = inside("held frames", &surface_analysis(HELD_FRAMES)).ir;
    let one = |name: &str| match defined(&ir, name)[..] {
        [f] => f,
        ref fs => panic!("{} definitions of `{name}`:\n{ir}", fs.len()),
    };
    let produce = one("produce");
    assert!(!produce.contains("%state = load"), "{produce}");
    assert!(!produce.contains("store i32 1, ptr %frame"), "{produce}");
    assert!(produce.contains(", i8 2)"), "{produce}");
    assert!(!produce.contains("store i64 0, ptr %t."), "{produce}");
    let frame = (ir.lines())
        .find(|l| l.starts_with("%s.sframe.w.fn_produce."))
        .expect("produce's frame type");
    assert!(
        frame.contains("= type { i32, i32, ptr, ptr, i64, i64, i64, %s.area.w.fn_produce."),
        "{frame}"
    );
    let twice = one("twice");
    assert!(twice.contains("%state = load"), "{twice}");
    assert!(twice.contains("store i32 2, ptr %frame"), "{twice}");
}

/// Decision 578's copy where the later operand is a `with` body destroying the variable: the
/// body reaches `x` by reference and its `destroy` zeroes the slot, so the read before it is
/// loaded where it is evaluated (`copied_reads`' `destroy` arm, decision 11340): 5 + 1, not 0 + 1.
#[test]
fn a_read_before_a_body_destroying_it_is_copied() {
    let src = "effect E { fn e(); }
handler C for E { fn e() { () } }
fn main() -> Int {
    let x = 5;
    let y = x +% with C { destroy x; 1 };
    y
}
";
    inside("destroy in a with body", &surface_analysis(src));
}

/// Decision 10617: an indirect call may run any function whose address escapes with its arity,
/// so each closure stored in a closure value keeps the `{ ptr, τ }` result it is called with,
/// while `guard`, whose indirect call reaches only closures that cannot unwind, is plain. A
/// match by the arguments' MIR types made the closures plain under that call (a `Str` operand
/// for a `Ptr` parameter), and the program returned 0 at `-O0`.
#[test]
fn indirectly_called_closures_keep_their_flag() {
    let ir = emit_ir(include_str!(
        "corpus/accept/A-closure-recursive-cap-template-root.w"
    ));
    let guards = defined(&ir, "guard");
    assert!(!guards.is_empty(), "{ir}");
    for g in guards {
        assert!(g.starts_with("define internal i64 "), "{g}");
    }
    let stored: Vec<&str> = (ir.lines())
        .filter_map(|l| {
            l.split_once("%s.weir.closure undef, ptr @")?
                .1
                .split_once(',')
                .map(|(f, _)| f)
        })
        .collect();
    assert!(!stored.is_empty(), "{ir}");
    for f in stored {
        let head = format!("define internal {{ ptr, i64 }} @{f}(");
        assert!(ir.contains(&head), "`{f}` is called indirectly:\n{ir}");
    }
}

/// Decision 10618: a move into an exit goes up only past statements that cannot reach its
/// locals. `t`'s address is taken, so `bump` writes it after the copy the return reads is
/// lowered, and that copy stays below the call: 2, not 1.
#[test]
fn exit_move_stays_below_a_write_through_a_pointer() {
    inside(
        "escaped exit move",
        &analysis(
            r#"
fn bump(r: &mut Int) -> Unit { *r = *r +% 1 }
fn f(c: Bool) -> Int {
    let t = 1;
    let r = &mut t;
    if c { return 0 } else { () };
    bump(r);
    t
}
fn main() -> Int { f(false) }
"#,
        ),
    );
}

/// Decision 10618: two blocks that end alike share their tail only up to renaming the
/// temporaries the tail itself writes. Each branch's second `destroy` reaches the join through
/// a call on a pointer to a different binding; the calls match once their pointers are renamed,
/// but the pointers are written before the tail, so neither copy goes: `one, two, two, one`.
#[test]
fn tails_differing_before_the_tail_stay_apart() {
    inside(
        "destroys of two bindings",
        &analysis(
            r#"
struct D: destruct { n: Int } drop { if self.n == 1 { event("one") } else { event("two") } }
fn pick(c: Bool) -> Int {
    let a = D { n: 1 };
    let b = D { n: 2 };
    if c { destroy a; destroy b } else { destroy b; destroy a };
    0
}
fn main() -> Int { pick(true) +% pick(false) }
"#,
        ),
    );
}

/// Decision 10618: blocks equal up to renaming the temporaries their terminators read merge.
/// Each arm of `c` computes `x < 5` into a temporary of its own block and branches on it into
/// returns the merge has already made one, so the arms become one block: `pick` compares once.
#[test]
fn blocks_branching_on_their_own_temporaries_merge() {
    let ir = emit_ir(
        r#"
fn pick(c: Bool, x: Int) -> Int {
    if c {
        if x < 5 { return 1 } else { return 2 }
    } else {
        if x < 5 { return 1 } else { return 2 }
    }
}
fn main() -> Int { pick(true, 3) +% pick(false, 7) }
"#,
    );
    let pick = &ir[ir.find("define internal i64 @w.fn_pick").expect("pick")..];
    let pick = &pick[..pick.find("\n}\n").expect("pick's end")];
    assert_eq!(pick.matches("icmp slt").count(), 1, "{pick}");
}

/// Decision 10618: the merge numbers statements and terminators in one series, so no statement
/// shares a kind with another or with a terminator. `pick`'s entry block assigns `r` both
/// constants before branching, which the arms assign again: the arms stay apart, 12 not 11.
#[test]
fn arms_assigning_constants_the_entry_assigned_stay_apart() {
    let src = r#"fn pick(b: Bool) -> Int {
    let r = 1;
    r = 2;
    if b { r = 1; } else { r = 2; }
    r
}
fn main() -> Int { pick(true) *% 10 +% pick(false) }
"#;
    inside(
        "arms after an entry assigning both",
        &file_analysis(Path::new("kinds.weir"), src),
    );
}

/// Decision 10618: a tail block split off one round and cut again the next keeps only what
/// precedes the shorter tail. The arms of `A` and `C` share `y` and `z`'s bumps, those of `D` and
/// `E` only `z`'s, so the shared `y, z` block jumps to the shared `z` block: `z` once an arm.
#[test]
fn a_shared_tail_cut_again_runs_once() {
    let src = r#"enum K { A, D, E, C, }
fn step(k: K) -> Int {
    let x = 0;
    let y = 0;
    let z = 0;
    match k {
        K::A => { x = 100; y = y +% 1; z = z +% 7; },
        K::D => { x = 200; z = z +% 7; },
        K::E => { x = 300; z = z +% 7; },
        K::C => { x = 400; y = y +% 1; z = z +% 7; },
    }
    x +% y *% 10 +% z *% 1000
}
fn main() -> Int { step(K::A) +% step(K::D) *% 2 +% step(K::E) *% 3 +% step(K::C) *% 4 }
"#;
    inside(
        "a tail cut twice",
        &file_analysis(Path::new("tails.weir"), src),
    );
}

/// Decision 14977: an arena a call returns, passed by value with no region its caller names,
/// gets a region of its own in the callee, which allocates in it and destroys it.
#[test]
fn an_arena_passed_straight_from_a_call_has_a_region_in_its_callee() {
    let tracked = r#"struct D: destruct { v: Int } drop { event("d") }
fn mk[al: Alloc]() -> Tracked[D] { tracked_arena[al]() }
fn k(a: Tracked[D]) -> Int {
    let x = alloc_ref(a, D { v: 1 });
    destroy a;
    2
}
fn main[al: Alloc]() -> Int { k(mk[al]()) }
"#;
    let plain = r#"struct D: forget copy { v: Int }
fn mk[al: Alloc]() -> Arena { arena[al]() }
fn k<r: region>(a: Arena[r]) -> Int {
    let x = alloc_ref(a, D { v: 1 });
    let n = x.v;
    destroy a;
    n
}
fn main[al: Alloc]() -> Int { k(mk[al]()) }
"#;
    for (name, src) in [("tracked.w", tracked), ("plain.w", plain)] {
        inside(name, &file_analysis(Path::new(name), src));
    }
}

/// Decision 10618: the merge compares statements by their structure, a string literal's text
/// never read as a local or block. Literals spelling MIR ids build and print back exactly, at
/// both opt levels as interpreted: `"LocalId("` ended `weir build` in a panic, and the branches
/// writing `"LocalId(0)"` and `"LocalId(00)"` merged into one, printing `LocalId(0)` twice.
#[test]
fn literals_spelling_mir_ids_print_back() {
    let src = r#"fn say(c: Bool) -> Unit with Stdout {
    if c {
        Stdout.write("LocalId(0)");
    } else {
        Stdout.write("LocalId(00)");
    }
}

fn main() -> Int with Stdout {
    Stdout.write("LocalId(");
    Stdout.write("BlockId(7)");
    say(true);
    say(false);
    0
}
"#;
    let an = file_analysis(Path::new("ids.weir"), src);
    inside("literals spelling MIR ids", &an);
    let out = Bin::of(&an, O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "LocalId(BlockId(7)LocalId(0)LocalId(00)\noutcome: value 0\ntrace: \n"
    );
}

#[test]
fn tracked_rc_extern_shield_differential() {
    let cases = [
        (
            "tracked_arena reverse destruction order with capabilities and boxes",
            r#"
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { if fd == 1 { event("close1") } else { event("close2") } } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct Leaf: destruct { tag: Str } drop { event(self.tag) }
fn main[alloc: Alloc]() -> Int {
    with fs = FsLog {
        let t = tracked_arena[alloc]();
        let a = alloc_ref(t, Leaf { tag: "first" });
        let f1 = alloc_ref(t, File { fd: 1 });
        let b = alloc_ref(t, Leaf { tag: "second" });
        let f2 = alloc_ref(t, File { fd: 2 });
        let v = f1.fd +% f2.fd;
        destroy[fs] t;
        event("after_release");
        v
    }
}
"#,
        ),
        (
            "rc creation, dereference, field projection, extern C/C-unwind and shield",
            r#"
struct Pair: forget { a: Int, b: Int }
extern "C" fn scale(n: Int) -> Int with {} { n +% n }
extern "C-unwind" fn apply_cb(n: Int, f: fn(Int) -> Int) -> Int { f(n) }
handler Catch for Throw { raise throw(m: Str) { event(m); 50 } }
fn main[al: Alloc[heap], fr: Free[heap]]() -> Int {
    let r = rc[al](Pair { a: 7, b: 8 });
    let s = shield { (*r).a +% (*r).b };
    destroy r;
    let c = scale(s);
    with t = Catch {
        apply_cb(c, |x: Int| -> Int {
            if coin() { t.throw("unwound_across_cu") } else { x +% 1 }
        })
    }
}
"#,
        ),
    ];
    all_in_slice(&cases);
}

/// Decision 7324: a callback an extern calls that the lowering takes for one that may suspend is
/// handed as a plain entry that steps it (`foreign_entry`), not as the step function, which the
/// extern's indirect call ran on the environment as the frame (SIGSEGV at native generated seed
/// 444): `A-extern-callback-steps-foreign-entry`'s callback, a step function by a `with` beside a
/// closure calling a recursion still being lowered. A plain callback is handed as itself: one
/// resuming a continuation its handler parked, from `finally` (through a forwarding `Poker`
/// clause), the callback in a clause `finally` performs, and an abort out of the callback across
/// a `"C-unwind"` extern after the resume.
#[test]
fn extern_callback_resumes_parked_continuation_differential() {
    let decls = r#"
extern "C" fn call_c(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
extern "C-unwind" fn call_cu(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
effect Kick { tail op kick() -> Unit; }
effect Go { tail op go() -> Unit; }
effect Ab { raise op ab() -> !; }
handler CatchAb for Ab { raise ab() { event("caught") } }
effect Sk3 { linear op park() -> Unit; tail op kick() -> Unit; }
handler Poker[s: Sk3] for Kick { tail kick() { s.kick() } }
handler Driver[s: Sk3] for Go { tail go() { with p = Poker[s] { let r = call_c(0, |a: Int| -> Int { p.kick(); a }); () } } }
"#;
    let sched = |fin: &str| {
        format!(
            "handler Sched(mut q: Queue[Unit, linear]) for Sk3 {{
    linear park() cont k {{ push(self.q, k) }}
    tail kick() {{ let k = pop(self.q); resume k(()) }}
    finally[s] {{ {fin}; drop_empty(self.q) }}
}}
"
        )
    };
    let in_callback =
        "with p = Poker[s] { let r = call_c(0, |a: Int| -> Int { p.kick(); a }); () }";
    let main = r#"
fn main() -> Int {
    with s6 = Sched(queue()) { s6.park(); event("resumed") };
    2
}
"#;
    let aborts = "with t = CatchAb { with p = Poker[s] { let r = call_cu(0, |a: Int| -> Int { p.kick(); t.ab(); a }); () } }";
    let cases = [
        ("finally-callback-resumes", in_callback),
        ("clause-callback-resumes", "with g = Driver[s] { g.go() }"),
        ("callback-resumes-then-aborts", aborts),
    ]
    .map(|(label, fin)| (label, format!("{decls}{}{main}", sched(fin))));
    let refs: Vec<(&str, &str)> = cases.iter().map(|(l, s)| (*l, s.as_str())).collect();
    for inside in all_in_slice(&refs) {
        assert!(
            !inside.ir.contains("@w.foreign_entry"),
            "a plain callback is handed as itself"
        );
    }
    let path = "tests/corpus/accept/A-extern-callback-steps-foreign-entry.w";
    let ir = emit_ir(&std::fs::read_to_string(path).expect(path));
    assert!(
        ir.contains("@w.foreign_entry"),
        "a stepping callback is handed as its entry"
    );
}

/// The retire path of `examples/core/audio.w`'s real-time callback moves the displaced patch into
/// a slot `std::retire::Reclaimer::new` preallocated: neither the callback nor the reclaimer's
/// `retire_or_abort` and `retire` it calls allocate or free (the
/// destructor runs at `destroy rc`, outside the callback; decision 632).
#[test]
fn retire_realtime_callback_allocates_nothing() {
    let src = std::fs::read_to_string("examples/core/audio.w").expect("examples/core/audio.w");
    let ir = emit_ir(&src);
    let fns: Vec<&str> = (ir.split("\ndefine "))
        .filter(|f| {
            let head = f.lines().next().unwrap_or("");
            head.contains("@w.fn_audio_callback.")
                || head.contains("@w.fn_Reclaimer__std__retire__retire_")
        })
        .map(|f| &f[..f.find("\n}").expect("function end")])
        .collect();
    assert!(
        fns.iter().any(|f| f
            .lines()
            .next()
            .unwrap_or("")
            .contains("@w.fn_audio_callback.")),
        "audio_callback in the IR"
    );
    assert!(
        fns.iter()
            .any(|f| f.contains("@w.fn_Reclaimer__std__retire__retire_or_abort_")),
        "audio_callback retires through the reclaimer:\n{}",
        fns.join("\n")
    );
    for body in &fns {
        for banned in [
            "@weir_rt_heap_alloc(",
            "@weir_rt_heap_free(",
            "@weir_rt_frame_alloc(",
        ] {
            assert!(!body.contains(banned), "{banned} in:\n{body}");
        }
    }
}

/// A task frame's header is `{ state, slot, link, step, backing, env, size }`, 48 bytes, in a
/// program with no task group (decisions 11132, 11133): `size` names the frame's class to the
/// frame magazines (decision 1742).
#[test]
fn task_header_is_seven_words() {
    let path = "tests/corpus/accept/A-exec-held-branch-destroyed-after.w";
    let ir = emit_ir(&std::fs::read_to_string(path).expect(path));
    let line = ir.lines().find(|l| l.starts_with("%s.weir.thdr = "));
    assert_eq!(
        line.expect("a task header"),
        "%s.weir.thdr = type { i32, i32, ptr, ptr, ptr, ptr, i64 }"
    );
}

/// Exit check 7: at `-O2`, `add[p](a, b)` on `i32` under `PanicIsFatal` lowers to one `add` +
/// overflow test (`@llvm.sadd.with.overflow.i32`) with the trap path marked cold (`!prof !0`,
/// calling `@weir_rt_fatal`) and no call on the fast path; `+%` lowers to a plain `add`.
#[test]
fn exit_check_fixed_int_add_and_wrap_at_opt() {
    let trap_src = r#"
fn step[p: Panic](a: i32, b: i32) -> i32 {
    add[p](a, b)
}
fn main[f: Fatal]() -> i32 {
    with p = PanicIsFatal[f] {
        let a = if coin() { 2000000000i32 } else { 100i32 };
        let b = if coin() { 1000000000i32 } else { 200i32 };
        step[p](a, b)
    }
}
"#;
    let wrap_src = r#"
fn wrap_step(a: i32, b: i32) -> i32 {
    a +% b
}
fn main() -> i32 {
    let a = if coin() { 2000000000i32 } else { 100i32 };
    let b = if coin() { 1000000000i32 } else { 200i32 };
    wrap_step(a, b)
}
"#;
    let [trap, wrap] = all_in_slice(&[("trap add i32", trap_src), ("wrap add i32", wrap_src)])
        .try_into()
        .expect("two cases");
    let topt = optimised(&trap.ir);
    assert!(
        topt.contains("@llvm.sadd.with.overflow.i32") && topt.contains("!prof !0"),
        "expected sadd.with.overflow.i32 and cold branch weight in -O2 IR:\n{topt}"
    );
    assert!(
        !topt.contains("fn_step")
            && !topt.contains("cl_PanicIsFatal_panic")
            && !topt.contains("with_body"),
        "step[p], PanicIsFatal.panic and with_body should be inlined at -O2:\n{topt}"
    );
    assert!(
        topt.contains("@weir_rt_fatal"),
        "expected cold trap branch to call @weir_rt_fatal at -O2:\n{topt}"
    );
    let wopt = optimised(&wrap.ir);
    assert!(
        !wopt.contains("with.overflow")
            && !wopt.contains("@weir_rt_fatal")
            && !wopt.contains("fn_wrap_step"),
        "+% at -O2 should be a plain add with no overflow test or call:\n{wopt}"
    );
}

/// core.md §1.3: a `[p]` site whose check the checker's facts entail is computed as its proved
/// form. bench/kernels/byte_hist's `scan` keeps `Panic` in its row, and its loop's facts entail
/// its byte index, histogram slot and counter, so its unoptimised IR has no trap; with the loop
/// bound loosened to `i <= buf.len()` no fact entails the index or the counter, and both checks
/// stay.
#[test]
fn entailed_trapping_sites_lower_unchecked() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("bench/kernels/byte_hist/byte_hist.weir");
    let src = std::fs::read_to_string(&path).expect("read byte_hist.weir");
    let loose = src.replace("while i < buf.len()", "while i <= buf.len()");
    assert_ne!(src, loose, "byte_hist's loop bound moved");
    let scan_ir = |src: &str| {
        let an = file_analysis(&path, src);
        let idx = an.accepted().expect("byte_hist is accepted");
        let ir = native::emit_llvm(&idx, EmitOpts::new(an.sources()))
            .expect("inside the slice")
            .ir;
        let f = (ir.split("\ndefine "))
            .find(|f| f.lines().next().is_some_and(|h| h.contains("@w.fn_scan")))
            .expect("`scan` is lowered");
        f[..f.find("\n}").expect("`scan` ends")].to_string()
    };
    let traps = |f: &str| f.contains("@weir_rt_fatal") || f.contains(".with.overflow.");
    let entailed = scan_ir(&src);
    assert!(
        !traps(&entailed),
        "`scan`'s entailed sites should lower unchecked:\n{entailed}"
    );
    let checked = scan_ir(&loose);
    assert!(
        checked.contains("@weir_rt_fatal_bounds") && checked.contains(".with.overflow."),
        "`scan` under `i <= buf.len()` should keep its index and counter checks:\n{checked}"
    );
}

/// `WEIR_KEEP_ELIDED=1` (docs/commands.md), the reference differential's build: byte_hist's
/// `scan` keeps each entailed site's check, and a failure of one halts `an entailed check
/// failed` at the site, never through `Panic` (no `index out of bounds` halt).
#[test]
fn keep_elided_keeps_entailed_checks_as_aborts() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("bench/kernels/byte_hist/byte_hist.weir");
    let dir = Scratch::new("elided-cache");
    let mut emit = Command::new(env!("CARGO_BIN_EXE_weir"));
    emit.args(["build", "--emit-llvm"])
        .arg(&path)
        .env("XDG_CACHE_HOME", dir.path());
    let plain = emit
        .env_remove("WEIR_KEEP_ELIDED")
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert!(plain.status.success());
    assert!(
        !String::from_utf8(plain.stdout)
            .unwrap()
            .contains("c\"an entailed check failed")
    );
    let out = emit
        .env("WEIR_KEEP_ELIDED", "1")
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ir = String::from_utf8(out.stdout).expect("IR is UTF-8");
    let msg = (ir.lines())
        .find(|l| l.contains("c\"an entailed check failed"))
        .and_then(|l| l.split(' ').next())
        .expect("the abort's message is emitted");
    let scan = (ir.split("\ndefine "))
        .find(|f| f.lines().next().is_some_and(|h| h.contains("@w.fn_scan")))
        .expect("`scan` is lowered");
    let scan = &scan[..scan.find("\n}").expect("`scan` ends")];
    assert!(
        scan.contains(&format!("{msg},")) && scan.contains(".with.overflow."),
        "`scan` should keep its entailed checks as aborts:\n{scan}"
    );
    assert!(
        !scan.contains("@weir_rt_fatal_bounds"),
        "an entailed index check should abort, not panic:\n{scan}"
    );
}

/// Each `[p]` arithmetic form with a proved form (`add`, `sub`, `div`, `rem`, `shl`, `shr`) is
/// computed unchecked where its facts entail its check (core.md §1.3): `ops`'s guards entail
/// all six, so its unoptimised IR calls nothing and tests no overflow; without them every
/// site keeps its check.
#[test]
fn entailed_arithmetic_sites_lower_unchecked() {
    let body = "add[p](x, 1u32) +% sub[p](x, 1u32) +% div[p](x, k) +% rem[p](x, k) +% shl[p](x, k) +% shr[p](x, k)";
    let guarded = format!(
        "fn ops[p: Panic](x: u32, k: u32) -> u32 {{
    if x < 100u32 {{ if x >= 1u32 {{ if k >= 1u32 {{ if k < 8u32 {{ {body} }} else {{ 0u32 }} }} else {{ 0u32 }} }} else {{ 0u32 }} }} else {{ 0u32 }}
}}
fn main[f: Fatal]() -> u32 {{
    with p = PanicIsFatal[f] {{
        let x = if coin() {{ 7u32 }} else {{ 200u32 }};
        ops[p](x, 3u32)
    }}
}}
"
    );
    let open = guarded.replace("if x < 100u32 {", "if true {");
    let ops = |src: &str| {
        let ir = emit_ir(src);
        let f = (ir.split("\ndefine "))
            .find(|f| f.lines().next().is_some_and(|h| h.contains("@w.fn_ops")))
            .expect("`ops` is lowered");
        f[..f.find("\n}").expect("`ops` ends")].to_string()
    };
    let checked = |f: &str| f.contains("call ") || f.contains(".with.overflow.");
    let entailed = ops(&guarded);
    assert!(
        !checked(&entailed),
        "`ops`'s entailed sites should lower unchecked:\n{entailed}"
    );
    let unguarded = ops(&open);
    assert!(
        checked(&unguarded),
        "`ops` without `x < 100` should keep its checks:\n{unguarded}"
    );
}

#[test]
fn fixed_width_integers_and_panic_sites_differential() {
    let cases = [
        (
            "all 10 fixed-width integer types as main outcomes, comparisons and conversions",
            r#"
fn check_signed() -> i64 {
    let a: i8 = 0i8 -% 120i8;
    let b: i16 = from<i8, i16>(a) -% 1000i16;
    let c: i32 = from<i16, i32>(b) *% 100i32;
    let d: isize = from<i32, isize>(c) +% 7isize;
    let e: i64 = from<isize, i64>(d);
    if a < 0i8 { if b <= 0i16 { if c < 0i32 { if d < 0isize { e } else { 0i64 } } else { 0i64 } } else { 0i64 } } else { 0i64 }
}
fn main() -> u64 {
    let s = check_signed();
    let u1: u8 = wrap<i64, u8>(s);
    let u2: u16 = from<u8, u16>(u1) +% 500u16;
    let u3: u32 = from<u16, u32>(u2) *% 3u32;
    let u4: usize = from<u32, usize>(u3) +% 1usize;
    let u5: u64 = from<usize, u64>(u4);
    let sat_neg = sat<i64, u8>(s);
    let sat_big = sat<u32, i8>(300u32);
    let tf_ok = match try_from<i16, i8>(0i16 -% 100i16) { Some(v) => wrap<i8, u8>(v), None => 0u8 };
    let tf_err = match try_from<i16, u8>(0i16 -% 1i16) { Some(v) => v, None => 9u8 };
    u5 +% from<u8, u64>(sat_neg +% wrap<i8, u8>(sat_big) +% tf_ok +% tf_err)
}
"#,
        ),
        (
            "trapping add/sub/mul/div/rem and unwrap/expect under PanicIsFatal, RtFailsafe, root Panic and catching raise handler",
            r#"
handler CatchI32 for Panic {
    raise panic(m: Str) { event(m); 0i32 -% 1i32 }
}
fn main[pn: Panic, f: Fatal, at: Signal, pr: Process]() -> i32 {
    if coin() {
        if coin() {
            // Root Panic fatal trap on signed MIN / -1
            let min_i32: i32 = 0i32 -% 2147483647i32 -% 1i32;
            return div[pn](min_i32, 0i32 -% 1i32)
        } else {
            // PanicIsFatal trap on unwrap None
            return with p = PanicIsFatal[f] {
                unwrap<i32>[p](None<i32>)
            }
        }
    } else if coin() {
        // RtFailsafe trap on overflow
        return with p = RtFailsafe[at, pr] {
            mul[p](100000i32, 100000i32)
        }
    } else {
        let c1 = with p = CatchI32 { add[p](2000000000i32, 1000000000i32) };
        let c2 = with p = CatchI32 { sub[p](0i32 -% 2000000000i32, 1000000000i32) };
        let c3 = with p = CatchI32 { rem[p](10i32, 0i32) };
        let c4 = with p = CatchI32 { expect<i32>[p](checked_div(10i32, 0i32), "div_zero_opt") };
        let s_mul_pos = saturating_mul(100000i32, 100000i32);
        let s_mul_neg = saturating_mul(0i32 -% 100000i32, 100000i32);
        let chk_min = checked_rem(0i32 -% 2147483647i32 -% 1i32, 0i32 -% 1i32);
        let cm = match chk_min { Some(v) => v, None => 5i32 };
        c1 +% c2 +% c3 +% c4 +% (s_mul_pos +% s_mul_neg) +% cm
    }
}
"#,
        ),
        (
            "main returning u64 above i64::MAX",
            "fn main() -> u64 { 18446744073709551615u64 }\n",
        ),
        (
            "main returning negative i8",
            "fn main() -> i8 { 0i8 -% 42i8 }\n",
        ),
    ];
    all_in_slice(&cases);
}

/// Exit check 8: at `-O2`, `gen_get[pa](g)` lowers to a bounds/generation compare plus a load
/// with the panic path marked cold (`!prof`, calling `@weir_rt_fatal`), and a `Relaxed`
/// `fetch_add` lowers to a single `atomicrmw add … monotonic`.
#[test]
fn exit_check_pool_gen_get_and_atomic_fetch_add_at_opt() {
    let pool_src = r#"
struct Node: forget copy { val: Int }
fn read_node<r: region>[pa: Panic](g: Gen[r] Node) -> Int {
    gen_get[pa](g).val
}
fn main[al: Alloc, f: Fatal]() -> Int {
    with pa = PanicIsFatal[f] {
        let p = pool[al]();
        let g1 = gen_new(p, Node { val: 42 });
        let g2 = gen_new(p, Node { val: 7 });
        let h = if coin() { g1 } else { g2 };
        let res = read_node[pa](h);
        destroy p;
        res
    }
}
"#;
    let atomic_src = r#"
fn bump(a: &Atomic[Int], delta: Int) -> Int {
    fetch_add(a, delta, Relaxed)
}
fn main() -> Int {
    let c = atomic(10);
    let d = if coin() { 5 } else { 20 };
    let old = bump(&c, d);
    old +% atomic_load(&c, Relaxed)
}
"#;
    let [pool, atomic] =
        all_in_slice(&[("pool gen_get", pool_src), ("atomic fetch_add", atomic_src)])
            .try_into()
            .expect("two cases");
    let popt = optimised(&pool.ir);
    assert!(
        (popt.contains("icmp ult i32") || popt.contains("icmp ugt i32"))
            && (popt.contains("icmp eq i32") || popt.contains("icmp ne i32"))
            && popt.contains("!prof !")
            && popt.contains("@weir_rt_fatal"),
        "expected bounds/generation compare, load, and cold panic path in -O2 IR for gen_get:\n{popt}"
    );
    assert!(
        !popt.contains("fn_read_node") && !popt.contains("cl_PanicIsFatal_panic"),
        "read_node and PanicIsFatal.panic should be inlined at -O2:\n{popt}"
    );
    let aopt = optimised(&atomic.ir);
    assert_eq!(
        aopt.matches("atomicrmw add ptr").count(),
        1,
        "expected a single atomicrmw add in -O2 IR:\n{aopt}"
    );
    assert!(
        aopt.contains("monotonic, align 8"),
        "expected monotonic ordering on Relaxed fetch_add in -O2 IR:\n{aopt}"
    );
}

/// Decision 7310: a closure, a `with` body and a `dyn` literal made in `f` reach the pool of the
/// region `f` is passed one for (`r` of its `&Gen[r] S`) at the pool's own address, which a
/// closure's environment and a `with` body's parameters carry and a `dyn` call passes per region
/// position of its signature. Each used to read its maker's place of that pool, a local in the
/// maker's numbering: the closure and the `with` body read their own local of that number as the
/// pool, which crashed `-O2` (`-O0` read the stack beside it and matched by luck), and the `dyn`
/// literal's instance crashed `-O0` and halted `stale pool handle` at `-O2`. The closure is
/// corpus case A-loan-received-handle-copy-handed-reader's shape without the `&mut`. The last
/// calls a `dyn mut` box through `&mut` of it, `call_dyn`'s borrowed callee.
#[test]
fn bodies_reach_a_passed_pool_at_its_address() {
    // `f[caps](h)` running `body` over the node of `h`, a handle into `main`'s pool.
    let prog = |caps: &str, body: &str| {
        let args: Vec<&str> = caps
            .split(", ")
            .map(|c| &c[..c.find(':').unwrap()])
            .collect();
        let main_caps = if caps.starts_with("al: Alloc") {
            caps.to_string()
        } else {
            format!("al: Alloc, {caps}")
        };
        format!(
            "struct S: forget copy {{ v: Int }}
effect T {{ tail op tick() -> Int; }}
handler K for T {{ tail tick() {{ 1 }} }}
fn run0(g: fn() -> Unit) -> Unit {{ g() }}
fn f<r: region>[{caps}](h: &Gen[r] S) -> Int {{ {body} }}
fn main[{main_caps}]() -> Int {{
    let pl = pool[al]();
    let b = gen_new(pl, S {{ v: 2 }});
    let v = f[{}](&b);
    destroy pl;
    v
}}
",
            args.join(", ")
        )
    };
    let closure = prog(
        "pn: Panic",
        "run0(|| -> Unit { (*[pn] *h).v = (*[pn] *h).v +% 5; }); (*[pn] *h).v",
    );
    let with = prog(
        "pn: Panic",
        "with k = K { (*[pn] *h).v = 7; k.tick() } +% (*[pn] *h).v",
    );
    let dyn_lit = prog(
        "al: Alloc, fr: Free, pn: Panic",
        "let d = dyn[al] fn[p: Panic] |x: &Gen[r] S| -> Int { (*[p] *x).v = 9; 1 };
    let z = d[pn](h);
    destroy[fr] d;
    z +% (*[pn] *h).v",
    );
    let dyn_borrowed = prog(
        "al: Alloc, fr: Free, pn: Panic",
        "let d = dyn[al] mut fn[p: Panic] |x: &Gen[r] S| -> Int { (*[p] *x).v = 4; 1 };
    let rd = &mut d;
    let z = rd[pn](h);
    destroy[fr] d;
    z +% (*[pn] *h).v",
    );
    all_in_slice(&[
        ("closure, a passed pool", &closure),
        ("with body, a passed pool", &with),
        ("dyn literal, a passed pool", &dyn_lit),
        (
            "dyn mut box called through &mut, a passed pool",
            &dyn_borrowed,
        ),
    ]);
}

/// A portable callback parameter, and a let-bound capability-parameterised closure.
#[test]
fn portable_callback_and_cap_closure_differential() {
    let src = r#"
struct Num: forget { v: Int }
fn run_port(f: fn(Int) -> Int within edges {A} portable, x: Int) -> Int {
    f(x) +% f(x +% 1)
}
fn main[al: Alloc]() -> Int {
    let mk = for<r: region>[a: Alloc[r]] |n: Int| -> Box[r] Num {
        new[a] Num { v: n *% 2 }
    };
    let s = arena[al]();
    let v = with s {
        let b = mk[s.alloc](10);
        let n = b.v;
        destroy b;
        n
    };
    let k = 5;
    run_port(|x: Int| -> Int { x +% k }, v)
}
"#;
    in_slice("portable callback and capability closure", src);
}

/// A recursive call hands its callee a fresh literal whose `Panic` parameter the callee serves
/// with its own handler. The literal is one template in every instance of `guard` (one per
/// source literal and lowering context), so the recursive call is specialised to it and reaches
/// the instance already made: a direct call under the callee's handler, inside the slice
/// (decision 1780). `A-closure-recursive-cap-handoff` runs the shape in the corpus differential;
/// here the literal that captures the callback it was handed, whose function would differ per
/// depth without end, still leaves the slice rather than run under the root's `Panic`.
#[test]
fn closure_cap_handed_on_by_recursion() {
    assert_eq!(in_slice("recursive guard", RECURSIVE_GUARD).counts, vec![0]);
    match differential(
        "recursive guard capturing f",
        &analysis(RECURSIVE_GUARD_CAPTURING),
    ) {
        Ok(Diff::Outside(o)) => assert!(
            o.what
                .contains("supplying a closure's capability another handler"),
            "{}",
            o.what
        ),
        d => panic!("expected outside the slice: {d:?}"),
    }
}

/// A generic function whose callback's row names declared effects (a `raise` and a `tail`
/// one), handed a fresh callback by code its own callback calls, one to four deep, as a literal,
/// a function item and a let-bound closure, and through recursion in the generic
/// (`tests/native/callback_declared_row_nested.weir`): every call is specialised to its literal.
/// `LowerCtx::specialises` refused once the generic was on the lowering stack twice and the
/// literal new since its last entry, so from the third level the literal's value, a stub, was
/// called indirectly and the binary halted where `weir run` answers (docs/research/selfhost.md
/// gap 32).
#[test]
fn callback_declared_row_nested_differential() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/native/callback_declared_row_nested.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    let inside = inside(
        "callback_declared_row_nested.weir",
        &file_analysis(&path, &src),
    );
    let out = Bin::compile(&inside.ir, BuildOpts::O0).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value -95436667\ntrace: \n", "as `weir run`");
}

/// Decision 1780's growth still ends the build: literals capturing the callback their generic
/// was handed, through recursion in it (`tests/native/callback_capturing_grows.weir`), leave
/// one instance unspecialised, and its indirect call of a literal with a declared effect's
/// capability parameter is refused as the IR is emitted, before any optimisation level applies.
/// The call passed a root `Panic` as its site, a `Str` where the literal's function takes a
/// `Ptr`, so the refusal's signature test missed it and the binary halted where `weir run`
/// answers.
#[test]
fn callback_capturing_grows_refused() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/callback_capturing_grows.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    match differential("callback_capturing_grows.weir", &file_analysis(&path, &src)) {
        Ok(Diff::Outside(o)) => assert_eq!(
            o.what,
            "an indirect call of a closure with capability parameters"
        ),
        d => panic!("expected outside the slice: {d:?}"),
    }
}

/// Callbacks of three types differing only in their row's effect (`Panic`, `Fatal`, an arena's
/// `Alloc`), each reaching an unspecialised instance's indirect call through literals capturing
/// it (`tests/native/callback_effects_distinct.weir`): the calls share one signature, every
/// capability a `Ptr`, and the refusal of a call supplying what a literal's function does not
/// run as took each to reach the others' literals and refused the program (the `Panic` and
/// `Fatal` pair only once a root `Panic` passed as a `Ptr` there). A call reaches only literals
/// of its own callback type, effects included.
#[test]
fn callback_effects_distinct_differential() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/callback_effects_distinct.weir");
    let src = std::fs::read_to_string(&path).expect("read case");
    inside(
        "callback_effects_distinct.weir",
        &file_analysis(&path, &src),
    );
}

const RECURSIVE_GUARD: &str = r#"
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% guard(fn[p: Panic] || -> Int { p.panic("inner") }, n -% 1) } else { v }
}
fn main() -> Int { guard(fn[p: Panic] || -> Int { p.panic("outer") }, 1) }
"#;

const RECURSIVE_GUARD_CAPTURING: &str = r#"
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% guard(fn[p: Panic] || -> Int { f[p]() +% 1 }, n -% 1) } else { v }
}
fn main() -> Int { guard(fn[p: Panic] || -> Int { p.panic("outer") }, 2) }
"#;

/// `RECURSIVE_GUARD_CAPTURING`'s shape with `Alloc` and `Free` parameters: each indirect call of
/// the captured callback supplies the root's allocator, which the literal's function was bound
/// to, so it runs as supplied (`closures::runs_as_supplied`) and the program stays inside the
/// slice, its allocations and frees as the interpreter's.
#[test]
fn closure_cap_handed_on_as_bound() {
    in_slice(
        "recursive alloc guard capturing f",
        RECURSIVE_ALLOC_GUARD_CAPTURING,
    );
}

const RECURSIVE_ALLOC_GUARD_CAPTURING: &str = r#"
struct P: forget { x: Int }
fn guard[al: Alloc, fr: Free](f: fn[a: Alloc, r: Free]() -> Int, n: Int) -> Int {
    let v = f[al, fr]();
    if n > 0 {
        let g = fn[a: Alloc, r: Free] || -> Int {
            let b = new[a] P { x: n };
            let y = b.x;
            destroy[r] b;
            y +% f[a, r]()
        };
        v +% guard[al, fr](g, n -% 1)
    } else { v }
}
fn main[al: Alloc, fr: Free]() -> Int { guard[al, fr](fn[a: Alloc, r: Free] || -> Int { 1 }, 2) }
"#;

/// `weir build`'s flags and exit codes. The built program's `\r` and `\n` escapes in a `Str`
/// literal reach the binary as the bytes they name, and `str_len` counts them (decision 389).
#[test]
fn cli_weir_build_flags_and_exit_codes() {
    let dir = Scratch::new("cli-build");

    // 1. Valid program inside slice -> exit 0, binary runs with --coins
    let ok_file = dir.join("ok.w");
    std::fs::write(
        &ok_file,
        "fn main() -> Int {\n    if str_len(\"a\\r\\nb\") == 4 { event(\"len4\") } else { event(\"bad\") };\n    event(\"a\\r\\nb\");\n    if coin() { event(\"t\"); 10 } else { event(\"f\"); 20 }\n}\n",
    )
    .unwrap();
    let bin_out = dir.join("ok_bin");
    let st = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "-O", "-o"])
        .arg(&bin_out)
        .arg(&ok_file)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(
        st.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&st.stderr)
    );
    let run_t = Command::new(&bin_out)
        .env("WEIR_DEVICE", "sim")
        .rt(&["--report", "--coins", "0"])
        .output_within(RUN_LIMIT)
        .unwrap();
    assert_eq!(run_t.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&run_t.stdout),
        "outcome: value 10\ntrace: len4, a\r\nb, t\n"
    );
    // A `--coins` path is the indices of its `true` answers (decision 4520): the old
    // `true`/`false` items, an index out of order and a non-number are refused, exit 2.
    for bad in ["true", "3,2", "1,x"] {
        let refused = Command::new(&bin_out)
            .env("WEIR_DEVICE", "sim")
            .rt(&["--report", "--coins", bad])
            .output_within(RUN_LIMIT)
            .unwrap();
        assert_eq!(refused.status.code(), Some(2), "--coins {bad}");
        assert!(
            String::from_utf8_lossy(&refused.stderr)
                .contains("`--coins` takes the increasing indices of the `true` answers"),
            "--coins {bad}: {}",
            String::from_utf8_lossy(&refused.stderr)
        );
    }

    // 2. --emit-llvm prints LLVM IR to stdout
    let ll_out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "--emit-llvm"])
        .arg(&ok_file)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(ll_out.status.code(), Some(0));
    assert!(!ll_out.stdout.is_empty());

    // 3. Checker error -> exit 1
    let bad_file = dir.join("bad.w");
    std::fs::write(&bad_file, "fn main() -> Int { unknown_var }\n").unwrap();
    let bad_st = Command::new(env!("CARGO_BIN_EXE_weir"))
        .arg("build")
        .arg(&bad_file)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(bad_st.status.code(), Some(1));

    // 4. Construct outside the native slice -> exit 2
    let out_file = dir.join("outside.w");
    std::fs::write(&out_file, RECURSIVE_GUARD_CAPTURING).unwrap();
    let out_st = Command::new(env!("CARGO_BIN_EXE_weir"))
        .arg("build")
        .arg(&out_file)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(out_st.status.code(), Some(2));

    // 5. Missing clang -> exit 7
    let no_clang = Command::new(env!("CARGO_BIN_EXE_weir"))
        .env("WEIR_CLANG", "/nonexistent/clang-binary-weir-test")
        .args(["build", "-o"])
        .arg(dir.join("out_none"))
        .arg(&ok_file)
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(no_clang.status.code(), Some(7));
}

/// A recursion that makes a new instance of itself at each call has no finite monomorphisation:
/// `weir build` refuses it (exit 2, naming the function and its latest instance) once an
/// instance is lowered inside `INSTANCE_DEPTH` (128) of its own, where it used to run without
/// end (NativeFollow 6002). Here a suspending handler installed around the recursive call
/// (`Drop0` holds its continuation in its queue; a tail-resumptive one runs in place, one
/// instance for every installation, decision 11020) is a new instance per installation; the
/// program checks and runs in the interpreter. A forwarding one, which grows the capability
/// chain, `weir check` refuses (W-Type clause 13, decision 15353), so `weir build` does too.
#[test]
fn growing_instances_refused() {
    const FORWARD: &str = "effect Log {\n    fn log(x: Int) -> Int;\n}\n\
        handler Base for Log {\n    fn log(x) {\n        x\n    }\n}\n\
        handler Fwd for Log with down: Log {\n    fn log(x) {\n        down.log(x +% 1)\n    }\n}\n\
        fn lvl(n: Int) -> Int with Log {\n    if n == 0 { log(1) } else { let a = with Fwd { lvl(n -% 1) }; a +% log(n) }\n}\n\
        fn main() -> Int {\n    with Base { lvl(5) }\n}\n";
    const SUSPEND: &str = "use std::sched::{drop_empty, pop, push, queue};\n\neffect Push {\n    linear fn yield(x: Int);\n}\n\
        handler Sum(mut t: Int) for Push {\n    fn yield(x) cont k {\n        self.t +%= x;\n        resume k(())\n    }\n}\n\
        handler Drop0(mut q: Queue<Unit, linear>) for Push {\n    fn yield(x) cont k {\n        push(self.q, k);\n        let j = pop(self.q);\n        resume j(())\n    }\n    finally {\n        drop_empty(self.q)\n    }\n}\n\
        fn lvl(n: Int) -> Int with Push, Alloc {\n    yield(n);\n    if n == 0 { 0 } else { let w = with Drop0(queue()) { lvl(n -% 1) }; w +% 1 }\n}\n\
        fn main() -> Int with Alloc {\n    with Sum(0) { lvl(10) }\n}\n";
    let dir = Scratch::new("growing-instances");
    let file = dir.join("forward.weir");
    std::fs::write(&file, FORWARD).unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "--emit-llvm"])
        .arg(&file)
        .output_within(RUN_LIMIT)
        .unwrap();
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert_eq!(build.status.code(), Some(1), "forward: {stderr}");
    assert!(
        stderr.contains("error[W-Type]: `lvl` is instantiated inside its own instances"),
        "forward: {stderr}"
    );
    let file = dir.join("suspend.weir");
    std::fs::write(&file, SUSPEND).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_weir"))
        .arg("run")
        .arg(&file)
        .output_within(RUN_LIMIT)
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "weir run: {run:?}");
    let build = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "--emit-llvm"])
        .arg(&file)
        .output_within(RUN_LIMIT)
        .unwrap();
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert_eq!(build.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("`lvl` is instantiated inside 128 of its own instances")
            && stderr.contains("`lvl[Drop0, Alloc]`"),
        "{stderr}"
    );
    // The chain of instances it was met in: the innermost eight, how many more, `main`.
    let shown = format!(", in `lvl` at {}:", file.display());
    assert_eq!(stderr.matches(&shown).count(), 8, "{stderr}");
    let main_at = format!(" more, in `main` at {}:", file.display());
    assert!(stderr.trim_end().contains(&main_at), "{stderr}");
}

/// Decision 15350: one value's glue can need two capabilities of an effect serving different
/// regions (decision 7297 refused it, keying glue capabilities by effect alone). `Three`'s
/// glue takes the heap's `Alloc` (`TL`) for `B[heap]`'s `drop` block, the arena's (`TR`) for
/// `B[a]`'s, and for `U`'s, which names no region, the site's innermost (`TR`), as the
/// interpreter's `DropCaps::Site` resolves each: bare, with explicit capabilities in either
/// order, and as an `Rc`'s payload, whose release passes them in a capability pack whose
/// `Free` slots its glue binds before its effects' (bound after, the heap's `Free` slot, `TL`,
/// was the innermost `Alloc` `U`'s glue took).
#[test]
fn drop_glue_takes_an_effect_per_region() {
    const PRE: &str = r#"
handler TL[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("L+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("L-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler TR[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("R+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("R-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct B: destruct { c: Box[home] Int } drop[al: Alloc[home]] { let t = new[al] (7); destroy t; event("B") }
struct U: destruct { c: Box[home] Int } drop[al: Alloc] { let t = new[al] (7); destroy t; event("U") }
struct A: destruct { b: Box[home] B[home] }
struct Three<T, V, W>: destruct { x: T, y: V, u: W }
"#;
    let main = |destroy: &str| {
        format!(
            "{PRE}fn k<r: region>[al: Alloc[heap], ar: Alloc[r]](t: Three<A[heap], A[r], U[heap]>) -> Int {{
    {destroy};
    0
}}
fn main[al: Alloc]() -> Int {{
    let a = arena[al]();
    with a {{ with tl = TL[al] {{ with tr = TR[a.alloc] {{
        let y: A[a] = A {{ b: new[tr] B {{ c: new[tr] (2) }} }};
        let x: A[heap] = A {{ b: new[tl] B {{ c: new[tl] (1) }} }};
        let u: U[heap] = U {{ c: new[tl] (3) }};
        k[tl, tr](Three<A[heap], A[a], U[heap]> {{ x: x, y: y, u: u }})
    }} }} }}
}}
"
        )
    };
    // A `Free[heap]` innermost beside the heap's `Alloc`: `B[heap]`'s `drop[al: Alloc[home]]`
    // takes the `Alloc` serving the heap, not the `Free` serving it.
    let beside_free = format!(
        "{PRE}fn k<r: region>[al: Alloc[heap], ar: Alloc[r], fr: Free[heap]](t: Three<A[heap], A[r], U[heap]>, bx: Box[heap] Int) -> Int {{
    destroy t;
    destroy[fr] bx;
    0
}}
fn main[al: Alloc, fr: Free]() -> Int {{
    let a = arena[al]();
    with a {{ with tl = TL[al] {{ with tr = TR[a.alloc] {{
        let y: A[a] = A {{ b: new[tr] B {{ c: new[tr] (2) }} }};
        let x: A[heap] = A {{ b: new[tl] B {{ c: new[tl] (1) }} }};
        let u: U[heap] = U {{ c: new[tl] (3) }};
        k[tl, tr, fr](Three<A[heap], A[a], U[heap]> {{ x: x, y: y, u: u }}, new[tl] (9))
    }} }} }}
}}
"
    );
    all_in_slice(&[
        ("two-alloc-beside-free", &*beside_free),
        ("two-alloc-destroy", &*main("destroy t")),
        ("two-alloc-destroy-heap", &*main("destroy[al] t")),
        ("two-alloc-destroy-both", &*main("destroy[al, ar] t")),
        (
            "two-alloc-destroy-both-swapped",
            &*main("destroy[ar, al] t"),
        ),
        ("two-alloc-rc", &*main("let c = rc[al](t); destroy c")),
    ]);
}

/// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
/// empty enum) is unreachable, so using it at another type, or projecting, matching or
/// dereferencing it, lowers.
#[test]
fn never_binding_dead_code_differential() {
    let cases = [
        (
            "never payload used at Int",
            "enum E: forget { A(!), B(Int) }\nfn f(e: E) -> Int { match e { A(x) => x, B(n) => n } }\nfn main() -> Int { f(B(4)) }\n",
        ),
        (
            "never payload used at Str, a struct and in arithmetic",
            r#"
enum E: forget { A(!), B(Int) }
struct P: forget { a: Int, b: Str }
fn f(e: E) -> Int {
    match e {
        A(x) => { let s: Str = x; let p: P = x; let n: Int = x +% 1; let q = x; n },
        B(n) => n,
    }
}
fn main() -> Int { f(B(4)) }
"#,
        ),
        (
            "never payload field, match and deref",
            r#"
enum E: forget { A(!), B(Int) }
fn f(e: E) -> Int { match e { A(x) => x.foo, B(n) => n } }
fn g(e: E) -> Int { match e { A(x) => match x { Some(y) => y, None => 0 }, B(n) => n } }
fn h(e: E) -> Int { match e { A(x) => *x, B(n) => n } }
fn main() -> Int { f(B(4)) +% g(B(5)) +% h(B(6)) }
"#,
        ),
        (
            "never op and closure parameters",
            r#"
enum E: forget { A(!), B(Int) }
struct P: forget { a: Int, b: Str }
effect K { tail op f(x: !) -> Int; tail op g() -> Int; }
handler H for K { tail f(x: !) { match x { Some(y) => y, None => 0 } } tail g() { 7 } }
fn main() -> Int {
    let c = |x: !| -> Int { x.foo };
    let d = |e: E| -> Int { match e { A(x) => { let p: P = x; p.a }, B(n) => n } };
    with k = H { k.g() +% d(B(3)) }
}
"#,
        ),
        (
            "by-borrow never payload",
            r#"
enum E: forget { A(!), B(Int) }
fn f(e: &E) -> Int { match &*e { A(x) => *x, B(n) => *n } }
fn g(e: &E) -> Str { match &*e { A(x) => { let s: Str = *x; s }, B(n) => "b" } }
fn main() -> Int { let e = B(9); let s = g(&e); f(&e) }
"#,
        ),
        (
            "struct holding never and empty enum payloads",
            r#"
struct S: forget { x: !, y: Int }
enum V: forget {}
enum E: forget { A(S), B(Int), C(V) }
fn get(e: E) -> Int {
    match e { A(s) => { let t: Str = s.x; s.y }, B(n) => n, C(v) => { let k: Str = match v {}; 0 } }
}
fn main() -> Int { get(B(3)) }
"#,
        ),
    ];
    all_in_slice(&cases);
}

/// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct
/// spelled like its mangled name keep distinct layouts.
#[test]
fn mangled_names_injective_differential() {
    let cases = [
        (
            "nested instance vs underscore name",
            r#"
struct One<A: copy>: forget copy { a: A }
struct One_Int: forget copy { a: Int, b: Int, c: Int }
struct Pair<X: copy, Y: copy>: forget copy { x: X, y: Y }
fn main() -> Int {
    let p = Pair<One<Int>, Int> { x: One<Int> { a: 1 }, y: 2 };
    let q = Pair<One_Int, Int> { x: One_Int { a: 10, b: 20, c: 30 }, y: 40 };
    let r = q.x;
    r.c +% q.y +% p.x.a +% p.y
}
"#,
        ),
        (
            "enum payload instances",
            r#"
struct One<A: copy>: forget copy { a: A }
struct One_Int: forget copy { a: Int, b: Int, c: Int }
enum Opt<T: copy>: forget copy { S(T), N }
fn first(o: Opt<One<Int>>) -> Int { match o { S(x) => x.a, N => 0 } }
fn second(o: Opt<One_Int>) -> Int { match o { S(x) => x.a +% x.b +% x.c, N => 0 } }
fn main() -> Int {
    let p = S<One<Int>>(One<Int> { a: 1 });
    let q = S<One_Int>(One_Int { a: 10, b: 20, c: 30 });
    first(p) +% second(q)
}
"#,
        ),
        (
            "same-size layouts with swapped fields",
            r#"
struct One<A: copy>: forget copy { a: A, b: Int }
struct One_Int: forget copy { b: Int, a: Int }
struct Pair<X: copy>: forget copy { x: X }
fn main() -> Int {
    let p = Pair<One<Int>> { x: One<Int> { a: 1, b: 2 } };
    let q = Pair<One_Int> { x: One_Int { b: 10, a: 20 } };
    let u = p.x;
    let v = q.x;
    u.a *% 1000 +% v.a
}
"#,
        ),
        (
            "instance vs a struct named like a mangled instance",
            r#"
struct One<A: copy>: forget copy { a: A }
struct One__M_Int: forget copy { a: Int, b: Int, c: Int }
fn main() -> Int {
    let p = One<Int> { a: 1 };
    let q = One__M_Int { a: 10, b: 20, c: 30 };
    p.a +% q.c
}
"#,
        ),
        (
            "frame with answer slot vs handler named like it",
            r#"
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { if coin() { abort(5) } else { 1 } } }
effect G { tail op get() -> Int; }
handler F__Int(a: Int, b: Int, c: Int) for G { tail get() { self.a +% self.b +% self.c } }
fn main() -> Int {
    let x = with e = F { e.op() };
    let y = with g = F__Int(10, 20, 30) { g.get() };
    x +% y
}
"#,
        ),
    ];
    all_in_slice(&cases);
}

/// A `raise` clause whose value names its own `let`s and an owner it creates: the `with`'s
/// answer type is inferred from them, not from the body's `!` (generator seed 817). The owner
/// is the clause's own, backed by a Δ_inst `Alloc`: an owner parameter depends on its backing,
/// which the unwinding may have ended (decision 641).
#[test]
fn raise_clause_answer_from_clause_locals_differential() {
    let src = r#"
struct N: forget { x: Int }
effect Bm { raise op boom(n: Int) -> !; }
handler HBm[al: Alloc] for Bm { raise boom(n: Int) { { let a = arena[al](); let r = alloc_ref(a, N { x: n }); r.x } } }
handler HGen for Bm { raise boom(n: Int) { let p = n +% 2; let q: Int = p +% 1; q } }
fn main[alloc: Alloc]() -> Int {
    let x = with b = HBm[alloc] { b.boom(5) };
    let y = with c = HGen { c.boom(4) };
    x +% y
}
"#;
    in_slice("raise clause locals", src);
}

/// `--tsan` instruments emitted code: the user function's machine code calls the tsan runtime,
/// and the binary runs as the interpreter does.
#[test]
fn tsan_build_instruments_emitted_code() {
    if tsan_skipped() {
        return;
    }
    let src = r#"
fn bump(a: &Atomic[Int], delta: Int) -> Int {
    fetch_add(a, delta, Relaxed)
}
fn main() -> Int {
    let c = atomic(10);
    let old = bump(&c, 5);
    old +% atomic_load(&c, Relaxed)
}
"#;
    let an = analysis(src);
    let t = typed(&an);
    let paths: Vec<Traced> = Paths::new(&t, Limits::default(), Events::Skip)
        .take(2)
        .collect();
    assert_eq!(paths.len(), 1);
    let want = format!("{}\n", an.sources().show(&paths[0].result));
    let opts = BuildOpts {
        sanitizer: Some(Sanitizer::Thread),
        ..BuildOpts::O0
    };
    let ir = native::emit_llvm(
        &t,
        EmitOpts {
            sanitizer: opts.sanitizer,
            ..EmitOpts::new(an.sources())
        },
    )
    .expect("inside the slice")
    .ir;
    let bin = Bin::compile(&ir, opts);
    let out = (bin.command(Device::Sim, opts.sanitizer))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert!(out.status.success(), "tsan binary failed: {out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), want);
    // clang links the tsan runtime statically, so `nm -u` lists none; inspect the user fn's calls.
    let nm = Command::new("nm")
        .arg(&bin.path)
        .output_within(TOOL_LIMIT)
        .expect("nm");
    let nm = String::from_utf8_lossy(&nm.stdout);
    let bump = (nm.lines())
        .filter_map(|l| l.split_whitespace().nth(2))
        .find(|s| s.starts_with("w.fn_bump."))
        .expect("bump is a symbol");
    let dis = Command::new("objdump")
        .args(["-d", "--no-show-raw-insn"])
        .arg(format!("--disassemble={bump}"))
        .arg(&bin.path)
        .output_within(TOOL_LIMIT)
        .expect("objdump");
    let dis = String::from_utf8_lossy(&dis.stdout);
    assert!(
        (dis.lines()).any(|l| l.contains("call")
            && ["<__tsan_read", "<__tsan_write", "<__tsan_atomic"]
                .iter()
                .any(|h| l.contains(h))),
        "user function makes no tsan memory-access call:\n{dis}"
    );
}

/// A program with a `par` site inside the native slice: a corpus accept case, `kvd.w` or
/// `kvd.weir`.
struct ParProgram {
    name: String,
    path: PathBuf,
    /// Each site's `line:col` and the handler that keeps it on one thread, if any.
    sites: Vec<(String, Option<String>)>,
    /// Present when every site runs on threads.
    threaded: Option<Threaded>,
}

/// A threadable program: its IR, plain and built `--tsan`, and the outcomes explored at the
/// default bound.
struct Threaded {
    ir: String,
    tsan_ir: String,
    runs: Vec<ExploredRun>,
}

/// The `par` programs, analysed once for every test that needs them.
static PAR_PROGRAMS: LazyLock<Vec<ParProgram>> = LazyLock::new(|| {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::case_files(root, "tests/corpus/accept");
    files.push(root.join("examples/core/kvd.w"));
    files.push(root.join("examples/kvd.weir"));
    let found = common::par_map(&files, |path| {
        let src = std::fs::read_to_string(path).expect("read case");
        // A `par` site is spelled `par[`: the rest need no analysis.
        if !src.contains("par[") {
            return None;
        }
        // A case's `//~ WEAK` budget: its threads' outputs that only weak memory explains.
        let weak = match common::annotations(&src, true) {
            Ok(common::Expect::Accept(run)) => run.weak.unwrap_or(0),
            _ => 0,
        };
        let an = file_analysis(path, &src);
        let sm = an.sources();
        let checked = an.accepted()?;
        let native::Emitted { ir, pars, .. } =
            native::emit_llvm(&checked, EmitOpts::new(sm)).ok()?;
        if pars.is_empty() {
            return None;
        }
        let sites = (pars.iter())
            .map(|p| {
                let loc = sm.loc(p.span);
                (format!("{}:{}", loc.line, loc.col), p.blocker.clone())
            })
            .collect();
        let threaded = pars.iter().all(|p| p.blocker.is_none()).then(|| Threaded {
            tsan_ir: native::emit_llvm(
                &checked,
                EmitOpts {
                    sanitizer: Some(Sanitizer::Thread),
                    ..EmitOpts::new(sm)
                },
            )
            .expect("lowers as without tsan")
            .ir,
            ir,
            runs: explored_runs(&checked, weak),
        });
        Some(ParProgram {
            name: path.file_name().unwrap().to_string_lossy().into_owned(),
            path: path.clone(),
            sites,
            threaded,
        })
    });
    found.into_iter().flatten().collect()
});

/// The lowering's verdict on each `par` site: threaded, or on one thread and why. `kvd`'s
/// `Workers` `par` is threaded.
#[test]
fn par_threadable_verdicts() {
    for kvd in ["kvd.w", "kvd.weir"] {
        let p = (PAR_PROGRAMS.iter().find(|p| p.name == kvd))
            .unwrap_or_else(|| panic!("{kvd} should have a `par` inside the native slice"));
        assert!(
            p.threaded.is_some(),
            "{kvd}'s par should be threadable: {:?}",
            p.sites
        );
    }
}

/// An explored outcome: its `outcome:` line, its events in run order, and each event's
/// happens-before predecessors.
struct ExploredRun {
    head: String,
    events: Vec<TraceEvent>,
    preds: Vec<Vec<usize>>,
}

impl ExploredRun {
    fn new(head: String, events: Vec<TraceEvent>) -> ExploredRun {
        let preds = (0..events.len())
            .map(|i| {
                (0..i)
                    .filter(|&j| Self::before(&events[j], &events[i]))
                    .collect()
            })
            .collect();
        ExploredRun {
            head,
            events,
            preds,
        }
    }

    /// Whether `a` happens before `b` (`a` recorded earlier in the run).
    fn before(a: &TraceEvent, b: &TraceEvent) -> bool {
        a.strand == b.strand || b.clock.get(a.strand).copied().unwrap_or(0) >= a.clock[a.strand]
    }

    /// Whether native output `got` has this run's outcome line and a trace that orders its
    /// events consistently with their happens-before order: OS threads may interleave
    /// unsynchronised events where the interpreter offers no preemption point.
    fn admits(&self, got: &str) -> bool {
        let mut lines = got.lines();
        let (Some(head), Some(trace), None) = (lines.next(), lines.next(), lines.next()) else {
            return false;
        };
        let Some(trace) = trace.strip_prefix("trace:") else {
            return false;
        };
        let trace = trace.strip_prefix(' ').unwrap_or(trace);
        let mut done = vec![false; self.events.len()];
        let mut dead = std::collections::HashSet::new();
        head == self.head && self.extend(trace, 0, &mut done, &mut dead)
    }

    /// Depth-first over enabled events matching `trace[pos..]`; a set of placed events fixes
    /// `pos`, so a set that failed once fails again.
    fn extend(
        &self,
        trace: &str,
        pos: usize,
        done: &mut Vec<bool>,
        dead: &mut std::collections::HashSet<Vec<bool>>,
    ) -> bool {
        if done.iter().all(|&d| d) {
            return pos == trace.len();
        }
        if dead.contains(done) {
            return false;
        }
        let sep = if pos == 0 { "" } else { ", " };
        for (i, e) in self.events.iter().enumerate() {
            if done[i] || self.preds[i].iter().any(|&j| !done[j]) {
                continue;
            }
            let rest = &trace[pos..];
            if rest.starts_with(sep) && rest[sep.len()..].starts_with(e.text.as_str()) {
                done[i] = true;
                if self.extend(trace, pos + sep.len() + e.text.len(), done, dead) {
                    return true;
                }
                done[i] = false;
            }
        }
        dead.insert(done.clone());
        false
    }
}

/// The distinct outcomes, with their events, of `idx`'s first `PAR_MAX_PATHS` paths.
fn explored_runs(idx: &weir::check::Index<'_>, weak: u32) -> Vec<ExploredRun> {
    let limits = Limits::default().with(Rare::Weak, weak);
    let distinct: BTreeSet<(String, Vec<TraceEvent>)> = (Paths::new(idx, limits, Events::Keep)
        .take(PAR_MAX_PATHS))
    .filter_map(|t| Some((t.head()?, t.events)))
    .collect();
    (distinct.into_iter())
        .map(|(head, events)| ExploredRun::new(head, events))
        .collect()
}

/// Preemptions per path of the guided search, far past the narrow set's two: a real lock or
/// hand-off order can need several switches in one run.
const SEARCH_PREEMPT: u32 = 16;

/// Weak-memory deviations per path of the guided search: an atomic load of a threaded run may
/// read a store older than the latest, which `weir explore --weak` meets (core.md §4).
const SEARCH_WEAK: u32 = 2;

/// `base` with one to three of its choices flipped and the tail after the last flip dropped:
/// a forced prefix whose later choices the run makes afresh (their arities are learned from
/// the run's `made`).
fn perturb(base: &[bool], rng: &mut SplitMix) -> Vec<bool> {
    if base.is_empty() {
        return Vec::new();
    }
    let mut forced = base.to_vec();
    let mut last = 0;
    for _ in 0..1 + rng.below(3) {
        let p = rng.below(base.len());
        forced[p] = !forced[p];
        last = last.max(p);
    }
    forced.truncate(last + 1);
    forced
}

/// A guided path that admits an output: its index in the walk, its preemptions and its choices.
struct Found {
    at: usize,
    preempts: usize,
    made: Vec<bool>,
}

/// Seeded random walk over `idx`'s paths at `SEARCH_PREEMPT`: each path perturbs the previous
/// one. The first path that admits `got`; `None` after `budget` paths.
fn search_admits(
    idx: &weir::check::Index<'_>,
    got: &str,
    seed: u64,
    budget: usize,
) -> Option<Found> {
    let limits =
        (Limits::DEFAULT.with(Rare::Preempt, SEARCH_PREEMPT)).with(Rare::Weak, SEARCH_WEAK);
    let mut rng = SplitMix::new(seed);
    let mut base = Vec::new();
    for at in 0..budget {
        let forced = if at == 0 {
            Vec::new()
        } else {
            perturb(&base, &mut rng)
        };
        let t = Traced::run(idx, limits, &forced, Events::Keep);
        let preempts = (t.choices())
            .filter(|&(b, k)| b && k == Choice::Preempt)
            .count();
        if let Some(head) = t.head()
            && ExploredRun::new(head, t.events).admits(got)
        {
            return Some(Found {
                at,
                preempts,
                made: t.made,
            });
        }
        base = t.made;
    }
    None
}

/// The guided search's seeds, tried in order for an output the narrow set does not admit.
const SEARCH_SEEDS: [u64; 4] = [1, 2, 3, 4];

/// Paths per seed of the guided search: `SEARCH_SEEDS.len() * SEARCH_BUDGET` per output.
const SEARCH_BUDGET: usize = 5_000;

/// Whether a guided path of `path` admits `got`, searched with each of `SEARCH_SEEDS` in turn;
/// else the reason, naming the seeds and budget.
fn guided_admits(path: &Path, got: &str) -> Result<String, String> {
    let src = std::fs::read_to_string(path).expect("read");
    let an = file_analysis(path, &src);
    let idx = an.accepted().expect("check");
    for seed in SEARCH_SEEDS {
        if let Some(f) = search_admits(&idx, got, seed, SEARCH_BUDGET) {
            return Ok(format!(
                "admitted by seed {seed} at walk path {} ({} preemptions, choices {})",
                f.at,
                f.preempts,
                CoinPath::of_coins(f.made)
            ));
        }
    }
    Err(format!(
        "no walk path admits it (seeds {SEARCH_SEEDS:?}, {SEARCH_BUDGET} paths each, \
         {SEARCH_PREEMPT} preemptions)"
    ))
}

/// Builds each threadable program with `sanitizer` and runs it 20 times on threads; every run
/// must exit 0 with nothing on stderr. A plain build's runs must also have the outcome line and
/// a trace ordered as an explored path's events are by happens-before: the narrow set
/// (`PAR_MAX_PATHS` paths at the default bound) is checked first, and an output it misses goes
/// to `guided_admits`. Returns the program count and the failures.
fn threaded_runs(sanitizer: Option<Sanitizer>) -> (usize, Vec<String>) {
    let progs: Vec<(&ParProgram, &Threaded)> = (PAR_PROGRAMS.iter())
        .filter_map(|p| Some((p, p.threaded.as_ref()?)))
        .collect();
    let opts = BuildOpts {
        opt: OptLevel::O2,
        sanitizer,
        ..BuildOpts::O0
    };
    let results = common::par_map(&progs, |&(p, t)| {
        let ir = match sanitizer {
            None => &t.ir,
            Some(Sanitizer::Thread) => &t.tsan_ir,
        };
        let bin = Bin::compile(ir, opts);
        for i in 0..20 {
            let out = (bin.command(Device::Sim, sanitizer))
                .output_within(RUN_LIMIT)
                .expect("run");
            let got = String::from_utf8_lossy(&out.stdout).into_owned();
            if !(out.status.code() == native::report_status(&got) && out.stderr.is_empty()) {
                return Some(format!(
                    "{} (run {i}, {}): got:\n{got}{}",
                    p.name,
                    out.status,
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            if sanitizer.is_some() || t.runs.iter().any(|r| r.admits(&got)) {
                continue;
            }
            match guided_admits(&p.path, &got) {
                Ok(how) => println!("{}: run {i} {how}", p.name),
                Err(why) => {
                    let heads: BTreeSet<&str> = t.runs.iter().map(|r| r.head.as_str()).collect();
                    return Some(format!(
                        "{} (run {i}): got:\n{got}no explored path admits it, nor {why}; \
                         narrow outcomes: {}",
                        p.name,
                        Vec::from_iter(heads).join(" | ")
                    ));
                }
            }
        }
        None
    });
    (progs.len(), results.into_iter().flatten().collect())
}

/// `par` on OS threads: 20 runs of every threadable program each have the outcome of one of
/// `weir explore`'s paths and a trace that path's happens-before order admits.
#[test]
fn par_threaded_membership() {
    let (n, failures) = threaded_runs(None);
    assert!(n >= 30, "expected at least 30 threadable programs, got {n}");
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

/// Decision 6620: OS threads may run another branch's first step before branch 0's, so the narrow
/// set (`explored_runs`, the default bound) admits each output below, which threaded runs of
/// these cases printed and `par_threaded_membership` refused under load before a `par`'s start
/// was a scheduling point: branch 1 took rank 0 before branch 0's first `fetch_add`.
#[test]
fn par_explored_set_admits_any_branch_first() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let refused: Vec<String> = [
        (
            "A-io-sys-run-timeout-zero-now.w",
            "outcome: value 10\ntrace: \n",
        ),
        (
            "A-par-handover-last-runnable.w",
            "outcome: value 102\ntrace: \n",
        ),
    ]
    .into_iter()
    .filter_map(|(case, got)| {
        let path = root.join("tests/corpus/accept").join(case);
        let src = std::fs::read_to_string(&path).expect("read case");
        let an = file_analysis(&path, &src);
        let idx = an.accepted().expect("check");
        let admitted = explored_runs(&idx, 0).iter().any(|r| r.admits(got));
        (!admitted).then(|| format!("{case}: no explored path admits {got:?}"))
    })
    .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// The same set built `--tsan`: no data race reported in 20 runs each (membership is
/// `par_threaded_membership`'s).
#[test]
fn par_threaded_tsan() {
    if tsan_skipped() {
        return;
    }
    let (_, failures) = threaded_runs(Some(Sanitizer::Thread));
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

/// Decision 4585: a `Blocking` program built `--tsan` runs to its end with no report. Its 200 tasks
/// each hold a thread for 20 ms, so every one of the executor's 256 threads has a shard of the
/// table when it goes quiet. `table_quiet` held every shard's lock at once, past the 128 locks
/// ThreadSanitizer's deadlock detector tracks per thread: its CHECK failed and the binary hung on
/// both real backends, every run (on the simulator the same build ran clean).
#[test]
fn blocking_tsan_real_backends() {
    if tsan_skipped() {
        return;
    }
    let src = "use std::net::{Net, Blocking};

fn main() -> Int with Alloc, Reactor, Sys, Threads {
    let done = atomic(0);
    with Blocking(slots(), atomic(false)) {
        for i in 0..200 {
            spawn(|| -> Unit {
                sleep(20000000);
                let _ = done.fetch_add(1, SeqCst);
            })
        }
    };
    done.load(SeqCst)
}
";
    let dir = Scratch::new("native-blocking-tsan");
    let file = dir.join("held.weir");
    std::fs::write(&file, src).expect("write held.weir");
    let an = file_analysis(&file, src);
    let tsan = Bin::of(&an, O2_TSAN);
    run_real_backends(
        &tsan,
        Some(Sanitizer::Thread),
        &[],
        5,
        "outcome: value 200\n",
    );
}

/// One `std::regex::Regex` shared by `&` between two tasks on `Pool`'s two workers, each searching
/// with a cache of its own (tests/std/regex_shared.weir), built `--tsan`: no data race reported in
/// 5 runs on each real backend.
#[test]
fn regex_shared_tsan() {
    if tsan_skipped() {
        return;
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/regex_shared.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/regex_shared.weir");
    let tsan = Bin::of(&file_analysis(&path, &src), O2_TSAN);
    run_real_backends(
        &tsan,
        Some(Sanitizer::Thread),
        &[],
        5,
        "outcome: value 32\n",
    );
}

/// Whether a TSan test is skipped: clang cannot link `-fsanitize=thread` here, and
/// `WEIR_ALLOW_NO_TSAN=1` allows the skip (without it the test fails).
fn tsan_skipped() -> bool {
    if *TSAN_LINKS {
        return false;
    }
    common::skip_or_fail(common::ALLOW_NO_TSAN, "clang cannot link -fsanitize=thread");
    true
}

/// Whether clang links a `-fsanitize=thread` program here, probed once.
static TSAN_LINKS: LazyLock<bool> = LazyLock::new(|| {
    let dir = Scratch::new("tsan-probe");
    let probe = dir.join("probe.c");
    std::fs::write(&probe, "int main(void) { return 0; }\n").expect("probe");
    Command::new(native::clang())
        .args(["-fsanitize=thread", "-o"])
        .arg(dir.join("probe"))
        .arg(&probe)
        .output_within(TOOL_LIMIT)
        .is_ok_and(|o| o.status.success())
});

/// Decision 388: two connections accepted and served under the completion executor, with the
/// accept's listener read as a `&Fd` handler field (R-Device clause 3). Each accepting task
/// spawns its successor before it serves. The helper's native runs match the interpreter's
/// outcomes and allocate the same count at -O0 and -O2. The count is the program's own: the sim's
/// device state is uncounted (decision 390); each of the two tables' state is one root allocation
/// of the 7 (decision 5660).
#[test]
fn accept_connections_differential() {
    let src = include_str!("native/accept_connections.w");
    assert_eq!(in_slice("accept_connections.w", src).counts, vec![7]);
}

/// The bounded runner kills a process that outlives its limit and reports `TimedOut`, so a hung
/// native binary fails its test instead of stalling the run.
#[test]
fn bounded_run_kills_a_hang() {
    let err = Command::new("sleep")
        .arg("600")
        .output_within(Duration::from_millis(200))
        .expect_err("sleep outlives the limit");
    assert_eq!(err.kind(), std::io::ErrorKind::TimedOut);
}

/// Decision 393: builds `examples/http/<main>` with `weir build -O`, from a scratch copy beside
/// `http.weir` and `port.weir` whose `let serve_port = 0;` switch is a held port, so the main
/// serves forever, and whose `let workers = 2;` is `workers` when given (the evented main).
/// Returns the scratch dir, the binary and the port.
fn build_http_main(main: &str, workers: Option<usize>) -> (Scratch, PathBuf, Port) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/http");
    let src = std::fs::read_to_string(root.join(main)).expect("http main");
    let from = "let serve_port = 0;";
    assert!(src.contains(from), "{main}: no `{from}` switch");
    let port = reserve_port();
    let dir = Scratch::new("http");
    for lib in ["http.weir", "port.weir"] {
        std::fs::copy(root.join(lib), dir.join(lib)).expect("library");
    }
    let file = dir.join(main);
    let mut serving = src.replace(from, &format!("let serve_port = {};", port.n));
    if let Some(n) = workers {
        let from = "let workers = 2;";
        assert!(serving.contains(from), "{main}: no `{from}` line");
        serving = serving.replace(from, &format!("let workers = {n};"));
    }
    std::fs::write(&file, serving).expect("main");
    let bin = dir.join(main.trim_end_matches(".weir"));
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "-O", "-o"])
        .arg(&bin)
        .arg(&file)
        .output_within(TOOL_LIMIT)
        .expect("build");
    assert!(
        out.status.success(),
        "{main}: build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    (dir, bin, port)
}

/// Decision 605: the HTTP self-tests (`examples/http/*_selftest.weir`, the closed world: the
/// clients in `clients.weir` connect, the server answers each, then stops) end as `weir run` does, by the
/// `//>` footer: the outcome exactly, the trace as the same events in any order (the clients run
/// concurrently), on the simulator and both real backends, threaded and under `--sequential-par`
/// (decision 2540). Each client task is spawned through a `held` parameter by a function that
/// returns before the task runs, so its `copy` captures (the port) must live in the task.
#[test]
fn http_closed_world_matches_interpreter() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/http");
    for main in ["evented_selftest.weir", "blocking_selftest.weir"] {
        let src = std::fs::read_to_string(root.join(main)).expect("http main");
        let footer: Vec<&str> = src.lines().filter_map(|l| l.strip_prefix("//> ")).collect();
        let [outcome, trace] = footer[..] else {
            panic!("{main}: expected an outcome and a trace footer")
        };
        let mut want: Vec<&str> = trace
            .strip_prefix("trace: ")
            .expect("trace line")
            .split(", ")
            .collect();
        want.sort_unstable();
        // The real backends listen on a held port (`Port`), not the fixed one, so runs cannot
        // collide.
        let fixed = "const PORT: u16 = 18080;";
        assert!(
            src.contains(fixed),
            "{main}: no `{fixed}` closed-world port"
        );
        let dir = Scratch::new("http-closed");
        for lib in ["http.weir", "clients.weir"] {
            std::fs::copy(root.join(lib), dir.join(lib)).expect("library");
        }
        let file = dir.join(main);
        let port = reserve_port();
        let held = format!("const PORT: u16 = {};", port.n);
        std::fs::write(&file, src.replace(fixed, &held)).expect("main");
        let bin = dir.join(main.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(&file)
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{main}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for (device, args) in [Device::Sim, Device::Uring, Device::Epoll]
            .into_iter()
            .flat_map(|d| [(d, &[][..]), (d, &["--sequential-par"][..])])
        {
            if refused(device) {
                continue;
            }
            let mut run = Command::new(&bin);
            run.env("WEIR_DEVICE", device.name())
                .rt(&["--report"])
                .rt(args);
            let out = run.output_within(RUN_LIMIT).expect("run");
            let got = String::from_utf8_lossy(&out.stdout);
            let mut events: Vec<&str> =
                (got.lines().nth(1).and_then(|t| t.strip_prefix("trace: ")))
                    .map_or(Vec::new(), |t| t.split(", ").collect());
            events.sort_unstable();
            assert!(
                got.lines().next() == Some(outcome) && events == want,
                "{main} on {device:?} {args:?}: got\n{got}{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

/// Decision 2540: the HTTP self-tests (the closed world) are in the `--sequential-par` differential.
/// The blocking main's tasks run on `Blocking`'s 256 branches and wait in `sys_run` on one
/// another's device ops (the acceptor's `accept` on a client's `connect`, a `recv` on the peer's
/// `send`), which the branches' serialised threads let them do.
#[test]
fn http_mains_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mains = ["blocking_selftest.weir", "evented_selftest.weir"];
    common::par_map(&mains, |main| {
        let path = root.join("examples/http").join(main);
        let src = std::fs::read_to_string(&path).expect("http main");
        inside(
            &format!("examples/http/{main}"),
            &file_analysis(&path, &src),
        );
    });
}

/// Decision 4004, the launch demo (`examples/bank`, tutorial lesson 25): one server source runs
/// natively on the blocking and evented runtimes over real sockets, on the simulator and both
/// real backends (each main's `const PORT` a held port); the seed sweep, built with `let seeds =
/// 400;`, finds no wrong balance; and the binary of `search.weir` replays with `--coins` the
/// path `weir explore --stop-on-failure` reports, ending in the same halt.
#[test]
fn sim_demo_runs_natively_and_replays_the_explored_failure() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/bank");
    let dir = Scratch::new("sim-demo");
    let ports = [reserve_port(), reserve_port()];
    for (file, from, to) in [
        ("bank.weir", "", String::new()),
        ("search.weir", "", String::new()),
        (
            "threads.weir",
            "const PORT: u16 = 7100;",
            format!("const PORT: u16 = {};", ports[0].n),
        ),
        (
            "io_uring.weir",
            "const PORT: u16 = 7101;",
            format!("const PORT: u16 = {};", ports[1].n),
        ),
        (
            "sweep.weir",
            "let seeds = 25;",
            "let seeds = 400;".to_string(),
        ),
    ] {
        let src = std::fs::read_to_string(root.join(file)).expect("demo file");
        assert!(src.contains(from), "{file}: no `{from}`");
        let src = if from.is_empty() {
            src
        } else {
            src.replace(from, &to)
        };
        std::fs::write(dir.join(file), src).expect("copy demo file");
    }
    let build = |main: &str| {
        let bin = dir.join(main.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(dir.join(main))
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{main}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        bin
    };
    let run = |bin: &Path, device: Device, args: &[&str]| {
        let out = (Command::new(bin)
            .env("WEIR_DEVICE", device.name())
            .rt(&["--report"])
            .rt(args))
        .output_within(RUN_LIMIT)
        .expect("run");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for main in ["threads.weir", "io_uring.weir"] {
        let bin = build(main);
        for device in [Device::Sim, Device::Uring, Device::Epoll] {
            if refused(device) {
                continue;
            }
            let got = run(&bin, device, &[]);
            assert_eq!(
                got, "outcome: value 0\ntrace: balance 5\n",
                "{main} on {device:?}"
            );
        }
    }
    let sweep = run(&build("sweep.weir"), Device::Sim, &[]);
    assert_eq!(sweep.lines().next(), Some("outcome: value 0"), "{sweep}");
    let src = std::fs::read_to_string(dir.join("search.weir")).expect("search.weir");
    let an = file_analysis(&dir.join("search.weir"), &src);
    let idx = typed(&an);
    let ex = interp::explore_on(
        &idx,
        "main",
        Limits::default(),
        interp::ExploreBudget::default(),
        weir::por::Reduction::None,
        None,
        interp::StopOn::Failure,
    );
    let failed = ex.failed.expect("explore finds the double deposit");
    let coins = failed.coins.to_string();
    let replay = run(&build("search.weir"), Device::Sim, &["--coins", &coins]);
    assert_eq!(
        replay,
        "outcome: halt \"the balance is wrong: a deposit was lost or applied twice\" at 27:9\n\
         trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice\n"
    );
}

/// The storage demo (`examples/kvstore`, tutorial lesson 26, systems.md §21.14): one store source
/// runs natively on the blocking and evented runtimes over the real file system, on the simulator
/// and both real backends, each in an empty directory: the first run makes the three puts and the
/// second recovers them; the seed sweep, built with `let seeds = 2000;`, counts the seeds that
/// break the store as the interpreter's model would; and the binary of `search.weir` replays with
/// `--coins` the path `weir explore --stop-on-failure` reports, ending in the same halt.
#[test]
fn simdisk_demo_runs_natively_and_replays_the_explored_failure() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/kvstore");
    let dir = Scratch::new("simdisk-demo");
    for (file, from, to) in [
        ("store.weir", "", ""),
        ("search.weir", "", ""),
        ("threads.weir", "", ""),
        ("io_uring.weir", "", ""),
        ("sweep.weir", "let seeds = 50;", "let seeds = 2000;"),
    ] {
        let src = std::fs::read_to_string(root.join(file)).expect("demo file");
        assert!(src.contains(from), "{file}: no `{from}`");
        let src = if from.is_empty() {
            src
        } else {
            src.replace(from, to)
        };
        std::fs::write(dir.join(file), src).expect("copy demo file");
    }
    let build = |main: &str| {
        let bin = dir.join(main.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(dir.join(main))
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{main}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        bin
    };
    let run = |bin: &Path, device: Device, cwd: &Path, args: &[&str]| {
        let out = (Command::new(bin)
            .env("WEIR_DEVICE", device.name())
            .current_dir(cwd)
            .rt(&["--report"])
            .rt(args))
        .output_within(RUN_LIMIT)
        .expect("run");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for main in ["threads.weir", "io_uring.weir"] {
        let bin = build(main);
        for device in [Device::Sim, Device::Uring, Device::Epoll] {
            if refused(device) {
                continue;
            }
            let home = Scratch::new("simdisk-home");
            for pass in ["first", "second"] {
                let got = run(&bin, device, home.path(), &[]);
                assert_eq!(
                    got, "outcome: value 3\ntrace: boot\n",
                    "{main} on {device:?}, {pass} run"
                );
            }
        }
    }
    let sweep = run(&build("sweep.weir"), Device::Sim, dir.path(), &[]);
    assert_eq!(sweep.lines().next(), Some("outcome: value 57"), "{sweep}");
    let src = std::fs::read_to_string(dir.join("search.weir")).expect("search.weir");
    let an = file_analysis(&dir.join("search.weir"), &src);
    let idx = typed(&an);
    let ex = interp::explore_on(
        &idx,
        "main",
        Limits::default(),
        interp::ExploreBudget::default(),
        weir::por::Reduction::None,
        None,
        interp::StopOn::Failure,
    );
    let failed = ex.failed.expect("explore finds the corrupt index");
    let coins = failed.coins.to_string();
    let replay = run(
        &build("search.weir"),
        Device::Sim,
        dir.path(),
        &["--coins", &coins],
    );
    assert_eq!(
        replay,
        "outcome: halt \"the store is corrupt: its index commits a record its log lost\" at 87:18\n\
         trace: boot, boot, fatal:the store is corrupt: its index commits a record its log lost\n"
    );
}

/// The durable-functions demo (`examples/durable`, systems.md §24) natively: `threads.weir` on
/// the real file system, on both real backends (the simulator hands a program no arguments), each
/// in an empty directory: a
/// run that dies with no cleanup as the order ships (`Process.abort`) leaves its journal, and the
/// next run replays the reservation and the charge from it and performs only the shipment, then
/// removes it; and the binary of `search.weir` replays with `--coins` the double charge `weir
/// explore --stop-on-failure` reports.
#[test]
fn durable_demo_resumes_natively_and_replays_the_explored_failure() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/durable");
    let dir = Scratch::new("durable-demo");
    for file in ["checkout.weir", "world.weir", "search.weir", "threads.weir"] {
        let src = std::fs::read_to_string(root.join(file)).expect("demo file");
        std::fs::write(dir.join(file), src).expect("copy demo file");
    }
    let build = |main: &str| {
        let bin = dir.join(main.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(dir.join(main))
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{main}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        bin
    };
    let run = |bin: &Path, device: Device, cwd: &Path, args: &[&str], rt: &[&str]| {
        let out = (Command::new(bin)
            .args(args)
            .env("WEIR_DEVICE", device.name())
            .current_dir(cwd)
            .rt(rt))
        .output_within(RUN_LIMIT)
        .expect("run");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let threads = build("threads.weir");
    for device in [Device::Uring, Device::Epoll] {
        if refused(device) {
            continue;
        }
        let home = Scratch::new("durable-home");
        assert_eq!(
            run(&threads, device, home.path(), &["crash"], &[]),
            "reserved order 17: reservation 500\ncharged card 4242 1999 cents: receipt 1001\npower cut\n",
            "crash run on {device:?}"
        );
        assert!(
            home.join("journal-00000000000000000017").exists(),
            "{device:?}: no journal left"
        );
        assert_eq!(
            run(&threads, device, home.path(), &[], &[]),
            "shipped reservation 500 on receipt 1001\n",
            "resumed run on {device:?}"
        );
        assert!(
            !home.join("journal-00000000000000000017").exists(),
            "{device:?}: journal kept"
        );
    }
    let replay = run(
        &build("search.weir"),
        Device::Sim,
        dir.path(),
        &[],
        &["--report", "--coins", "8"],
    );
    assert_eq!(
        replay,
        "outcome: halt \"the card was charged twice\" at 14:38\n\
         trace: boot, boot, fatal:the card was charged twice\n"
    );
}

/// `std::durable` refuses a record over `MAX_RECORD` as it journals it, which the interpreter's
/// step budget and the simulator's 16 MiB file cannot reach: tests/native/durable_record_limit.weir
/// on each real backend replays a record of exactly 16 MiB, then halts at the record a byte longer
/// before writing any of it, its journal holding its 24-byte header alone. It was written whole
/// and read back as the journal's end, losing the record after it.
#[test]
fn durable_record_limit_real_backends() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/durable_record_limit.weir");
    let src = std::fs::read_to_string(&path).expect("read durable_record_limit.weir");
    let bin = Bin::of(&file_analysis(&path, &src), O2);
    let halt = "durable: a record over MAX_RECORD (16 MiB) cannot be journaled";
    let want = format!("outcome: halt \"{halt}\" at 20:13\ntrace: 16 MiB replays, fatal:{halt}\n");
    let after = |dir: &Path| {
        let over = std::fs::metadata(dir.join("journal-18446744073709551615"))
            .expect("the journal for u64::MAX was created");
        assert_eq!(over.len(), 24, "the record over the limit was written");
        assert!(!dir.join("journal-00000000000000000000").exists());
    };
    run_real_backends_in(&bin, &[], &[], |_| {}, &want, after);
}

/// The searched storage examples print, natively under `--coins`, the interpreter's outcome on
/// every path `weir explore` walks: one state machine for a page cache per process and a sync
/// that fails at its completion (systems.md §21.18), at -O0 and -O2. The `net_world` programs
/// of the same model are `tests/std/search_*.weir`, which `std_programs_differential` runs.
#[test]
fn sim_storage_examples_differential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = [
        "examples/kvstore/search.weir",
        "examples/durable/search.weir",
        "examples/durable/keyed.weir",
    ];
    common::par_map(&files, |file| {
        let path = root.join(file);
        let src = std::fs::read_to_string(&path).expect("read example");
        inside(file, &file_analysis(&path, &src));
    });
}

/// The simulated disk's torn and failed-sync arms natively (systems.md §21.14, decisions 4522,
/// 4523): each program's history below, found by `weir explore --stop-on-failure` once its value
/// halts, replays with `--coins` in the native binary as the interpreter replays it: a record torn
/// to its first half at full length, which recovery without its check replays
/// (`search_torn_record.weir`); a failed sync's write lost by a crash after a retried sync
/// succeeded, and a failed sync's write evicted at once (`search_failed_sync.weir`).
#[test]
fn simulated_disk_faults_replay_natively() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("disk-faults-replay");
    let torn = "    disk_world(Draws::Search(2), Disk { fail: 0, short: 0, full: 0, crash: 1 }, || boot(&acked))\n";
    let failed = "    seen.load(SeqCst) * 10 + n\n";
    let cases = [
        (
            "search_torn_record.weir",
            torn,
            format!(
                "    let n = {};\n    if n == -2 {{ Panic.panic(\"a value never put\") }};\n    n\n",
                torn.trim()
            ),
            "a value never put",
        ),
        (
            "search_failed_sync.weir",
            failed,
            "    let r = seen.load(SeqCst) * 10 + n;\n    if r == 40 { Panic.panic(\"lost after the retry\") };\n    r\n"
                .to_string(),
            "lost after the retry",
        ),
        (
            "search_failed_sync.weir",
            failed,
            "    let r = seen.load(SeqCst) * 10 + n;\n    if r == 0 { Panic.panic(\"evicted\") };\n    r\n"
                .to_string(),
            "evicted",
        ),
    ];
    for (file, from, to, halt) in cases {
        let src = std::fs::read_to_string(root.join("tests/std").join(file)).expect("std program");
        assert!(src.contains(from), "{file}: no `{from}`");
        let path = dir.join(file);
        std::fs::write(&path, src.replacen(from, &to, 1)).expect("write program");
        let src = std::fs::read_to_string(&path).expect("read program");
        let an = file_analysis(&path, &src);
        let idx = typed(&an);
        let ex = interp::explore_on(
            &idx,
            "main",
            Limits::default(),
            interp::ExploreBudget::default(),
            weir::por::Reduction::None,
            None,
            interp::StopOn::Failure,
        );
        let found = ex
            .failed
            .unwrap_or_else(|| panic!("{file}: explore finds `{halt}`"));
        let coins = found.coins.to_string();
        let interpreted = (Command::new(env!("CARGO_BIN_EXE_weir"))
            .args(["run", "--coins", &coins]))
        .arg(&path)
        .output_within(TOOL_LIMIT)
        .expect("run");
        let interpreted = String::from_utf8_lossy(&interpreted.stdout).into_owned();
        assert!(
            interpreted.starts_with(&format!("outcome: halt \"{halt}\" at ")),
            "{file}: {interpreted}"
        );
        let bin = dir.join(file.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(&path)
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{file}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let native = (Command::new(&bin).env("WEIR_DEVICE", "sim"))
            .rt(&["--report", "--coins", &coins])
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            String::from_utf8_lossy(&native.stdout),
            interpreted,
            "{file} at {coins}"
        );
    }
}

/// A pause replays only in the interpreter (systems.md §21.17, decision 4592):
/// `search_lost_update.weir`'s lost update, which `weir explore --stop-on-failure` finds with one
/// pause (a `p` item), is refused by the native binary, exit 2, naming the item and why; a path
/// with no `p` item (`0`: the second bump runs first) replays natively as the interpreter
/// replays it, and so does the default path.
#[test]
fn pauses_replay_only_in_the_interpreter() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("pause-replay");
    let path = root.join("tests/std/search_lost_update.weir");
    let src = std::fs::read_to_string(&path).expect("std program");
    let an = file_analysis(&path, &src);
    let idx = typed(&an);
    let ex = interp::explore_on(
        &idx,
        "main",
        Limits::default(),
        interp::ExploreBudget::default(),
        weir::por::Reduction::None,
        None,
        interp::StopOn::Failure,
    );
    let found = ex.failed.expect("explore finds the lost update");
    assert!(found.coins.pauses.contains(&true), "{}", found.coins);
    let paused = found.coins.to_string();
    let bin = dir.join("search_lost_update");
    let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
        .arg(&bin)
        .arg(&path)
        .output_within(TOOL_LIMIT)
        .expect("build");
    assert!(
        out.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let refused = (Command::new(&bin).env("WEIR_DEVICE", "sim"))
        .rt(&["--report", "--coins", &paused])
        .output_within(RUN_LIMIT)
        .expect("run");
    assert_eq!(refused.status.code(), Some(2), "--coins {paused}");
    let item = (paused.split(','))
        .find(|i| i.starts_with('p'))
        .expect("a `p` item");
    let says = format!(
        "weir: `--coins` item `{item}` pauses a world's task after an atomic operation, which only \
         the interpreter replays (`weir run --coins`): natively a task runs on between its \
         suspensions\n"
    );
    assert_eq!(String::from_utf8_lossy(&refused.stderr), says);
    for coins in ["0", "(none)"] {
        let interpreted = (Command::new(env!("CARGO_BIN_EXE_weir"))
            .args(["run", "--coins", coins]))
        .arg(&path)
        .output_within(TOOL_LIMIT)
        .expect("run");
        let interpreted = String::from_utf8_lossy(&interpreted.stdout).into_owned();
        assert!(
            interpreted.starts_with("outcome: value 2\n"),
            "{coins}: {interpreted}"
        );
        let native = (Command::new(&bin).env("WEIR_DEVICE", "sim"))
            .rt(&["--report", "--coins", coins])
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            String::from_utf8_lossy(&native.stdout),
            interpreted,
            "--coins {coins}"
        );
    }
}

/// Decision 1290: `std::net`'s programs (`tests/std/net*.weir`) print their `//>` footers
/// natively on both real backends, as on the simulator (`std_programs_differential`). Each
/// `const NAME: u16 = <port>;` becomes a held port (`Port`), so runs cannot collide, and a held
/// port is bound but never listens, so a connect to one is refused as to an unused port. So a
/// program here that opens a socket names its port only so: a port written inline is not held,
/// and fails here.
/// Decision 1350: `net_now.weir`'s footer holds only while `now` (CLOCK_MONOTONIC through
/// `op_now`) never goes back and a `sleep` of `D` reads at least `D` more. Decisions 1760 and
/// 1761: `std::sim::net_world`'s programs (`tests/std/sim_net*.weir`) are on the `Loopback`
/// network whatever the backend, so they print the same footers there too, faults, short counts
/// and latency included.
#[test]
fn std_net_programs_real_backends() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<PathBuf> = (common::case_files_ext(root, "tests/std", "weir").into_iter())
        .filter(|p| {
            (p.file_name()).is_some_and(|n| {
                let n = n.to_string_lossy();
                n.starts_with("net") || n.starts_with("sim_net")
            })
        })
        .collect();
    assert!(files.len() >= 9, "no std::net programs in tests/std/");
    common::par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).expect("read std::net program");
        let want: Vec<&str> = (src.lines())
            .filter_map(|l| l.strip_prefix("//>"))
            .map(str::trim)
            .collect();
        let mut held = Vec::new();
        let text: Vec<String> = (src.lines())
            .map(|l| {
                let port = (l.strip_prefix("const "))
                    .and_then(|r| r.split_once(": u16 = "))
                    .filter(|(_, v)| v.trim_end_matches(';').parse::<u16>().is_ok());
                match port {
                    Some((name, _)) => {
                        let p = reserve_port();
                        let line = format!("const {name}: u16 = {};", p.n);
                        held.push(p);
                        line
                    }
                    None => l.to_string(),
                }
            })
            .collect();
        // A program that opens sockets holds its ports, or listens on port 0 alone, where the
        // system picks a free one (`net_half_close.weir`); `net_now.weir` opens none.
        let opens = (src.contains("Listener::bind(") || src.contains("Socket::connect("))
            && !src.contains("Listener::bind(Addr::loopback(0)");
        assert!(
            !opens || !held.is_empty(),
            "{name}: no `const …: u16 = <port>;`"
        );
        let dir = Scratch::new("std-net");
        let file = dir.join(&name);
        std::fs::write(&file, text.join("\n")).expect("program");
        let bin = dir.join(name.trim_end_matches(".weir"));
        let out = (Command::new(env!("CARGO_BIN_EXE_weir")).args(["build", "-O", "-o"]))
            .arg(&bin)
            .arg(&file)
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            out.status.success(),
            "{name}: build failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for device in REAL_BACKENDS {
            if refused(device) {
                continue;
            }
            let out = (Command::new(&bin).env("WEIR_DEVICE", device.name()))
                .rt(&["--report"])
                .output_within(RUN_LIMIT)
                .expect("run");
            let got = String::from_utf8_lossy(&out.stdout);
            assert!(
                got.lines().map(str::trim).eq(want.iter().copied()) && out.stderr.is_empty(),
                "{name} on {device:?}: got\n{got}{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    });
}

/// Decision 1440: `std::task::Pool`'s programs (`tests/std/pool*.weir`) print their `//>`
/// footers natively with their workers on threads (`std_programs_differential` runs them
/// serialised), five times on the simulator and once on each real backend, and built `--tsan`
/// three times with no race reported.
#[test]
fn std_pool_programs_threaded() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<PathBuf> = (common::case_files_ext(root, "tests/std", "weir").into_iter())
        .filter(|p| (p.file_name()).is_some_and(|n| n.to_string_lossy().starts_with("pool")))
        .collect();
    assert!(
        files.len() >= 2,
        "no std::task::Pool programs in tests/std/"
    );
    let tsan = !tsan_skipped();
    common::par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).expect("read std::task::Pool program");
        let want: Vec<&str> = (src.lines())
            .filter_map(|l| l.strip_prefix("//>"))
            .map(str::trim)
            .collect();
        let an = file_analysis(path, &src);
        let check = |bin: &Bin, device: Device, sanitizer: Option<Sanitizer>, at: String| {
            let out = (bin.command(device, sanitizer))
                .output_within(RUN_LIMIT)
                .expect("run");
            let got = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && out.stderr.is_empty()
                    && got.lines().map(str::trim).eq(want.iter().copied()),
                "{name} {at}: got\n{got}{}",
                String::from_utf8_lossy(&out.stderr)
            );
        };
        let bin = Bin::of(&an, O2);
        for i in 0..5 {
            check(&bin, Device::Sim, None, format!("run {i} on Sim"));
        }
        for device in REAL_BACKENDS {
            if !refused(device) {
                check(&bin, device, None, format!("on {device:?}"));
            }
        }
        if tsan {
            let bin = Bin::of(&an, O2_TSAN);
            for i in 0..3 {
                let at = format!("tsan run {i}");
                check(&bin, Device::Sim, Some(Sanitizer::Thread), at);
            }
        }
    });
}

/// Decision 1763: `weir test --native` builds each `#[test]` of a `tests/std/` program as a
/// native binary's entry and runs it, and every one passes, printing exactly what `weir test`
/// prints on the interpreter, with the same exit code. Both run on the simulated device
/// (`WEIR_DEVICE=sim`), so the programs' ports are not the host's.
#[test]
fn std_tests_native_agree() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<PathBuf> = (common::case_files_ext(root, "tests/std", "weir").into_iter())
        .filter(|p| (std::fs::read_to_string(p)).is_ok_and(|s| s.contains("#[test]")))
        .collect();
    assert!(files.len() >= 11, "no `#[test]`s in tests/std/");
    let fails: Vec<String> = common::par_map(&covered(files), |path| {
        let test = |native: bool| {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_weir"));
            cmd.current_dir(root).env("WEIR_DEVICE", "sim").arg("test");
            if native {
                cmd.arg("--native");
            }
            let out = cmd.arg(path).output_within(TOOL_LIMIT).expect("weir test");
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            (
                out.status.code(),
                text + &String::from_utf8_lossy(&out.stderr),
            )
        };
        let (interpreted, native) = (test(false), test(true));
        let name = path.display();
        (interpreted != native || interpreted.0 != Some(0)).then(|| {
            format!(
                "{name}: interpreted {:?}\n{}native {:?}\n{}",
                interpreted.0, interpreted.1, native.0, native.1
            )
        })
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// Decision 393: starts the built main on `device`, serving forever; with `nofile`, under that
/// `RLIMIT_NOFILE` (the shell's `ulimit -n`, then `exec`, so the child is the server).
fn spawn_http_server(bin: &Path, device: Device, nofile: Option<usize>) -> std::process::Child {
    let mut cmd = match nofile {
        Some(n) => {
            let mut sh = Command::new("sh");
            sh.arg("-c")
                .arg(format!("ulimit -n {n} && exec \"$0\""))
                .arg(bin)
                .rt(&["--report"]);
            sh
        }
        None => {
            let mut c = Command::new(bin);
            c.rt(&["--report"]);
            c
        }
    };
    cmd.env("WEIR_DEVICE", device.name())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn server")
}

/// A server that exited instead of listening: its status and output.
struct Exited {
    status: std::process::ExitStatus,
    stdout: Vec<u8>,
    stderr: String,
}

/// Decision 393: polls until `port` accepts a connection, or the server exits first.
fn wait_listening(port: u16, child: &mut std::process::Child) -> Result<Option<Exited>, String> {
    use std::io::Read;
    poll("listen", || {
        if TcpStream::connect(("127.0.0.1", port)).is_ok() {
            return Some(Ok(None));
        }
        let status = child.try_wait().expect("try_wait")?;
        let (mut stdout, mut stderr) = (Vec::new(), String::new());
        if let Some(mut s) = child.stdout.take() {
            let _ = s.read_to_end(&mut stdout);
        }
        if let Some(mut s) = child.stderr.take() {
            let _ = s.read_to_string(&mut stderr);
        }
        Some(Ok(Some(Exited {
            status,
            stdout,
            stderr,
        })))
    })
}

/// Decision 393: one `curl` invocation with `args`; its stdout, or its stderr on failure.
fn curl(args: &[&str]) -> Result<String, String> {
    let out = Command::new("curl")
        .args(["-sS", "--max-time", "10"])
        .args(args)
        .output_within(RUN_LIMIT)
        .expect("curl");
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

/// Sends `req` on a new connection and reads the reply to end of stream: the server must
/// close the connection within 120 s.
fn raw_request(port: u16, req: &[u8]) -> Result<String, String> {
    use std::io::{ErrorKind, Read, Write};
    let mut s = TcpStream::connect(("127.0.0.1", port)).map_err(|e| format!("connect: {e}"))?;
    s.set_read_timeout(Some(Duration::from_secs(120)))
        .map_err(|e| e.to_string())?;
    s.write_all(req).map_err(|e| format!("send: {e}"))?;
    let mut reply = Vec::new();
    match s.read_to_end(&mut reply) {
        Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {
            Err("the connection did not close within 120s".into())
        }
        Err(e) => Err(format!("recv: {e}")),
        Ok(_) => Ok(String::from_utf8_lossy(&reply).into_owned()),
    }
}

/// Decision 401: requests the server must answer and then close, with the exact reply.
fn closing_requests(port: u16) -> Result<(), String> {
    let bad =
        "HTTP/1.1 400 Bad Request\r\nContent-Length: 12\r\nConnection: close\r\n\r\nbad request\n";
    let hello = "HTTP/1.1 200 OK\r\nContent-Length: 12\r\nConnection: close\r\n\r\nhello, weir\n";
    // The buffer fills with no blank line. Exactly 1024 bytes, so the server has read them all
    // when it closes: unread bytes would make its close a reset that can drop the reply.
    let long_head = format!("GET / HTTP/1.1\r\nX: {}", "a".repeat(1024 - 19));
    let cases: [(&str, &[u8], &str); 5] = [
        ("malformed request line", b"GARBAGE\r\n\r\n", bad),
        ("head fills 1024 bytes", long_head.as_bytes(), bad),
        ("HTTP/1.0", b"GET / HTTP/1.0\r\n\r\n", hello),
        (
            "Connection list",
            b"GET / HTTP/1.1\r\nConnection: TE, close\r\n\r\n",
            hello,
        ),
        (
            "Connection without OWS",
            b"GET / HTTP/1.1\r\nconnection:Close\r\n\r\n",
            hello,
        ),
    ];
    for (what, req, want) in cases {
        let got = raw_request(port, req).map_err(|e| format!("{what}: {e}"))?;
        if got != want {
            return Err(format!("{what}: got {got:?}, want {want:?}"));
        }
    }
    Ok(())
}

/// Decision 393: the routes, keep-alive, and the requests that close (decision 401), checked
/// with `curl` and raw sockets against a server on `port`.
fn http_checks(port: u16) -> Result<(), String> {
    let root = format!("http://127.0.0.1:{port}/");
    let len16 = format!("http://127.0.0.1:{port}/len/16");
    let len4 = format!("http://127.0.0.1:{port}/len/4");
    let nope = format!("http://127.0.0.1:{port}/nope");
    let got = curl(&[&root])?;
    if got != "hello, weir\n" {
        return Err(format!("GET /: got {got:?}"));
    }
    let got = curl(&[&len16])?;
    if got != "xxxxxxxxxxxxxxxx" {
        return Err(format!("GET /len/16: got {got:?}"));
    }
    let code = curl(&["-o", "/dev/null", "-w", "%{http_code}", &nope])?;
    if code != "404" {
        return Err(format!("GET /nope: status {code}, want 404"));
    }
    // Keep-alive: both bodies come back over one connection (num_connects 1, then 0).
    let both = curl(&["--http1.1", &root, &len4])?;
    if both != "hello, weir\nxxxx" {
        return Err(format!("keep-alive bodies: got {both:?}"));
    }
    // curl's -o and -w apply to the URL before them, so each URL gets its own pair.
    let counts = curl(&[
        "--http1.1",
        "-o",
        "/dev/null",
        "-w",
        "%{num_connects}\n",
        &root,
        "-o",
        "/dev/null",
        "-w",
        "%{num_connects}\n",
        &len4,
    ])?;
    if counts != "1\n0\n" {
        return Err(format!(
            "keep-alive connects: got {counts:?}, want 1 then 0"
        ));
    }
    closing_requests(port)?;
    let got = curl(&[&root])?;
    if got != "hello, weir\n" {
        return Err(format!("GET / after the closing requests: got {got:?}"));
    }
    Ok(())
}

/// Decision 393: the HTTP demo's main `main` on each real backend, with `nofile` its
/// `RLIMIT_NOFILE` and `workers` its worker count when not the source's, serving `checks` (given
/// the port and the server's pid) over real sockets. A refused io_uring is a skip.
fn serve_http_main(
    main: &str,
    workers: Option<usize>,
    nofile: Option<usize>,
    checks: impl Fn(u16, u32) -> Result<(), String>,
) {
    use std::io::Read;
    let (_dir, bin, held) = build_http_main(main, workers);
    let port = held.n;
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let mut child = spawn_http_server(&bin, device, nofile);
        let result = match wait_listening(port, &mut child) {
            Ok(None) => checks(port, child.id()),
            Ok(Some(e)) => Err(format!(
                "the server exited {}: {}{}",
                e.status,
                String::from_utf8_lossy(&e.stdout),
                e.stderr
            )),
            Err(e) => Err(e),
        };
        let status = child.try_wait().expect("try_wait");
        let _ = child.kill();
        let _ = child.wait();
        let mut log = String::new();
        if let Some(mut s) = child.stdout.take() {
            let _ = s.read_to_string(&mut log);
        }
        if let Some(mut s) = child.stderr.take() {
            let _ = s.read_to_string(&mut log);
        }
        if let Err(e) = result {
            panic!("{main} on {device:?}: {e}; the server: {status:?}, output: {log}");
        }
        // A SIGKILLed io_uring server keeps its listening socket until its ring is torn down,
        // so the next backend's bind can fail with EADDRINUSE if it starts at once. The check
        // only binds (decision 1070): a listening check outlives its close in any child another
        // test thread spawns meanwhile, which holds a copy of every descriptor until its exec,
        // and that listener then answered `wait_listening` and the flood in place of the next
        // server, whose listen failed EADDRINUSE, and refused the flood once the child execed.
        let freed = poll("port free", || {
            bind_loopback(port).is_ok().then_some(Ok(()))
        });
        if let Err(e) = freed {
            panic!("{main} on {device:?}: port {port}: {e}");
        }
    }
}

/// Decision 393: the blocking runtime: one OS thread per connection, serving curl over real
/// sockets on each real backend.
#[test]
fn http_blocking_serves_curl_real_backends() {
    serve_http_main("blocking.weir", None, None, |port, _| http_checks(port));
}

/// Decision 393: the evented runtime: a connection is a task frame on two workers, serving curl
/// over real sockets on each real backend.
#[test]
fn http_evented_serves_curl_real_backends() {
    serve_http_main("evented.weir", None, None, |port, _| http_checks(port));
}

/// The `RLIMIT_NOFILE` of the flooded servers below. Each holds about ten descriptors of its own
/// (stdio, each device worker's eventfd and ring or epoll instance, the listener), so idle
/// connections use up the rest.
const FLOOD_NOFILE: usize = 64;

/// Opens more idle connections to the server on `port` (process `pid`) than it has descriptors,
/// waits until its descriptor table is full, so that with connections still queued its accepts
/// fail `EMFILE`, then closes them all.
fn flood_descriptors(port: u16, pid: u32) -> Result<(), String> {
    let flood = (0..FLOOD_NOFILE + 16)
        .map(|_| TcpStream::connect(("127.0.0.1", port)))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("flood connect: {e}"))?;
    let fds = format!("/proc/{pid}/fd");
    poll("descriptors exhausted", || {
        let open = std::fs::read_dir(&fds).map_or(0, |d| d.count());
        (open >= FLOOD_NOFILE).then_some(Ok(()))
    })?;
    std::thread::sleep(Duration::from_millis(100));
    drop(flood);
    Ok(())
}

/// http.weir's `accept_retrying`: a failed accept is retried after a back-off, so once the idle
/// connections that made accepts fail `EMFILE` close, the server serves every route again; an
/// acceptor that stopped at the first failed accept would leave the server to exit with the flood.
fn serves_after_emfile(main: &str) {
    serve_http_main(main, None, Some(FLOOD_NOFILE), |port, pid| {
        flood_descriptors(port, pid)?;
        http_checks(port)
    });
}

#[test]
fn http_evented_serves_after_emfile_real_backends() {
    serves_after_emfile("evented.weir");
}

#[test]
fn http_blocking_serves_after_emfile_real_backends() {
    serves_after_emfile("blocking.weir");
}

/// The descriptors of the server `pid` a connection could leave open: all of them but each device
/// worker's own two, its epoll instance or io_uring ring and the wake eventfd made before it
/// (`ensure` in src/native/rt_dev.c). A worker makes them at its first device use (`dev_me` in
/// src/native/rt.c), which can come after `http_checks`: a worker the load kept off its cpu while
/// they ran takes its first connection later and keeps the two for the server's life. 0 once the
/// process is gone.
fn connection_descriptors(pid: u32) -> usize {
    let Ok(dir) = std::fs::read_dir(format!("/proc/{pid}/fd")) else {
        return 0;
    };
    let (mut all, mut instances) = (0usize, 0);
    for entry in dir.flatten() {
        all += 1;
        let target = std::fs::read_link(entry.path()).unwrap_or_default();
        let device = ["anon_inode:[eventpoll]", "anon_inode:[io_uring]"];
        instances += usize::from(device.iter().any(|d| target == Path::new(d)));
    }
    // Saturating: a worker attaching during the scan can show its instance and not its eventfd.
    all.saturating_sub(2 * instances)
}

/// `std::net::Socket` closes the connection a handler task ends with, through its drop: once the
/// server has served `http_checks`, its descriptors are counted (`connection_descriptors`), twenty
/// requests that close and twenty connections that send nothing are served, the count comes back
/// to no more than it was, and the server still answers, on each real backend. No more, not equal:
/// the keep-alive connection `http_checks` ends with may still be open when the start is read, and
/// a leak of one descriptor a connection would leave forty over. The last request fails a server
/// that died, whose count is 0.
fn closes_every_connection(main: &str) {
    serve_http_main(main, None, None, |port, pid| {
        http_checks(port)?;
        let count = || connection_descriptors(pid);
        let start = count();
        for i in 0..20 {
            raw_request(port, b"GET / HTTP/1.0\r\n\r\n")
                .map_err(|e| format!("request {i}: {e}"))?;
            drop(TcpStream::connect(("127.0.0.1", port)).map_err(|e| format!("connect {i}: {e}"))?);
        }
        poll("descriptors back to their start", || {
            (count() <= start).then_some(Ok(()))
        })
        .map_err(|e| format!("{e}: {} open, {start} before", count()))?;
        let hello =
            "HTTP/1.1 200 OK\r\nContent-Length: 12\r\nConnection: close\r\n\r\nhello, weir\n";
        let got = raw_request(port, b"GET / HTTP/1.0\r\n\r\n")
            .map_err(|e| format!("GET / after the connections closed: {e}"))?;
        if got != hello {
            return Err(format!("GET / after the connections closed: got {got:?}"));
        }
        Ok(())
    });
}

#[test]
fn http_evented_closes_every_connection_real_backends() {
    closes_every_connection("evented.weir");
}

#[test]
fn http_blocking_closes_every_connection_real_backends() {
    closes_every_connection("blocking.weir");
}

/// The threads of the server `pid`: its main thread and one per `par` branch past the first.
fn server_threads(pid: u32) -> usize {
    std::fs::read_dir(format!("/proc/{pid}/task")).map_or(0, |d| d.count())
}

/// Decision 1740: the evented runtime keeps every worker through connection-per-request load.
/// Eight client threads each open 512 connections, one closing `GET /` each, against a server
/// of four workers (its main thread and three more); after the load, all four threads are still
/// there. A worker's `slot_next` answer of "none" and its next `slot_inflight` are one view of the
/// table, so a completion applied between the two cannot make `Evented`'s loop read "none ready,
/// none in flight" and leave while ops are still in flight.
#[test]
fn http_evented_keeps_its_workers_real_backends() {
    const WORKERS: usize = 4;
    serve_http_main("evented.weir", Some(WORKERS), None, |port, pid| {
        poll("workers started", || {
            (server_threads(pid) >= WORKERS).then_some(Ok(()))
        })?;
        let req: &[u8] = b"GET / HTTP/1.1\r\nConnection: close\r\n\r\n";
        std::thread::scope(|s| {
            let clients: Vec<_> = (0..8)
                .map(|i| {
                    s.spawn(move || {
                        for j in 0..512 {
                            let got = raw_request(port, req)
                                .map_err(|e| format!("client {i} request {j}: {e}"))?;
                            if !got.starts_with("HTTP/1.1 200 OK") {
                                return Err(format!("client {i} request {j}: got {got:?}"));
                            }
                        }
                        Ok(())
                    })
                })
                .collect();
            clients
                .into_iter()
                .try_for_each(|c| c.join().expect("client thread"))
        })?;
        let left = server_threads(pid);
        if left != WORKERS {
            return Err(format!(
                "{left} of the server's {WORKERS} threads are left after the load"
            ));
        }
        Ok(())
    });
}

/// Decision 576: a thread whose first device use cannot attach a worker, its descriptor table
/// full, gets the attach's `EMFILE` as that op's result, and attaches at a later use once
/// descriptors are free (`native/attach_emfile.w`, opening `f` beneath a scratch working
/// directory), on each real backend under `RLIMIT_NOFILE` 32 so the fixture fills the table in a
/// few opens: the process does not halt, so the demo's second worker thread may first use the
/// device during `http_evented_serves_after_emfile_real_backends`'s flood.
#[test]
fn attach_under_emfile_real_backends() {
    let bin = Bin::build(include_str!("native/attach_emfile.w"), O0);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let dir = Scratch::new("attach-emfile");
        let out = Command::new("sh")
            .arg("-c")
            .arg("ulimit -n 32 && exec \"$0\"")
            .rt(&["--report"])
            .arg(&bin.path)
            .env("WEIR_DEVICE", device.name())
            .current_dir(dir.path())
            .output_within(RUN_LIMIT)
            .expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success()
                && out.stderr.is_empty()
                && got == "outcome: value 241000\ntrace: \n",
            "{device:?} ({}): got:\n{got}{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Decision 11702: a wake ends a timed park whatever thread submitted it (systems.md §27.6;
/// `native/park_unattached.w`: a park of 10^15 ns that a second task wakes after its own 10 ms
/// park). Under `RLIMIT_NOFILE` 4 no thread can attach a device worker, so each park is listed
/// with its deadline instead of a worker's timer; the woken one resumed only at its timer (the
/// submit slept its whole delay), and its waker's own park, listed behind a thread blocked in
/// that submit, was never reaped. On each real backend, with and without workers, the park and
/// the wake answer `true` and the executor ends within seconds; with a timer left armed the run
/// would outlast its 10 s. Decision 11706, the third shape (`native/park_unattached_reaper.w`
/// under `RLIMIT_NOFILE` 6): the main thread keeps a worker, the other has none, and the park's
/// only reaper waited in its worker's kernel wait with no bound, so the 20 ms park never fell due
/// (10 of 10 runs hung on each backend); it answers by its timer, value 2.
#[test]
fn woken_park_resumes_without_a_worker_real_backends() {
    let bin = Bin::build(include_str!("native/park_unattached.w"), O0);
    let reaper = Bin::build(include_str!("native/park_unattached_reaper.w"), O0);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for (shape, script, bin, want) in [
            ("workers", "exec \"$0\"", &bin, None),
            ("nofile 4", "ulimit -n 4 && exec \"$0\"", &bin, None),
            (
                "reaper with a worker",
                "ulimit -n 6 && exec \"$0\"",
                &reaper,
                Some(2),
            ),
        ] {
            let out = Command::new("sh")
                .arg("-c")
                .arg(script)
                .rt(&["--report"])
                .arg(&bin.path)
                .env("WEIR_DEVICE", device.name())
                .output_within(Duration::from_secs(10))
                .unwrap_or_else(|e| panic!("{device:?} {shape}: {e}"));
            let v = report_value(&out);
            match want {
                Some(want) => assert_eq!(v, want, "{device:?} {shape}"),
                None => assert!(
                    v % 1000 == 11 && v / 1000 < 5000,
                    "{device:?} {shape}: answers {} after {} ms",
                    v % 1000,
                    v / 1000
                ),
            }
        }
    }
}

/// Decision 11705 (`native/reap_choice.w`, value 111 on every interpreter path): a push wakes one
/// sleeper, and a real backend's reaper waiting in `slot_reap` is one (`reap_sleeps`). Chosen as
/// the newest sleeper, a loop that reaps before it takes went back to reaping, its wake spent,
/// while the thread asleep in `slot_next` slept on beside the pushed continuation: 50 of 50 runs
/// hung on one cpu, on each backend. A single choice now prefers a thread in `slot_next`, and a
/// reaper back in `slot_reap` without having looked passes the choice on.
#[test]
fn push_chooses_a_thread_that_looks_real_backends() {
    let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status");
    let cpus = (status.lines())
        .find_map(|l| l.strip_prefix("Cpus_allowed_list:"))
        .expect("Cpus_allowed_list");
    let cpu = cpus.trim().split([',', '-']).next().expect("a cpu");
    let bin = Bin::build(include_str!("native/reap_choice.w"), O2);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for i in 0..5 {
            let out = Command::new("taskset")
                .args(["-c", cpu])
                .arg(&bin.path)
                .rt(&["--report"])
                .env("WEIR_DEVICE", device.name())
                .output_within(Duration::from_secs(10))
                .unwrap_or_else(|e| panic!("{device:?} run {i}: {e}"));
            assert_eq!(report_value(&out), 111, "{device:?} run {i}");
        }
    }
}

/// `src` analysed as a surface (`.weir`) program.
fn surface_analysis(src: &str) -> weir::Analysis {
    file_analysis(Path::new("native.weir"), src)
}

/// Decision 554: an allocation whose byte count overflows `u64` or passes
/// `PTRDIFF_MAX` fails as any allocation does, so the root `Alloc` halts "out of memory" at -O0
/// and -O2; it never wraps to a small block that later writes run past. The three ways in:
/// 2^63 `u8`s (past `PTRDIFF_MAX`), 2^61 + 1 `u64`s (the product wraps to 8), and the same in an
/// arena (the bump test and the rounding). The interpreter stops first at its slot limit
/// (`outcome: inconclusive (memory limit exhausted)`), which the differential reads as no outcome.
#[test]
fn impossible_alloc_size_halts() {
    let cases = [
        (
            "past PTRDIFF_MAX",
            "use std::buf::{Buf};\nfn main() -> Int with Alloc, Free {
                let b: Buf<u8> = Buf::with_capacity(9223372036854775808usize);
                b.push(7u8);
                b.len().wrap::<Int>()
            }",
        ),
        (
            "product wraps",
            "use std::buf::{Buf};\nfn main() -> Int with Alloc, Free {
                let b: Buf<u64> = Buf::with_capacity(2305843009213693953usize);
                b.push(7u64);
                b.len().wrap::<Int>()
            }",
        ),
        (
            "arena",
            "use std::buf::{Buf};\nfn fill() -> Int with Alloc, Free {
                let b: Buf<u64> = Buf::with_capacity(2305843009213693953usize);
                b.push(7u64);
                b.len().wrap::<Int>()
            }
            fn main() -> Int with Alloc {
                let a = arena();
                with a { fill() }
            }",
        ),
    ];
    common::par_map(&cases, |&(label, src)| {
        let an = surface_analysis(src);
        match differential(label, &an) {
            Ok(Diff::NoOutcome) => {}
            d => panic!("{label}: the interpreter should stop at its slot limit: {d:?}"),
        }
        let ir = (native::emit_llvm(&typed(&an), EmitOpts::new(an.sources())))
            .expect("inside the slice")
            .ir;
        for opts in [O0, O2] {
            let out = Bin::compile(&ir, opts).run(Device::Sim, &[]);
            let got = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.code() == Some(9)
                    && got.starts_with("outcome: halt \"out of memory\"\n"),
                "{label} ({:?}, {}): {got}",
                opts.opt,
                out.status
            );
        }
    });
}

/// Decision 558: a function whose result holds `Array[n] u8` (a `[u8; N]`, or a struct
/// holding one) returns it through `%out`, and its unwind and exit returns carry no value: the
/// lowering built them with a null pointer for the value, which the result code read as a
/// `Bytes` place (an internal error in `weir build`). The thrown and the returned result both
/// match the interpreter.
#[test]
fn bytes_result_with_unwind_exit() {
    let cases = [
        (
            "struct result after a call",
            "struct Pkt { tag: u8, data: [u8; 2], }
            fn inc(x: u8) -> u8 { x +% 1 }
            fn mk(x: u8) -> Pkt { let t = inc(x); Pkt { tag: t, data: [0u8; 2] } }
            fn main() -> Int { let p = mk(4u8); Int::from(p.tag) }",
        ),
        (
            "bytes result under Panic",
            "fn pass(x: [u8; 4], n: Int) -> [u8; 4] with Panic {
                if n == 0 { x } else { pass(x, n - 1) }
            }
            fn main() -> Int with Panic {
                let b = [0u8; 4];
                b[3] = 9u8;
                let y = pass(b, 2);
                Int::from(y[3usize])
            }",
        ),
        (
            "thrown and returned",
            "struct Msg { code: u8, body: [u8; 4], }
            handler Catch for Throw<Msg> -> Msg {
                fn throw(e: Msg) { e }
            }
            fn work(n: u8) -> Msg with Throw<Msg>, Panic {
                let b = [0u8; 4];
                b[0] = n;
                b[3] = n +% 1u8;
                if n > 5u8 { throw(Msg { code: 99u8, body: b }) } else { Msg { code: n, body: b } }
            }
            fn main() -> Int with Panic {
                let m1 = with Catch { work(3u8) };
                let m2 = with Catch { work(200u8) };
                Int::from(m1.code) * 1000000 + Int::from(m1.body[3usize]) * 10000
                    + Int::from(m2.code) * 1000 + Int::from(m2.body[0usize])
            }",
        ),
    ];
    common::par_map(&cases, |&(label, src)| {
        inside(label, &surface_analysis(src))
    });
}

/// Decision 555: `par` step frames are harness memory, not a stack array: eight
/// branches each holding a 1 MiB buffer across `slot_next` overflowed the 8 MiB stack at -O2.
/// Sequential and threaded, at -O0 and -O2, the run ends as the interpreter's does.
#[test]
fn par_big_step_frames() {
    let src = include_str!("native/par_big_frames.w");
    for opts in [O0, O2] {
        let bin = Bin::build(src, opts);
        for args in [&["--sequential-par"][..], &[]] {
            let out = bin.run(Device::Sim, args);
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                "outcome: value 8\ntrace: \n",
                "{:?} {args:?}: {}",
                opts.opt,
                out.status
            );
        }
    }
}

/// Decision 559: the simulated device grows a file to at most 2^24 bytes, as the
/// interpreter's does (`MAX_FILE_BYTES`): a write ending past it ends the run inconclusive on
/// both, and one ending at it succeeds on both.
#[test]
fn sim_file_size_limit() {
    let src = |off: &str| {
        format!(
            "fn main[sy: Sys, p: Panic]() -> Int {{
                let one: Array[1] u8 = array_repeat(0u8, 1);
                let name: Array[1] u8 = array_repeat(0u8, 1);
                byte_set[p](array_view_mut(&mut name), 0, 102u8);
                match sys_run[sy](op_cwd()) {{
                    Ok(d) => {{
                        let r = match sys_run[sy](op_openat(&d, array_view(&name), 7)) {{
                            Ok(fd) => {{
                                let a = sys_run[sy](op_write_at(&fd, array_view(&one), {off}usize));
                                sys_run[sy](op_close(fd));
                                match a {{ Ok(n) => 1, Err(e) => e }}
                            }},
                            Err(e) => e
                        }};
                        sys_run[sy](op_close(d));
                        r
                    }},
                    Err(e) => e
                }}
            }}"
        )
    };
    in_slice("at the limit", &src("16777215"));
    let past = src("16777216");
    let an = analysis(&past);
    let t = typed(&an);
    assert!(
        (Paths::new(&t, Limits::default(), Events::Skip).take(DIFF_MAX_PATHS))
            .all(|p| matches!(p.result, RunResult::Inconclusive { .. })),
        "the interpreter stops at its file limit"
    );
    let out = Bin::build(&past, O0).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: inconclusive (memory limit exhausted)\ntrace: \n"
    );
}

/// Decision 556: the runtime ignores SIGPIPE, so a write whose reader has gone is an
/// `EPIPE` result, not the end of the process: `write_at` on a socket whose peer closed, on each
/// real backend, still ends in an outcome.
#[test]
fn write_to_closed_socket_real_backends() {
    let port = reserve_port();
    let src = with_port(include_str!("native/write_closed_socket.w"), "8083", &port);
    run_real_backends(&Bin::build(&src, O0), None, &[], 1, "outcome: value ");
}

/// Decisions 4130–4137: every file-system op (`native/files.w`), through a completion executor,
/// `sys_run` and the root's `Loopback`: the interpreter's simulated world and the native simulator
/// agree (the differential), and io_uring and epoll, their path ops on the file pool, print the
/// same beneath an empty working directory, which the program leaves empty, with the simulator's
/// allocation count (the pool's jobs and path copies are the runtime's); the `Loopback` part
/// reaches the simulated tree there.
#[test]
fn file_ops_real_backends() {
    let inside = in_slice("files.w", include_str!("native/files.w"));
    let bin = Bin::compile(&inside.ir, O2);
    let want = "outcome: value 20305\ntrace: \n";
    assert_eq!(
        String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout),
        want
    );
    let counts = Scratch::new("file-ops-allocs");
    let file = counts.join("allocs");
    let rt = format!("--report --alloc-count-file {}", file.display());
    run_real_backends_in(
        &bin,
        &[],
        &[("WEIR_RT", &rt)],
        |_| {},
        want,
        |dir| {
            let left: Vec<_> = std::fs::read_dir(dir).expect("the directory").collect();
            assert!(left.is_empty(), "the program left {left:?}");
            let n = std::fs::read_to_string(&file).expect("the allocation count");
            assert_eq!(alloc_field(&n), Some(inside.counts[0]));
        },
    );
}

/// R-Path clause 2 on the real backends: a symbolic link out of the working directory (to `/`, to
/// `..`) fails `EXDEV` (18) whether it is the path's last component or leads to it, and one that
/// stays inside resolves (`openat2(RESOLVE_BENEATH)`).
#[test]
fn paths_stay_beneath_real_backends() {
    let src = "fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
        match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
    }
    fn main[sy: Sys, p: Panic]() -> Int {
        let pb: Array[32] u8 = array_repeat(0u8, 32);
        match sys_run[sy](op_cwd()) {
            Ok(d) => {
                let n = put_str[p](array_view_mut(&mut pb), 0usize, \"esc/etc/passwd\");
                let a = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, n), 1)));
                let m = put_str[p](array_view_mut(&mut pb), 0usize, \"up\");
                let b = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, m), 32)));
                let k = put_str[p](array_view_mut(&mut pb), 0usize, \"in/f\");
                let c = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, k), 1)));
                let j = put_str[p](array_view_mut(&mut pb), 0usize, \"up/x\");
                let e = match sys_run[sy](op_mkdirat(&d, slice[p](array_view(&pb), 0usize, j))) { Ok(u) => 0, Err(x) => x };
                sys_run[sy](op_close(d));
                a *% 1000000 +% b *% 10000 +% c *% 100 +% e
            },
            Err(x) => 0 -% x
        }
    }";
    let bin = Bin::build(src, O0);
    let prepare = |dir: &Path| {
        use std::os::unix::fs::symlink;
        std::fs::create_dir(dir.join("real")).expect("mkdir real");
        std::fs::write(dir.join("real/f"), b"x").expect("write real/f");
        symlink("/", dir.join("esc")).expect("symlink esc");
        symlink("..", dir.join("up")).expect("symlink up");
        symlink("real", dir.join("in")).expect("symlink in");
    };
    let want = "outcome: value 18180018\ntrace: \n";
    run_real_backends_in(&bin, &[], &[], prepare, want, |_| {});
}

/// Decision 14135 on the real backends: one name opened beneath a held directory takes
/// `openat(O_NOFOLLOW)` and a link is retried by `openat2(RESOLVE_BENEATH)`, so beneath `box`
/// a link to `/` (to read, as a directory), `..` itself, a loop of links and a dangling link out
/// opened to create are refused as a path is (`EXDEV` 18, `ELOOP` 40), and nothing is made
/// outside; a link to a directory or a file inside opens, a dangling one inside creates its
/// target, and a plain name is created.
#[test]
fn one_name_stays_beneath_real_backends() {
    let src = "fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
        match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
    }
    fn open_in[sy: Sys, p: Panic](d: &Fd, name: Str, flags: Int) -> Int {
        let pb: Array[16] u8 = array_repeat(0u8, 16);
        let n = put_str[p](array_view_mut(&mut pb), 0usize, name);
        opened[sy](sys_run[sy](op_openat(d, slice[p](array_view(&pb), 0usize, n), flags)))
    }
    fn main[sy: Sys, p: Panic]() -> Int {
        let pb: Array[4] u8 = array_repeat(0u8, 4);
        match sys_run[sy](op_cwd()) {
            Ok(d) => {
                let n = put_str[p](array_view_mut(&mut pb), 0usize, \"box\");
                let r = match sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, n), 32)) {
                    Ok(b) => {
                        let v = open_in[sy, p](&b, \"esc\", 1);
                        v = v *% 100 +% open_in[sy, p](&b, \"esc\", 32);
                        v = v *% 100 +% open_in[sy, p](&b, \"..\", 32);
                        v = v *% 100 +% open_in[sy, p](&b, \"loop\", 1);
                        v = v *% 100 +% open_in[sy, p](&b, \"out\", 6);
                        v = v *% 100 +% open_in[sy, p](&b, \"in\", 32);
                        v = v *% 100 +% open_in[sy, p](&b, \"lf\", 1);
                        v = v *% 100 +% open_in[sy, p](&b, \"dang\", 6);
                        v = v *% 100 +% open_in[sy, p](&b, \"plain\", 6);
                        sys_run[sy](op_close(b));
                        v
                    },
                    Err(x) => 0 -% x
                };
                sys_run[sy](op_close(d));
                r
            },
            Err(x) => 0 -% x
        }
    }";
    let bin = Bin::build(src, O0);
    let prepare = |dir: &Path| {
        use std::os::unix::fs::symlink;
        let b = dir.join("box");
        std::fs::create_dir_all(b.join("real")).expect("mkdir box/real");
        std::fs::write(b.join("real/f"), b"x").expect("write box/real/f");
        symlink("/", b.join("esc")).expect("symlink esc");
        symlink("loop", b.join("loop")).expect("symlink loop");
        symlink("../outside", b.join("out")).expect("symlink out");
        symlink("real", b.join("in")).expect("symlink in");
        symlink("real/f", b.join("lf")).expect("symlink lf");
        symlink("made", b.join("dang")).expect("symlink dang");
    };
    let after = |dir: &Path| {
        assert!(!dir.join("outside").exists(), "a file was made outside box");
        assert!(dir.join("box/made").is_file() && dir.join("box/plain").is_file());
    };
    let want = "outcome: value 181818401800000000\ntrace: \n";
    run_real_backends_in(&bin, &[], &[], prepare, want, after);
}

/// Systems.md §27.3: the metadata and link ops (`native/metadata.w`) interpreted, on the simulator
/// and on each real backend beneath an empty working directory print the same checks, each named
/// in the trace: what Linux answers alike on every file system (type bits, the owner's permission
/// bits, a link's mode, sizes, a file's link count, one inode number through a link and through a
/// descriptor, the errnos, a modification time within ten seconds of the wall clock). Inode
/// numbers, times and devices themselves are the kernel's on a real backend and the simulation's
/// elsewhere, so only those relations are compared; the run leaves the directory empty.
#[test]
fn metadata_real_backends() {
    let inside = in_slice("metadata.w", include_str!("native/metadata.w"));
    let bin = Bin::compile(&inside.ir, O2);
    let sim = String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout).into_owned();
    assert!(
        sim.starts_with("outcome: value 0\ntrace: fstat f: 128, ") && !sim.contains("wrong"),
        "{sim}"
    );
    run_real_backends_in(
        &bin,
        &[],
        &[],
        |_| {},
        &sim,
        |dir| {
            let left: Vec<_> = std::fs::read_dir(dir).expect("the directory").collect();
            assert!(left.is_empty(), "the program left {left:?}");
        },
    );
}

/// Systems.md §27.4: the corpus's link and listing cases (A-fs-symlink-sim, A-fs-list-kinds-sim,
/// A-fs-link-slash-sim), built natively, print on each real backend beneath an empty working
/// directory the outcome and trace they pin for the simulated tree: links made, read, followed and
/// removed, the 41st link `ELOOP`, a target out of the directory `EXDEV` once followed, a dangling
/// link `ENOENT`, a listing's kind bytes (`d_type`), and a trailing slash as the kernel walks it
/// (`readlinkat` of a non-link `EINVAL`, a creation through `/` `EISDIR`).
#[test]
fn symlink_real_backends() {
    for case in [
        "A-fs-symlink-sim",
        "A-fs-list-kinds-sim",
        "A-fs-link-slash-sim",
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/corpus/accept")
            .join(format!("{case}.w"));
        let src = std::fs::read_to_string(&path).expect("read case");
        let pinned = |key: &str| {
            (src.lines())
                .find_map(|l| l.strip_prefix(key))
                .unwrap_or_else(|| panic!("{case} pins `{key}`"))
        };
        let want = format!(
            "outcome: {}\ntrace: {}\n",
            pinned("//~ OUTCOME "),
            pinned("//~ TRACE ")
        );
        let bin = Bin::of(&file_analysis(&path, &src), O0);
        run_real_backends_in(&bin, &[], &[], |_| {}, &want, |_| {});
    }
}

/// Decisions 4137 and 4155 on the real backends: `op_close` answers the error the file's data met
/// (`native/dev_full.w`, run in `/dev`): a write to `/dev/full` fails `ENOSPC` and its close
/// `EINVAL` (`fdatasync` of a character device), as a blocking call and on the file pool. The
/// open is `TRUNC`, the write that fails none, so the close owes the sync (decision 4508).
#[test]
fn close_answers_sync_error_real_backends() {
    let bin = Bin::build(include_str!("native/dev_full.w"), O0);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let out = (bin.command(device, None).current_dir("/dev"))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "outcome: value 28222822\ntrace: \n",
            "{device:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Decision 4135: the root's `Env` reads a snapshot of the arguments and of the environment, as
/// bytes; a short buffer gets a prefix and the whole length. Every argument is the program's,
/// `--` and the runtime's flag names among them: the runtime reads its flags from `WEIR_RT`
/// (decision 4503). The simulated world, interpreted or native on the simulator, has the
/// arguments too, input the run was given, but no variables (decision 5398, gap 92: they were
/// dropped silently). `main` answers the argument count, their lengths' sum, the first's first
/// byte, a variable's length and whether `=` is refused as a name (`EINVAL`).
#[test]
fn env_args_and_vars() {
    let src = "fn main[e: Env, p: Panic]() -> Int {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        let n = 0;
        let total = 0;
        let first = 0;
        loop {
            match e.arg(wrap<Int, usize>(n), array_view_mut(&mut b)) {
                Ok(len) => {
                    total = total +% wrap<usize, Int>(len);
                    if n == 0 { first = match byte_get(array_view(&b), 0usize) { Some(x) => from<u8, Int>(x), None => 0 } } else { () };
                    n = n +% 1
                },
                Err(err) => { break }
            }
        };
        let name: Array[13] u8 = array_repeat(0u8, 13);
        let k = put_str[p](array_view_mut(&mut name), 0usize, \"WEIR_TEST_VAR\");
        let v = match e.var(array_view(&name), array_view_mut(&mut b)) { Ok(len) => wrap<usize, Int>(len), Err(err) => 0 -% err };
        let bad: Array[1] u8 = array_repeat(0u8, 1);
        let j = put_str[p](array_view_mut(&mut bad), 0usize, \"=\");
        let w = match e.var(array_view(&bad), array_view_mut(&mut b)) { Ok(len) => 0, Err(err) => err };
        n *% 100000000 +% total *% 1000000 +% first *% 1000 +% v *% 10 +% if w == 22 { 1 } else { 0 }
    }";
    let inside = in_slice("env", src);
    let bin = Bin::compile(&inside.ir, O2);
    let var = [("WEIR_TEST_VAR", "hello")];
    let sim = (bin.command(Device::Sim, None).args(["--", "a"]).envs(var))
        .output_within(RUN_LIMIT)
        .expect("run");
    assert_eq!(
        String::from_utf8_lossy(&sim.stdout),
        "outcome: value 203044981\ntrace: \n"
    );
    use std::os::unix::ffi::OsStrExt;
    let os = |b: &'static [u8]| std::ffi::OsStr::from_bytes(b);
    let runs: [(&[&std::ffi::OsStr], &str); 3] = [
        (
            &[
                os(b"--sequential-par"),
                os(b"--"),
                os(b"--coins"),
                os(b"x"),
                os(b"\xffab"),
            ],
            "outcome: value 529045051\ntrace: \n",
        ),
        (&[os(b"ab")], "outcome: value 102097051\ntrace: \n"),
        (
            &[os(b"--coins"), os(b"0"), os(b"q")],
            "outcome: value 309045051\ntrace: \n",
        ),
    ];
    for (args, want) in runs {
        run_real_backends_in(&bin, args, &var, |_| {}, want, |_| {});
    }
}

/// Systems.md §27.8: `Env.var_at` lists the start-time environment in its order as `NAME=VALUE`,
/// answering each variable's whole length past a short buffer, and `Env.program` the program's
/// name (`argv[0]`). The simulated world, interpreted or native on the simulator, has neither
/// (`Err(2)`); on each real backend the environment is exactly what the test passes (Rust's
/// `Command` passes it sorted by name, so `A=1` first) and the name the binary's path. `main`
/// answers the variables listed, their lengths' sum, the first one's first byte and the name's
/// length, or `0 - errno`.
#[test]
fn env_listing_and_program_real_backends() {
    let src = "fn main[e: Env]() -> Int {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        let n = 0;
        let total = 0;
        let first = 0;
        loop {
            match e.var_at(wrap<Int, usize>(n), array_view_mut(&mut b)) {
                Ok(len) => {
                    total = total +% wrap<usize, Int>(len);
                    if n == 0 { first = match byte_get(array_view(&b), 0usize) { Some(x) => from<u8, Int>(x), None => 0 } } else { () };
                    n = n +% 1
                },
                Err(err) => { break }
            }
        };
        let name = match e.program(array_view_mut(&mut b)) { Ok(len) => wrap<usize, Int>(len), Err(err) => 0 -% err };
        n *% 100000000 +% total *% 100000 +% first *% 1000 +% name
    }";
    let bin = Bin::compile(&in_slice("env listing", src).ir, O2);
    let sim = bin.run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&sim.stdout),
        "outcome: value -2\ntrace: \n"
    );
    let name = bin.path.as_os_str().len();
    assert!(name < 1000, "a scratch path of {name} bytes");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let out = (Command::new(&bin.path).env_clear())
            .env("WEIR_DEVICE", device.name())
            .rt(&["--report"])
            .envs([("A", "1"), ("BB", "22")])
            .output_within(RUN_LIMIT)
            .expect("run");
        // `A=1`, `BB=22`, `WEIR_DEVICE=uring` or `=epoll`, `WEIR_RT=--report`.
        let want = 4 * 100_000_000 + (3 + 5 + 17 + 16) * 100_000 + usize::from(b'A') * 1000;
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            format!("outcome: value {}\ntrace: \n", want + name),
            "{device:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Decision 11701: `Env.var_at` skips an environment entry with no `=` after its first byte, as
/// the interpreter's `std::env::vars_os` does (`tests/native/env_entries.w`, run by
/// `tests/native/env_launch.c`, which `execve`s it with `NOEQ`, `=x` and an empty entry among
/// well-formed ones): on each real backend the native binary prints and counts exactly what
/// `weir run` does. Natively they were listed too, three more indices, and `var_at` answered
/// strings that are not `NAME=VALUE`.
#[test]
fn env_listing_skips_malformed_entries_real_backends() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("env-launch");
    let launch = dir.join("env_launch");
    let st = Command::new(native::clang())
        .args(["-O2", "-Wall", "-Werror"])
        .arg(root.join("tests/native/env_launch.c"))
        .arg("-o")
        .arg(&launch)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        st.status.success(),
        "{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let src = root.join("tests/native/env_entries.w");
    let bin = Bin::build(&std::fs::read_to_string(&src).expect("read"), O0);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let entry = format!("WEIR_DEVICE={}", device.name());
        let run = |prog: &[&std::ffi::OsStr]| {
            let out = (Command::new(&launch).arg(&entry).args(prog))
                .output_within(RUN_LIMIT)
                .expect("run");
            String::from_utf8_lossy(&out.stdout).into_owned()
        };
        let native = run(&[bin.path.as_os_str()]);
        let interp = run(&[
            env!("CARGO_BIN_EXE_weir").as_ref(),
            "run".as_ref(),
            src.as_os_str(),
        ]);
        assert_eq!(
            native,
            format!("[A=1][B==2][C=][{entry}][WEIR_RT=--report]\noutcome: value 5\ntrace: \n"),
            "{device:?}"
        );
        assert_eq!(native, interp, "{device:?}: native against `weir run`");
    }
}

/// Systems.md §27.5: `op_realtime` on each real backend reads `CLOCK_REALTIME`, within a second
/// of the host's clock read around the run; on the simulator it is the epoch, the device clock
/// unmoved (the differential: interpreted and simulated agree, as A-sys-realtime-sim pins).
#[test]
fn realtime_real_backends() {
    let src = "fn main[sy: Sys]() -> Int { sys_run[sy](op_realtime()) }";
    let bin = Bin::compile(&in_slice("realtime", src).ir, O2);
    assert_eq!(
        String::from_utf8_lossy(&bin.run(Device::Sim, &[]).stdout),
        "outcome: value 1000000000000000000\ntrace: \n"
    );
    let now = || {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
        i128::try_from(t.expect("after 1970").as_nanos()).expect("in range")
    };
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let before = now();
        let out = bin.run(device, &[]);
        let after = now();
        let got = String::from_utf8_lossy(&out.stdout);
        let v: i128 = (got.strip_prefix("outcome: value "))
            .and_then(|r| r.lines().next()?.parse().ok())
            .unwrap_or_else(|| panic!("{device:?}: {got}"));
        let second = 1_000_000_000;
        assert!(
            before - second <= v && v <= after + second,
            "{device:?}: {v} not within a second of [{before}, {after}]"
        );
    }
}

/// Decision 4136: a run ends `exit <code>` and the process exits with that status when `main`
/// returns the prelude's `ExitCode`, or when the root's `Exit.exit` unwinds all of `main`, running
/// its guards on the way; beside a root `Throw`, each outcome keeps its own line and status. The
/// differential holds each run's status to its outcome's (`native::report_status`).
#[test]
fn exit_status_of_exit_code_and_exit() {
    let cases = [
        (
            "ExitCode",
            "fn main() -> ExitCode { event(\"main\"); ExitCode { code: 3u8 } }",
            "outcome: exit 3\ntrace: main\n",
        ),
        (
            "Exit with a guard",
            "fn inner[x: Exit]() -> Int { x.exit(4u8) }
            fn main[x: Exit]() -> Int {
                event(\"start\");
                let v = inner[x]() on_abort { event(\"guard\") };
                v
            }",
            "outcome: exit 4\ntrace: start, guard\n",
        ),
        (
            "Exit beside Throw",
            "fn main[t: Throw, x: Exit]() -> Int {
                if coin() { t.throw(\"boom\") } else { x.exit(255u8) }
            }",
            "outcome: exit 255\ntrace: \n",
        ),
    ];
    for (label, src, want) in cases {
        let inside = in_slice(label, src);
        let bin = Bin::compile(&inside.ir, O0);
        let sim = bin.run(Device::Sim, &[]);
        assert_eq!(String::from_utf8_lossy(&sim.stdout), want, "{label}");
        assert_eq!(sim.status.code(), native::report_status(want), "{label}");
        run_real_backends_in(&bin, &[], &[], |_| {}, want, |_| {});
    }
}

/// Systems.md §11.13: `examples/wc.weir` built natively counts real files in a scratch working
/// directory on io_uring and epoll as `weir run examples/wc.weir -- …` does there: with
/// `--report`, the same output (GNU `wc`'s lines and total, the paths `Buf<u8>::as_bytes` views
/// of the arguments) and status (0, 1 with a missing file, a directory and a path outside the
/// directory; with no file, standard input's counts), its arguments the binary's own, a `--` or a runtime flag's name
/// among them (decision 4503); without it, as a plain program (decision 4210), the same status
/// with only the program's `Stdout` on stdout and its `Stderr` on stderr; and its `#[test]`, over
/// `std::memfs` (the simulated tree through `Loopback`), passes under `weir test --native` on the
/// simulator as interpreted.
#[test]
fn wc_example_real_backends() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/wc.weir");
    let src = std::fs::read_to_string(&path).expect("read wc.weir");
    let bin = Bin::of(&file_analysis(&path, &src), O0);
    let dir = Scratch::new("native-wc");
    // A single word spans several reads, with a non-UTF8 byte in its last chunk.
    let mut input = vec![b'x'; 65536];
    input.extend_from_slice(b"\xff y\nz");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let out = output_fed(
            Command::new(&bin.path)
                .current_dir(dir.path())
                .env("WEIR_DEVICE", device.name()),
            &input,
        );
        assert!(out.status.success(), "{device:?}: {out:?}");
        assert_eq!(out.stdout, b"      1       3   65541\n", "{device:?}");
    }
    std::fs::write(dir.join("a.txt"), "one\ntwo\n").expect("write a.txt");
    std::fs::write(dir.join("b.txt"), "three  four\tfive\n").expect("write b.txt");
    std::fs::create_dir(dir.join("sub")).expect("mkdir sub");
    let cases: [&[&str]; 5] = [
        &["a.txt", "b.txt"],
        &["b.txt"],
        &["a.txt", "missing.txt", "sub", "/etc/hostname"],
        &[],
        &["--", "--report", "a.txt"],
    ];
    for args in cases {
        let weir = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .args(["run", path.to_str().expect("a UTF-8 path"), "--"])
            .args(args)
            .output_within(TOOL_LIMIT)
            .expect("weir run");
        let want = String::from_utf8_lossy(&weir.stdout);
        let ran = want.lines().any(|l| l.starts_with("outcome: "));
        assert!(ran, "{args:?}: weir run: {want}");
        for device in REAL_BACKENDS {
            if refused(device) {
                continue;
            }
            let out = (bin.command(device, None).current_dir(dir.path()).args(args))
                .output_within(RUN_LIMIT)
                .expect("run");
            assert_eq!(
                (String::from_utf8_lossy(&out.stdout), out.status.code()),
                (want.clone(), weir.status.code()),
                "{device:?} {args:?}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let plain = (Command::new(&bin.path).env("WEIR_DEVICE", device.name()))
                .current_dir(dir.path())
                .args(args)
                .output_within(RUN_LIMIT)
                .expect("run");
            let printed = want.split("outcome: ").next().unwrap_or_default();
            let stderr = String::from_utf8_lossy(&plain.stderr);
            assert_eq!(
                (
                    String::from_utf8_lossy(&plain.stdout).as_ref(),
                    plain.status.code()
                ),
                (printed, weir.status.code()),
                "{device:?} {args:?} plain: {stderr}",
            );
            // Each `stderr:` entry of the trace, a line on fd 2 instead (decision 4212).
            let written: String = (want.lines().last())
                .and_then(|l| l.strip_prefix("trace: "))
                .into_iter()
                .flat_map(|t| t.split(", "))
                .filter_map(|e| e.strip_prefix("stderr:"))
                .map(|e| format!("{e}\n"))
                .collect();
            assert_eq!(stderr, written, "{device:?} {args:?} plain stderr");
        }
    }
    let test = |native: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_weir"));
        cmd.current_dir(dir.path())
            .env("WEIR_DEVICE", "sim")
            .arg("test");
        if native {
            cmd.arg("--native");
        }
        let out = cmd.arg(&path).output_within(TOOL_LIMIT).expect("weir test");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };
    let interpreted = test(false);
    assert_eq!(interpreted.0, Some(0), "{}", interpreted.1);
    assert_eq!(test(true), interpreted);
}

/// `cmd`'s output with `input` on its standard input, written from a thread so a full pipe
/// cannot stall either side; a program that exits before reading it all closes the pipe early.
fn output_fed(cmd: &mut Command, input: &[u8]) -> Output {
    use std::io::Write;
    let mut child = (cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped()))
    .spawn()
    .expect("spawn");
    let mut pipe = child.stdin.take().expect("piped stdin");
    let input = input.to_vec();
    let feeder = std::thread::spawn(move || pipe.write_all(&input));
    let out = child.wait_with_output().expect("wait");
    let fed = feeder.join().expect("feeder");
    let early = |e: &std::io::Error| e.kind() == std::io::ErrorKind::BrokenPipe;
    assert!(
        fed.as_ref().map_or_else(early, |_| true),
        "write stdin: {fed:?}"
    );
    out
}

/// Decision 4502: a native binary reads its standard input through the root's `Stdin` as
/// `weir run` reads the process's: `std::io::read_line` (a first line longer than its 4096-byte
/// chunk) then `read_to_end` (past the runtime's 64 KiB buffer, the last line without its `\n`)
/// give the same bytes, output and status on io_uring and epoll; with no input, and on the
/// simulator whatever the input, both reads find the end.
#[test]
fn stdin_real_backends() {
    let src = "use std::buf::{Buf};
use std::io::{read_line, read_to_end};

fn main() -> Int with Stdin, Stdout, Alloc {
    let first: Buf<u8> = Buf::new();
    let lines = 0;
    match read_line(&mut first) {
        Ok(true) => lines = 1,
        _ => (),
    };
    let rest: Buf<u8> = Buf::new();
    let n = match read_to_end(&mut rest) {
        Ok(n) => n.wrap::<Int>(),
        Err(e) => 0 -% e.errno().unwrap_or(0),
    };
    Stdout.write(\"first: \");
    Stdout.write_bytes(first.as_bytes());
    Stdout.write(\"rest: \");
    Stdout.write_bytes(rest.as_bytes());
    lines *% 1000000 +% n
}
";
    let dir = Scratch::new("native-stdin");
    let path = dir.join("stdin.weir");
    std::fs::write(&path, src).expect("write stdin.weir");
    let bin = Bin::of(&file_analysis(&path, src), O0);
    let mut long = vec![b'a'; 5000];
    long.push(b'\n');
    long.extend((0..200_000u32).map(|i| {
        if i % 61 == 60 {
            b'\n'
        } else {
            b'0' + (i % 10) as u8
        }
    }));
    let inputs: [&[u8]; 3] = [b"", b"one\ntwo\nthree", &long];
    for input in inputs {
        let weir = output_fed(
            Command::new(env!("CARGO_BIN_EXE_weir")).args(["run", path.to_str().expect("UTF-8")]),
            input,
        );
        assert!(
            weir.stdout.windows(9).any(|w| w == b"outcome: "),
            "weir run"
        );
        for device in REAL_BACKENDS {
            if refused(device) {
                continue;
            }
            let out = output_fed(&mut bin.command(device, None), input);
            assert!(
                out.stdout == weir.stdout && out.status.code() == weir.status.code(),
                "{device:?} on {} input bytes: {}",
                input.len(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let sim = output_fed(&mut bin.command(Device::Sim, None), input);
        // The report ends the program's unterminated last line before its own (decision 4030).
        let at_end = "first: rest: \noutcome: value 0\ntrace: \n";
        assert_eq!(String::from_utf8_lossy(&sim.stdout), at_end, "sim");
    }
}

/// Runs `cmd` with its stdout a pipe, waits until `marker` has come out of it, and only then
/// calls `release`, which lets the program finish (it is handed the program's stdin). A
/// program that keeps `marker` in a buffer while it waits for `release` fails here in 20 s.
fn seen_before_release(
    cmd: &mut Command,
    marker: &[u8],
    release: impl FnOnce(std::process::ChildStdin),
) {
    use std::io::Read;
    let mut child = (cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped()))
    .spawn()
    .expect("spawn");
    let mut stdout = child.stdout.take().expect("piped stdout");
    let stdin = child.stdin.take().expect("piped stdin");
    let (tx, rx) = std::sync::mpsc::channel();
    let reader = std::thread::spawn(move || {
        let (mut all, mut chunk) = (Vec::new(), [0u8; 256]);
        while let Ok(n @ 1..) = stdout.read(&mut chunk) {
            all.extend_from_slice(&chunk[..n]);
            let _ = tx.send(all.clone());
        }
    });
    let seen = loop {
        match rx.recv_timeout(Duration::from_secs(20)) {
            Ok(all) if all.starts_with(marker) => break true,
            Ok(_) => {}
            Err(_) => break false,
        }
    };
    if seen {
        release(stdin);
    } else {
        let _ = child.kill();
    }
    let out = child.wait_with_output().expect("wait");
    reader.join().expect("reader");
    assert!(
        seen && out.status.code().is_some(),
        "`{}` was not written before the program waited: {} {}",
        String::from_utf8_lossy(marker),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Decision 4817: what a program printed is written before it waits, however stdout is
/// buffered. Under each of std's executors a server prints `ready` once it listens and then
/// waits in `accept` (a blocking call under `Blocking`, a reap of its worker under `Evented`);
/// this test connects only after it has read that line from the pipe, so a line kept in the
/// buffer leaves both waiting. A prompt with no newline is seen before `read_line` waits for
/// its answer.
#[test]
fn stdout_is_written_before_a_wait_real_backends() {
    let port = reserve_port();
    let server = |executor: &str, row: &str| {
        format!(
            "use std::net::{{Addr, Net, Blocking, Evented, Listener}};

fn serve(l: Listener, got: &Atomic<Int>) with Net {{
    match l.accept() {{
        Ok(_s) => got.store(1, SeqCst),
        Err(_) => (),
    }};
    stop()
}}

fn main() -> Int with {row} {{
    let got = atomic(0);
    with {executor} {{
        match Listener::bind(Addr::loopback({}), 8) {{
            Ok(l) => {{
                Stdout.write(\"ready\\n\");
                spawn(move(l) || serve(l, &got))
            }},
            Err(_) => (),
        }}
    }};
    got.load(SeqCst)
}}
",
            port.n
        )
    };
    let prompt = "use std::buf::{Buf};
use std::io::{read_line};

fn main() -> Int with Stdin, Stdout, Alloc {
    Stdout.write(\"name? \");
    let line: Buf<u8> = Buf::new();
    match read_line(&mut line) {
        Ok(true) => 1,
        _ => 0,
    }
}
";
    let dir = Scratch::new("native-flush");
    let build = |name: &str, src: &str| {
        let path = dir.join(name);
        std::fs::write(&path, src).expect("write program");
        Bin::of(&file_analysis(&path, src), O0)
    };
    let blocking = server(
        "Blocking(slots(), atomic(false))",
        "Alloc, Stdout, Reactor, Sys, Threads",
    );
    let evented = server(
        "Evented(slots(), 2, atomic(false))",
        "Alloc, Reactor, Stdout, Sys, Threads",
    );
    let servers = [
        build("blocking.weir", &blocking),
        build("evented.weir", &evented),
    ];
    let prompt = build("prompt.weir", prompt);
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        for bin in &servers {
            seen_before_release(&mut bin.command(device, None), b"ready\n", |_stdin| {
                TcpStream::connect(("127.0.0.1", port.n)).expect("connect to the listener");
            });
        }
        seen_before_release(&mut prompt.command(device, None), b"name? ", |mut stdin| {
            use std::io::Write;
            stdin.write_all(b"weir\n").expect("answer the prompt");
        });
    }
}

/// Decision 4158: `tests/std/net_files.weir` serves a connection and keeps what it received in a
/// file under one `std::net` executor, `Evented` then `Blocking`, natively: on the simulator, as
/// interpreted, and on io_uring and epoll in an empty scratch working directory (socket ops and
/// file-pool ops completing into one table), which it leaves empty.
#[test]
fn net_and_files_on_one_executor_real_backends() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/net_files.weir");
    let src = std::fs::read_to_string(&path).expect("read net_files.weir");
    let bin = Bin::of(&file_analysis(&path, &src), O0);
    let want = "outcome: value 0\ntrace: kept ping, evented done, kept ping, blocking done\n";
    let dir = Scratch::new("native-net-files");
    let devices = std::iter::once(Device::Sim).chain(REAL_BACKENDS);
    for device in devices {
        if device != Device::Sim && refused(device) {
            continue;
        }
        let out = (bin.command(device, None).current_dir(dir.path()))
            .output_within(RUN_LIMIT)
            .expect("run");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            want,
            "{device:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let left: Vec<_> = std::fs::read_dir(dir.path()).expect("read dir").collect();
        assert!(left.is_empty(), "{device:?} left {left:?}");
    }
}

/// Decision 4157: a native binary's `--dir <path>:<name>` runtime flag (in `WEIR_RT`, decision
/// 4503) hands the program the directory by name on io_uring and epoll, as `weir run --dir` does:
/// `std::fs::preopen` opens it and a file beneath it is read; an unhanded name is `ENOENT`; a
/// directory that cannot be opened ends the process with status 2 before the program runs.
#[test]
fn preopened_directories_real_backends() {
    let src = "use std::fs::{Fs, Blocking, preopen};

fn main() -> Int with Sys, Alloc, Panic {
    let name = [0u8; 4];
    name.put_str(0, \"data\");
    let path = [0u8; 5];
    path.put_str(0, \"x.txt\");
    with Blocking {
        match preopen(&name) {
            Ok(d) => match d.read_all(&path) {
                Ok(b) => b.len().wrap::<Int>(),
                Err(e) => 0 -% e.errno().unwrap_or(0),
            },
            Err(e) => 0 -% e.errno().unwrap_or(0),
        }
    }
}
";
    let dir = Scratch::new("native-preopen");
    let file = dir.join("p.weir");
    std::fs::write(&file, src).expect("write p.weir");
    std::fs::create_dir(dir.join("d")).expect("mkdir d");
    std::fs::write(dir.join("d/x.txt"), "hello").expect("write x.txt");
    let bin = Bin::of(&file_analysis(&file, src), O0);
    let spec = format!("{}:data", dir.join("d").to_str().expect("utf-8 path"));
    let weir = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .args(["run", "--dir", &spec, "p.weir"])
        .output_within(TOOL_LIMIT)
        .expect("weir run");
    let want = String::from_utf8_lossy(&weir.stdout).into_owned();
    assert_eq!(want, "outcome: value 5\ntrace: \n");
    for device in REAL_BACKENDS {
        if refused(device) {
            continue;
        }
        let run = |args: &[&str]| {
            (bin.command(device, None).current_dir(dir.path()).rt(args))
                .output_within(RUN_LIMIT)
                .expect("run")
        };
        let out = run(&["--dir", &spec]);
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{device:?}");
        let out = run(&["--dir", "d:other"]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "outcome: value -2\ntrace: \n",
            "{device:?}"
        );
        let out = run(&["--dir", "nowhere:data"]);
        assert_eq!(out.status.code(), Some(2), "{device:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("--dir"),
            "{device:?}"
        );
    }
}

/// Decisions 556 and 14690: an outcome report lost to a closed pipe ends the process by SIGPIPE,
/// never as a success, though the runtime ignores SIGPIPE for its devices' pipes and sockets; a
/// run printing nothing ends normally (`std::process::Command` starts the child with the default
/// disposition).
#[test]
fn closed_stdout_ends_by_sigpipe_only_when_output_is_lost() {
    use std::os::unix::process::ExitStatusExt;
    let ended = |src: &str, report: bool| {
        let bin = Bin::build(src, O0);
        let mut cmd = Command::new(&bin.path);
        cmd.env("WEIR_DEVICE", "sim");
        if report {
            cmd.rt(&["--report"]);
        }
        // The reader is gone before the process starts.
        let (reader, writer) = std::io::pipe().expect("pipe");
        drop(reader);
        let mut child = cmd.stdout(writer).spawn().expect("spawn");
        child.wait().expect("wait")
    };
    assert_eq!(ended("fn main() -> Int { 7 }", true).signal(), Some(13));
    let quiet = ended("fn main() -> Int { 7 }", false);
    assert!(quiet.success(), "{quiet}");
}

/// `axpy` over two views (decision 3856).
const VIEWS: &str = r#"use std::buf::{Buf};

fn axpy(y: &mut [i32], x: &[i32], a: i32) requires x.len == y.len {
    for i in 0usize..y.len() {
        y[i] = y[i] +% a *% x[i];
    }
}

fn main() -> i64 with Alloc, Panic {
    let xs: Buf<i32> = Buf::with_capacity(64usize);
    let ys: Buf<i32> = Buf::with_capacity(64usize);
    for i in 0usize..64usize { xs.push(3i32); ys.push(1i32) };
    let y = &mut ys[0usize..ys.len()];
    let x = &xs[0usize..xs.len()];
    if x.len() == y.len() { axpy(y, x, 2i32) } else { () };
    let total: i64 = 0i64;
    for v in &ys { total +%= i64::from(*v) };
    total
}
"#;

/// Decision 3856: an `&mut` view parameter crosses a call as its address and its length, the
/// address `noalias` as a thin `&mut`'s is (R-Loan), so `axpy`'s loop vectorizes with no
/// runtime overlap check; a shared view of frozen elements is `noalias readonly`.
#[test]
fn mut_view_params_are_noalias() {
    let an = file_analysis(Path::new("views.weir"), VIEWS);
    let ir = native::emit_llvm(&typed(&an), EmitOpts::new(an.sources()))
        .expect("inside the slice")
        .ir;
    let sig = |f: &str| {
        (ir.lines())
            .find(|l| l.starts_with("define internal") && l.contains(f))
            .unwrap_or_else(|| panic!("`{f}` is defined"))
            .to_string()
    };
    assert!(
        sig("fn_axpy").contains(
            "(ptr noalias %arg.0.ptr, i64 %arg.0.len, ptr noalias readonly %arg.1.ptr, i64 %arg.1.len, i32 %arg.2)"
        ),
        "{}",
        sig("fn_axpy")
    );
    assert!(!optimised(&ir).contains("vector.memcheck"));
    let out = Bin::compile(&ir, O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "outcome: value 448\ntrace: \n"
    );
}

/// A frozen `&Cfg` beside a plain `&mut`, in a function and in a tail clause; a `&Mutex`, an
/// `&Atomic`, and a `Ref` and an `&` whose pointee reaches its own `Ref` (`x.q.back` is `x`),
/// through which the callee writes it. The `Ref` was an `&mut *x` until decision 7715: no
/// `&mut` points into storage a `Ref` reaches (W-Type), so the handle is passed itself.
const ALIASES: &str = r#"
struct Cfg: forget copy { k: Int, b: Int }
struct Q: destruct { back: Option<Ref[home] P> }
struct P: destruct { v: Int, q: Ref[home] Q }
effect Step { tail op step(out: &mut Int, cfg: &Cfg) -> Unit; }
handler H for Step { tail step(out: &mut Int, cfg: &Cfg) { *out = *out *% cfg.k +% cfg.b } }
fn scaled(out: &mut Int, cfg: &Cfg) -> Unit { *out = *out *% cfg.k +% cfg.b }
fn locked[l: Lock](m: &Mutex[Int]) -> Int { l.with_lock(m, |p: &mut Int| -> Int { *p }) }
fn counted(a: &Atomic[Int]) -> Int { atomic_load(a, SeqCst) }
fn through_mut<r: region>(s: Ref[r] P[r]) -> Int {
    let w = s.v;
    let q = s.q;
    match q.back { Some(p) => { p.v = 5 }, None => {} };
    (w *% 100) +% s.v
}
fn through_shared<r: region>(s: &P[r]) -> Int {
    let w = s.v;
    let q = s.q;
    match q.back { Some(p) => { p.v = 7 }, None => {} };
    (w *% 100) +% s.v
}
fn main[al: Alloc, l: Lock]() -> Int {
    let cfg = Cfg { k: 3, b: 1 };
    let n = 2;
    scaled(&mut n, &cfg);
    with h = H { h.step(&mut n, &cfg) };
    let m = mutex(n);
    let a = atomic(10);
    let ar = arena[al]();
    let q: Ref[ar] Q[ar] = alloc_ref(ar, Q { back: None<Ref[ar] P[ar]> });
    let x: Ref[ar] P[ar] = alloc_ref(ar, P { v: 2, q: q });
    q.back = Some<Ref[ar] P[ar]>(x);
    let one = through_mut(x);
    let two = through_shared(&*x);
    locked[l](&m) *% 1000000 +% counted(&a) *% 10000 +% one *% 1000 +% two
}
"#;

/// An `&` whose pointee is frozen (W-Type clause 15) is `noalias readonly`, and a tail clause's
/// parameters are marked as a function's; a `Mutex` or `Atomic` pointee, written behind the
/// `&`, gets nothing, nor does a `Ref` parameter or a pointee reaching a `Ref`, `Rc` or `Gen`
/// handle, since a handle read out of it may write it. Decision 440's `noalias` on
/// `through_mut`'s `s` (then an `&mut`) made -O2 return 202 for its 205: LLVM kept `s.v` across
/// the write through `x.q.back`.
#[test]
fn param_alias_attributes() {
    let ir = emit_ir(ALIASES);
    let sig = |f: &str| {
        (ir.lines())
            .find(|l| l.starts_with("define internal") && l.contains(f))
            .unwrap_or_else(|| panic!("`{f}` is defined"))
            .to_string()
    };
    for (f, params) in [
        (
            "fn_scaled",
            "(ptr noalias %arg.0, ptr noalias readonly %arg.1)",
        ),
        (
            "cl_H_step",
            "(ptr %arg.0, ptr noalias %arg.1, ptr noalias readonly %arg.2)",
        ),
        ("fn_locked", "(ptr %arg.0, ptr %arg.1)"),
        ("fn_counted", "(ptr %arg.0)"),
        ("fn_through_mut", "(ptr %arg.0)"),
        ("fn_through_shared", "(ptr %arg.0)"),
    ] {
        assert!(sig(f).contains(params), "{}", sig(f));
    }
    for opts in [O0, O2] {
        let out = Bin::compile(&ir, opts).run(Device::Sim, &[]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "outcome: value 22305507\ntrace: \n"
        );
    }
}

/// Decisions 3857, 3858: `--remarks` names each loop by the Weir line and column of its `for`,
/// position first; under `--target-cpu x86-64-v3` the vectorizer takes AVX2's eight lanes. Only
/// the program's own loops are reported; `--remarks=all` adds std's (the loops `Buf::push` and
/// the slice iterator inline here), at std's copy on disk.
#[test]
fn remarks_name_weir_lines() {
    let an = file_analysis(Path::new("views.weir"), VIEWS);
    let t = typed(&an);
    let dir = Scratch::new("native-remarks");
    let std_dir = weir::stdlib::on_disk().expect("std on disk");
    let in_std = |out: &str| out.lines().any(|l| Path::new(l).starts_with(std_dir));
    let all = {
        let opts = BuildOpts {
            opt: OptLevel::O2,
            remarks: Remarks::On { std: true },
            ..BuildOpts::O0
        };
        native::build_executable(&t, an.sources(), &dir.join("bin"), opts)
            .expect("builds")
            .clang
    };
    assert!(in_std(&all), "{all}");
    let remarks = |cpu: Option<&str>| {
        let opts = BuildOpts {
            opt: OptLevel::O2,
            remarks: Remarks::On { std: false },
            target: Target { cpu, features: &[] },
            ..BuildOpts::O0
        };
        native::build_executable(&t, an.sources(), &dir.join("bin"), opts)
            .expect("builds")
            .clang
    };
    let host = remarks(None);
    assert!(!in_std(&host), "{host}");
    assert!(
        host.lines()
            .any(|l| l.starts_with("views.weir:4:5: remark: vectorized loop")),
        "{host}"
    );
    if cfg!(target_arch = "x86_64") {
        let v3 = remarks(Some("x86-64-v3"));
        assert!(
            v3.contains("views.weir:4:5: remark: vectorized loop (vectorization width: 8"),
            "{v3}"
        );
    }
    // A loop the vectorizer did not take is reported too: clang keeps only the last
    // `-Rpass-missed=` flag, so the inliner's (`--remarks` lists kept `always` calls) shares one
    // pattern with the vectorizer's (round r14255's review, P1-2).
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/bytes_search.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/bytes_search.weir");
    let an = file_analysis(&path, &src);
    let opts = BuildOpts {
        opt: OptLevel::O2,
        remarks: Remarks::On { std: false },
        ..BuildOpts::O0
    };
    let missed = native::build_executable(&typed(&an), an.sources(), &dir.join("bin"), opts)
        .expect("builds")
        .clang;
    let line =
        "bytes_search.weir:41:18: remark: loop not vectorized [-Rpass-missed=loop-vectorize]";
    assert!(missed.lines().any(|l| l.ends_with(line)), "{missed}");
}

/// `n` handlers of `G`, each forwarding to the one below, nested in `main`, whose innermost body
/// performs through the first, the middle and the last: shared ones driving a continuation, or
/// `tail` ones.
fn forwarding_nest(n: usize, shared: bool) -> String {
    let mut s = String::new();
    if shared {
        s += "effect G { linear op get(x: Int) -> Int; }\n";
        s += "handler Base for G { linear get(x: Int) cont k { resume k(x) } }\n";
    } else {
        s += "effect G { tail op get(x: Int) -> Int; }\n";
        s += "handler Base for G { tail get(x: Int) { x } }\n";
    }
    for i in 1..=n {
        s += &if shared {
            format!(
                "handler F{i}[down: G] for G shared {{ linear get(x: Int) cont k {{ \
                 let v = down.get(x +% {i}); resume k(v) }} }}\n"
            )
        } else {
            format!("handler F{i}[down: G] for G {{ tail get(x: Int) {{ down.get(x +% {i}) }} }}\n")
        };
    }
    let mut e = format!("h1.get(0) +% h{}.get(0) +% h{n}.get(0)", n / 2);
    for i in (1..=n).rev() {
        e = format!("with h{i} = F{i}[h{}] {{ {e} }}", i - 1);
    }
    s + &format!("fn main() -> Int {{ with h0 = Base {{ {e} }} }}\n")
}

/// Decision 6020: a `with` body is passed only the capabilities it can reach, not every one in
/// scope (`FnBuilder::prune_caps`), so the IR of `n` nested forwarding handlers grows linearly
/// in `n` (it grew as `n²`: 2.39 and 2.71 per doubling from 32 to 64, shared and `tail`), and a
/// body still reaches each outer handler it names past the ones of its effect below it.
#[test]
fn nested_with_bodies_pass_only_reached_capabilities() {
    for shared in [true, false] {
        inside(
            &format!("forwarding nest, shared {shared}"),
            &analysis(&forwarding_nest(12, shared)),
        );
        let [small, large] = [32, 64].map(|n| emit_ir(&forwarding_nest(n, shared)).len());
        assert!(
            large * 100 < small * 210,
            "shared {shared}: IR {small} bytes at 32 handlers, {large} at 64"
        );
    }
}

/// `std::regex` at full size (tests/std's step budget holds a few patterns a test), each program
/// built with -O2 and run with `full`: tests/std/regex_corpus.weir, every case against what the
/// regex crate 1.13.2 answered for it; tests/std/regex_long.weir, a DFA that thrashes on 3000
/// bytes and a search per line over 4 MB of text, the counts the crate's on the same text;
/// tests/std/regex_literal.weir, a one-literal search at every length to 300 and every position,
/// against a search a byte at a time; tests/std/regex_engines.weir, the groups of 10000
/// generated patterns by the engine `Regex::new` chose against the Pike VM's;
/// tests/std/regex_dfa.weir, the lazy DFAs' `find_at`, `shortest_match_at`, `is_match_at` and
/// `Matches` walk for nine patterns over 20000 haystacks each, against searches a character
/// at a time; tests/std/regex_walk.weir, `Matches::next` and `Matches::count` over one literal
/// every 2 to 140 bytes at lengths to 700, against a walk a byte at a time;
/// tests/std/regex_words.weir, Unicode word boundaries before and after every scalar below
/// U+0800 and patterns of them around large classes, against a search a character at a time,
/// 3000 random patterns on the Pike VM against their ASCII spelling on the lazy DFA, and 2000
/// random patterns of every Unicode word boundary on the lazy DFA, which decodes characters,
/// against the Pike VM; tests/std/regex_cache.weir, a `Cache` shared by 200 haystacks a pattern,
/// one of them a DFA's thrash, against a cache fresh for each.
#[test]
fn regex_long_native() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cases: &[(&str, &str)] = &[
        ("regex_corpus", "331 cases, 0 failed"),
        (
            "regex_long",
            "1 match, ending at 2998\n286 lines with an address, 286 with bob",
        ),
        ("regex_literal", "85610 searches, 0 differ"),
        ("regex_dfa", "9212969 searches, 0 differ"),
        ("regex_walk", "42117 walks, 0 differ"),
        ("regex_words", "1344272 searches, 0 differ"),
        (
            "regex_engines",
            "10000 patterns, 2369 one-pass, 973170 searches, 0 differ",
        ),
        ("regex_cache", "229544 searches, 0 differ"),
    ];
    common::par_map(cases, |(name, last)| {
        let path = root.join(format!("tests/std/{name}.weir"));
        let src = std::fs::read_to_string(&path).expect("read a regex program");
        let bin = Bin::of(&file_analysis(&path, &src), O2);
        let out = (bin.command(Device::Sim, None).arg("full"))
            .output_within(RUN_LIMIT)
            .expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        let want = format!("{last}\noutcome: value ()\ntrace: \n");
        assert!(got.ends_with(&want), "{name} full: got\n{got}");
    });
}

/// std's searches whose kernels differ by level, each program built with -O2 and run with
/// `full` at each level `Widest` installs, one run a part: the host's, x86-64-v2
/// (`WEIR_CPU=sse42`) and the baseline (`none`), where Teddy gives way to the places (decision
/// 14185), so every level gives the same count and no difference. tests/std/regex_sets.weir,
/// sets of literals (folded, a shared key, one to three places, Teddy of two to four masks
/// verified by bucket and by key, with and without places, a bucket of ten, `(?i)` case variants
/// in one and two groups of pairs) at every length to 200 and every position, against a search a
/// byte at a time; tests/std/scan_find.weir, `std::scan`'s `find`, `find2`, `find3` and `rfind`
/// at every length to 330 and every position, against a search a byte at a time;
/// tests/std/regex_folded.weir, literals under case folding (`ſ`, the Kelvin sign, final sigma)
/// in every form at every length to 200 and every position, and in runs of a letter where the
/// walk gives up for the forward DFA, across the DFA's stretch, against a search a character at
/// a time and the same pattern in a group, which the lazy DFAs search.
#[test]
fn search_kernels_every_level_native() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let progs: &[(&str, &str)] = &[
        ("regex_sets", "311612 searches, 0 differ"),
        ("scan_find", "2187910 searches, 0 differ"),
        ("regex_folded", "728917 searches, 0 differ"),
    ];
    let bins = common::par_map(progs, |(name, _)| {
        let path = root.join(format!("tests/std/{name}.weir"));
        let src = std::fs::read_to_string(&path).expect("read a search program");
        Bin::of(&file_analysis(&path, &src), O2)
    });
    let runs: Vec<(usize, Option<&str>)> = (0..progs.len())
        .flat_map(|p| [None, Some("sse42"), Some("none")].map(|cpu| (p, cpu)))
        .collect();
    common::par_map(&runs, |&(p, cpu)| {
        let (name, last) = progs[p];
        let mut c = bins[p].command(Device::Sim, None);
        c.env_remove("WEIR_CPU");
        if let Some(set) = cpu {
            c.env("WEIR_CPU", set);
        }
        let out = (c.arg("full")).output_within(RUN_LIMIT).expect("run");
        let got = String::from_utf8_lossy(&out.stdout);
        let want = format!("{last}\noutcome: value ()\ntrace: \n");
        assert!(got.ends_with(&want), "{name} full at {cpu:?}: got\n{got}");
    });
}

/// `std::regex` over every scalar value's encoding (decision 14170): tests/std/regex_scalars.weir
/// built with -O2 and run as 32 parts (`full k`, every 32nd scalar from `k`, a few CPU-seconds
/// each, so a loaded host stays inside RUN_LIMIT), each scalar a one-literal pattern and one of a
/// set, plain and `(?i)`, at six offsets of mixed text, against a search a byte at a time; and
/// each search twice more cut at a NUL byte placed about the match (decision 14320).
#[test]
fn regex_scalars_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/regex_scalars.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/regex_scalars.weir");
    let bin = Bin::of(&file_analysis(&path, &src), O2);
    let parts: Vec<usize> = (0..32).collect();
    let counts = common::par_map(&parts, |k| {
        let out = (bin
            .command(Device::Sim, None)
            .arg("full")
            .arg(k.to_string()))
        .output_within(RUN_LIMIT)
        .expect("run");
        let got = String::from_utf8_lossy(&out.stdout).into_owned();
        let line = got.lines().next().unwrap_or_default().to_owned();
        let n = line.strip_suffix(" searches, 0 differ");
        assert!(
            got.ends_with("\noutcome: value ()\ntrace: \n") && n.is_some(),
            "part {k}: got\n{got}"
        );
        n.and_then(|n| n.parse::<usize>().ok()).expect("a count")
    });
    assert_eq!(counts.iter().sum::<usize>(), 80_068_608);
}

/// std::ucd's lookup code over every scalar value and every class: tests/std/ucd_tables.weir
/// with its `every` as `main`, built with -O2, answers the hash of the UCD files' answers
/// (tests/unicode/ucd.rs `ucd_every`).
#[test]
fn ucd_every_scalar_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/ucd_tables.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/ucd_tables.weir");
    let src = (src.replace("fn main() -> u64 {", "fn probed() -> u64 {"))
        .replace("fn every() -> u64 {", "fn main() -> u64 {");
    let want = unicode_ucd::ucd_every();
    let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        format!("outcome: value {want}\ntrace: \n")
    );
}

/// std::width's lookup code over every scalar value: tests/std/width_tables.weir with its
/// `every` as `main`, built with -O2, answers the hash of both widths of every scalar value by
/// unicode-width 0.2.3's rules over the UCD files (tests/unicode/ucd.rs `width_every`).
#[test]
fn width_every_scalar_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/width_tables.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/width_tables.weir");
    let src = (src.replace("fn main() -> u64 {", "fn probed() -> u64 {"))
        .replace("fn every() -> u64 {", "fn main() -> u64 {");
    let want = unicode_ucd::width_every();
    let out = Bin::of(&file_analysis(&path, &src), O2).run(Device::Sim, &[]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        format!("outcome: value {want}\ntrace: \n")
    );
}

/// `std::toml::parse` over the whole crate corpus (decision 10640): tests/std/toml_corpus.weir
/// with `full`, built with -O2 (the suite's interpreter runs every fourth case), each of
/// the 178 texts answered as `toml` 1.2.1 answers it.
#[test]
fn toml_corpus_native() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/toml_corpus.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/toml_corpus.weir");
    let bin = Bin::of(&file_analysis(&path, &src), O2);
    let out = (bin.command(Device::Sim, None).arg("full"))
        .output_within(RUN_LIMIT)
        .expect("run");
    let got = String::from_utf8_lossy(&out.stdout);
    let want = "178 cases, 0 differ\noutcome: value ()\ntrace: \n";
    assert!(got.ends_with(want), "toml corpus full: got\n{got}");
}

/// A `with` whose value is its enclosing clause's abstract answer (`resume k(())` in a clause
/// body, where the checker records no type for it) lowers with the answer's type from the body:
/// the handler it installs has no fallible clause and makes no task, as every such handler's
/// clauses fix its answer type, so none installs where the answer is abstract (`W-Type`).
#[test]
fn with_valued_by_a_clause_answer() {
    in_slice("with in a clause", WITH_IN_A_CLAUSE);
}

const WITH_IN_A_CLAUSE: &str = r#"
effect P { once op a() -> Unit; }
effect Q { tail op q() -> Int; }
handler Plain for Q { tail q() { 1 } }
handler Outer[al: Alloc] for P { once a() cont k { with g = Plain { resume k(()) } } }
fn main[al: Alloc]() -> Int { with h = Outer[al] { h.a(); 5 } }
"#;

/// A `with` checked `!` whose body lowers to another type, a `!` operand having ended its path
/// inside a larger expression (R-Escape clause 12: `id(return …)`), lowers as `!`, matching the
/// interpreter, never as the body's `Int` against its checked type.
#[test]
fn with_checked_never_inside_a_larger_expression() {
    in_slice("with ended by an operand", WITH_ENDED_BY_AN_OPERAND);
}

const WITH_ENDED_BY_AN_OPERAND: &str = r#"
effect Q { tail op q() -> Int; }
handler Plain for Q { tail q() { 1 } }
fn id(x: Int) -> Int { x }
fn seven() -> Int { 7 }
fn main() -> Int { let v: Int = with g = Plain { id(return seven()) }; v +% 1 }
"#;

/// `weir build --cost-report`'s frame sizes and alignments are LLVM's: for each suspending unit
/// of an evented server and of a program with frames past a chunk, the size and alignment of
/// its `%s.sframe.<symbol>` type in the build's own IR, folded by clang.
#[test]
fn cost_report_frames_are_the_ir_frames() {
    use std::fmt::Write as _;
    use weir::json::Json;
    // `llvm.rs`'s `Ident`: every byte that is not alphanumeric, `_` or `.` spelled `_XX`.
    let ident = |name: &str| {
        let mut out = String::from("%s.sframe.");
        for b in name.bytes() {
            match b.is_ascii_alphanumeric() || b == b'_' || b == b'.' {
                true => out.push(char::from(b)),
                false => _ = write!(out, "_{b:02x}"),
            }
        }
        out
    };
    let dir = Scratch::new("cost-frames");
    for program in [
        "examples/http/evented.weir",
        "tests/native/par_big_frames.w",
    ] {
        let ll = dir.join("p.ll");
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .args(["build", "--emit-llvm", "-o"])
            .arg(&ll)
            .args(["--cost-report=json", program])
            .output_within(TOOL_LIMIT)
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{program}: {stderr}");
        let report = Json::parse(&String::from_utf8_lossy(&out.stdout)).expect("the JSON report");
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_i64).expect("an integer");
        let frames: Vec<(String, i64, i64)> = (report.get("functions").and_then(Json::as_arr))
            .expect("functions")
            .iter()
            .filter_map(|f| {
                let fr = f.get("frame").filter(|fr| **fr != Json::Null)?;
                let sym = f.get("symbol").and_then(Json::as_str).expect("a symbol");
                Some((ident(sym), int(fr, "bytes"), int(fr, "align")))
            })
            .collect();
        assert!(!frames.is_empty(), "{program}: no frame");
        let mut ir = std::fs::read_to_string(&ll).expect("the IR");
        for (i, (t, _, _)) in frames.iter().enumerate() {
            assert!(
                ir.contains(&format!("\n{t} = type ")),
                "{program}: no `{t}`"
            );
            _ = writeln!(
                ir,
                "define i64 @cost.size{i}() {{ ret i64 ptrtoint (ptr getelementptr ({t}, ptr null, i32 1) to i64) }}"
            );
            _ = writeln!(
                ir,
                "define i64 @cost.align{i}() {{ ret i64 ptrtoint (ptr getelementptr ({{ i8, {t} }}, ptr null, i32 0, i32 1) to i64) }}"
            );
        }
        let opt = native::optimise_llvm(&ir).expect("clang -O2");
        let folded = |f: &str| -> i64 {
            let at = opt
                .find(&format!("@{f}()"))
                .unwrap_or_else(|| panic!("no `{f}`"));
            let ret = opt[at..].find("ret i64 ").expect("a return") + at + "ret i64 ".len();
            let n = &opt[ret..][..opt[ret..].find('\n').expect("a line")];
            n.parse().unwrap_or_else(|_| panic!("`{f}` folds to `{n}`"))
        };
        for (i, (t, bytes, align)) in frames.iter().enumerate() {
            let got = (
                folded(&format!("cost.size{i}")),
                folded(&format!("cost.align{i}")),
            );
            assert_eq!(got, (*bytes, *align), "{program}: `{t}`");
        }
    }
}
