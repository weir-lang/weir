//! The protocol of one run: a machine started at its entry (`M::start`) or resumed from a
//! checkpoint (`Checkpoint::copy`, `M::resumed`), run to its end (`M::run`) with a hook before
//! each step, and finished into the path it took (`M::finish`); the public runs of one path
//! (`run`, `run_path`, `explain_path`). The search over paths and the checkpoints it keeps are
//! `explore.rs`'s; a checkpoint knows the machine, which never names it.

use super::*;
use crate::coins::CoinPath;

/// The answers a run is given for its first choices; later ones answer `false`.
#[derive(Clone, Copy)]
pub enum Forced<'a> {
    /// In the order the run makes its choices, whatever their index space: an exploration's
    /// prefix of a run it made.
    Made(&'a [bool]),
    /// A path as `weir explore` prints it, each index space answered by its own index.
    Path(&'a CoinPath),
}

/// The `Forced` answers a run keeps: its own copy of an exploration's prefix, so a checkpoint
/// of the run outlives the slice it was given.
#[derive(Clone)]
pub(super) enum Answers<'a> {
    Made(Vec<bool>),
    Path(&'a CoinPath),
}

impl<'a> Answers<'a> {
    fn of(forced: Forced<'a>) -> Self {
        match forced {
            Forced::Made(f) => Answers::Made(f.to_vec()),
            Forced::Path(p) => Answers::Path(p),
        }
    }

    /// What a copy of them allocates (`M::bytes`): the answers a path was given, as long as
    /// the answers made at most once it takes one.
    pub(super) fn bytes(&self) -> usize {
        match self {
            Answers::Made(f) => std::mem::size_of_val(&f[..]),
            Answers::Path(_) => 0,
        }
    }
}

/// How a run starts (`M::start`, `M::new`): its forced answers, the observers it reports to
/// (a step sink, an exploration's sleep sets, a walk), whether it explains its rare answers
/// (`explain_path`), records its choices' classes (`explore`'s sampling) or runs under the
/// compile-time root (`eval_const`).
pub(super) struct Setup<'a, 't> {
    pub(super) forced: Answers<'a>,
    #[allow(clippy::type_complexity)]
    pub(super) sink: Option<&'a mut dyn FnMut(&Step<'_>)>,
    pub(super) sleep: Option<&'t mut Vec<Continue>>,
    pub(super) walk: Option<&'a mut Walk>,
    pub(super) explain: bool,
    pub(super) classify: bool,
    pub(super) comptime: bool,
    /// Set by whoever waits on the run once it no longer wants the answer: an editor's next
    /// edit cancelling a `const`'s evaluation (`eval_const`). Polled every `POLL_FUEL` units.
    pub(super) cancel: Option<&'a std::sync::atomic::AtomicBool>,
}

impl<'a, 't> Setup<'a, 't> {
    /// A run given `forced`, observed by nothing, explaining and classifying nothing.
    pub(super) fn of(forced: Forced<'a>) -> Self {
        Setup::answers(Answers::of(forced))
    }

    /// [`Setup::of`] an exploration's prefix `forced`, which the run copies: its checkpoints
    /// outlive the slice.
    pub(super) fn made(forced: &[bool]) -> Self {
        Setup::answers(Answers::Made(forced.to_vec()))
    }

    fn answers(forced: Answers<'a>) -> Self {
        Setup {
            forced,
            sink: None,
            sleep: None,
            walk: None,
            explain: false,
            classify: false,
            comptime: false,
            cancel: None,
        }
    }
}

/// A run's whole state at the top of its driver loop (`M::drive`), between two steps: a clone
/// of the machine and the mode it goes on in. The interpreter is deterministic and keeps no
/// run state outside `M`, so a path whose forced answers start with the checkpoint's `made`
/// runs on from a clone of it exactly as it would from the start (`M::resumed`). The clone
/// shares the machine's chunked containers with it and with every copy of it (`M::share`).
pub(super) struct Checkpoint<'a, 'p, 't> {
    m: M<'a, 'p, 't>,
    mode: Mode<'p>,
}

// SAFETY: a checkpoint crosses explore's worker threads only inside a `Kept`'s mutex, which
// every clone and the drop of its copy go through (`Shelf`, `run_snapped`). What keeps `M` from
// being `Send` is not in one. Its `Outside` fields (a step sink, a walk, sleep sets, the
// classes of its choices) are `T::default()` in every clone, and a checkpoint is a clone. Its
// `prep`, the memo tables of the worker that took it (`RefCell`s), is never dereferenced through
// a checkpoint: a run resumed from one, on any thread, replaces it with its own worker's before
// its first step (`M::resumed`), and every worker's `Prepared` outlives the shelf
// (`explore_runs`). The rest is the run's own containers, its `Log`, whose counters are atomic,
// values whose shared payloads are atomically counted and immutable (the constant below), and
// the chunks of its chunked containers (`por::Chunks`), shared behind an `Arc` with the run it
// was taken from and every copy, on any thread: a chunk is written only once its own, copied
// first while shared, and an element is written only through `&mut` (a `Tracked`'s `fresh`, the
// one `Cell` inside an element, a slot table's, is set only by its `push` and removals).
unsafe impl Send for Checkpoint<'_, '_, '_> {}

// What `Checkpoint`'s `Send` relies on, checked when the crate compiles: a value, a frame and a
// mode share only what threads may share, and so does every element of a chunked container
// (`M::chunked`) but a slot table, whose wakers' `Tracked::fresh` is the one `Cell` the text
// above names. A constant, not a function: nothing runs, so there is nothing a mutant could
// change. A closure is `Shared`, which shows no count or address to read who holds it from: a
// checkpoint's clone changes the count (decision 11413).
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Value<'static>>();
    shared::<Mode<'static>>();
    shared::<super::Shared<super::Closure<'static>>>();
    shared::<crate::por::Log>();
    shared::<crate::por::ArenaSlot<super::object::Cell<'static>>>();
    shared::<crate::por::ArenaSlot<super::object::Obj<'static>>>();
    shared::<super::Inst<'static>>();
    shared::<super::mem::Region>();
    shared::<super::Cont<'static>>();
    shared::<std::collections::VecDeque<Value<'static>>>();
    shared::<super::Moves>();
    shared::<(super::object::AtomicVal, super::race::Clock)>();
    shared::<super::object::MutexCell>();
    shared::<super::sched::Sim<'static>>();
    shared::<super::sched::ParGroup>();
    shared::<super::desc::Desc>();
    shared::<super::files::FsNode>();
    shared::<super::mem::RawAlloc<'static>>();
    shared::<super::race::Shadow>();
    shared::<(super::Id, usize)>();
    shared::<super::slots::WakerSlot>();
    shared::<crate::por::IdMap<crate::por::Loc, usize>>();
};

impl<'a, 'p, 't> Checkpoint<'a, 'p, 't> {
    /// A checkpoint of run `m` before its next step from `mode`, sharing `m`'s chunked
    /// containers (`M::share`).
    pub(super) fn of(m: &mut M<'a, 'p, 't>, mode: &Mode<'p>) -> Self {
        m.share();
        Checkpoint {
            m: m.clone(),
            mode: mode.clone(),
        }
    }

    /// A copy of the checkpoint's machine and the mode it goes on in, for a path that resumes
    /// from it (`M::resumed`).
    pub(super) fn copy(&self) -> (M<'a, 'p, 't>, Mode<'p>) {
        (self.m.clone(), self.mode.clone())
    }

    /// A copy of the checkpoint's machine, as a resume from it makes one (`checkpoint_copies`,
    /// tests/copies.rs).
    pub(super) fn copy_machine(&self) -> M<'a, 'p, 't> {
        self.m.clone()
    }

    /// What dropping it frees now (`M::bytes` of its machine): what its copy of the machine
    /// allocated, and the chunks nothing else holds.
    pub(super) fn bytes(&mut self) -> usize {
        self.m.bytes()
    }
}

/// One run: a path, or a run a sleep set cut short (not a path).
pub(super) enum Ran {
    Path(RunResult),
    Pruned,
}

/// What one run gave (`M::finish`): the run, every answer made, the indices of those that are
/// pause points' (`M::paused`) and weak-memory choices' (`M::weakly`), of those that continue a
/// `choice(n)` chain (`M::chained`) and
/// of the `false` ones that take no child (`M::fixed`), the fuel spent, and, when asked, what
/// its rare answers did and each choice's class.
pub(super) struct PathRun {
    pub(super) ran: Ran,
    pub(super) made: Vec<bool>,
    pub(super) paused: Vec<usize>,
    pub(super) weakly: Vec<usize>,
    pub(super) chained: Vec<usize>,
    pub(super) fixed: Vec<usize>,
    pub(super) fuel: u64,
    pub(super) explained: Option<Explained>,
    /// Each choice's class, when the run recorded them (`Setup::classify`), else empty.
    pub(super) classes: Vec<u64>,
}

/// Runs `main` on its default path, where every `coin()` and every ghost choice of the
/// scheduler answers `false`. An unchecked index runs too: that is how the monitors are
/// exercised.
pub fn run(idx: &Index<'_>, limits: Limits) -> RunResult {
    run_path(idx, "main", limits, Forced::Made(&[]), None).0
}

/// Runs the function named `entry` (`main`, or a test of `weir test`, which W-Root shapes as
/// `main`, systems.md §13.1) with `forced` as the first choices, reporting every machine event
/// to `sink` in order when given one; returns the run and every choice made, in order. Tracing
/// only observes; its last step is the run's result: [`StepKind::Outcome`],
/// [`StepKind::Inconclusive`], [`StepKind::Violation`] or [`StepKind::IllFormed`].
pub fn run_path<'a>(
    idx: &'a Index<'_>,
    entry: &str,
    limits: Limits,
    forced: Forced<'a>,
    sink: Option<&'a mut dyn FnMut(&Step<'_>)>,
) -> (RunResult, Vec<bool>) {
    let prep = Prepared::new(idx, entry);
    let setup = Setup {
        sink,
        ..Setup::of(forced)
    };
    match run_with(idx, &prep, limits, setup) {
        PathRun {
            ran: Ran::Path(r),
            made,
            ..
        } => (r, made),
        PathRun {
            ran: Ran::Pruned, ..
        } => unreachable!("a run without sleep sets is never pruned"),
    }
}

/// [`run_path`] with no trace, also saying what each rare answer of the path did: each `true`
/// answer that deviates (`explore_on`), the draw that asked for it and the operation it touched,
/// in the program's frames (`weir run --explain-path`, and a failing `explore
/// --stop-on-failure`; decision 4311).
pub fn explain_path(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    forced: Forced<'_>,
) -> (RunResult, Explained) {
    let prep = Prepared::new(idx, entry);
    let setup = Setup {
        explain: true,
        ..Setup::of(forced)
    };
    match run_with(idx, &prep, limits, setup) {
        PathRun {
            ran: Ran::Path(r),
            explained,
            ..
        } => (r, explained.unwrap_or_default()),
        PathRun {
            ran: Ran::Pruned, ..
        } => unreachable!("a run without sleep sets is never pruned"),
    }
}

/// Runs `prep`'s entry once as `setup` says, from its start to its end, taking no checkpoint.
pub(super) fn run_with<'a, 'p, 't>(
    idx: &'a Index<'p>,
    prep: &'t Prepared<'p>,
    limits: Limits,
    setup: Setup<'a, 't>,
) -> PathRun {
    let (mut m, mode) = M::start(idx, prep, limits, setup);
    let r = mode.and_then(|mode| m.run(mode, |_, _| {}));
    m.finish(r, limits)
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A machine at the first step of `prep`'s entry, in region 0, as `setup` says; or why the
    /// run stops before it.
    pub(super) fn start(
        idx: &'a Index<'p>,
        prep: &'t Prepared<'p>,
        limits: Limits,
        setup: Setup<'a, 't>,
    ) -> (Self, R<Mode<'p>>) {
        let main = prep.entry;
        // With no `main` the run stops before its first step, at no expression.
        let span = main.map_or_else(Span::default, |f| f.body.span);
        let mut m = M::new(idx, prep, limits, setup, span);
        m.new_region(None);
        let made = m.make_statics();
        let mode = match main {
            Some(main) => made.and_then(|()| m.enter_main(main)),
            None => ill("the program has no `main`"),
        };
        (m, mode)
    }

    /// A copy of a checkpoint's run (`Checkpoint::copy`) goes on as the path whose answers are
    /// `forced`, with this thread's `prep`, recording its choices' classes from here when
    /// `classify`.
    pub(super) fn resumed(&mut self, prep: &'t Prepared<'p>, forced: &[bool], classify: bool) {
        self.prep = prep;
        *self.classes = classify.then(Vec::new);
        self.forced = Answers::Made(forced.to_vec());
    }

    /// Where the run is on its path: the answers it has made and the fuel it has left, as a
    /// checkpoint taken now would resume with them.
    pub(super) fn progress(&self) -> (usize, u64) {
        (self.made.len(), self.left.fuel)
    }

    /// Enters `main` under the root capabilities it names.
    fn enter_main(&mut self, main: &'p FnDecl) -> R<Mode<'p>> {
        if !main.tparams.is_empty() {
            return ill("`main` takes no type parameters");
        }
        let mut env: Env<'p> = None;
        for cp in &main.caps {
            let args = self.cap_param_args(cp, &None);
            let id = match prelude::root(&cp.effect, &args) {
                Some(r) => self.install_root(r, args, HEAP_REGION),
                None => self.install_model(cp)?,
            };
            env = bind(&env, &cp.name, Bind::Cap(id));
        }
        // `main`'s `_` is `heap` (W-Root), which `region-identity` reads off its scope.
        let scope = identity::Scope {
            ambient: Some(HEAP_REGION),
            home: None,
            params: Vec::new(),
            handled: Vec::new(),
            installed: None,
        };
        env = push(&env, Entry::Regions(Rc::new(scope)));
        let bound = self.fn_bound(main);
        Ok(self.enter_fn(
            &main.name,
            Vec::new(),
            None,
            &main.body,
            env,
            false,
            None,
            bound,
        ))
    }

    /// Runs the entry on from `mode` to its end, calling `at_step` before each step, sweeps the
    /// heap, then raises the run's frozen-referent hit (`frozen_report`), else its `noalias`
    /// hit (`na_report`): the rest of a run, from its first step or from a checkpoint's, whose
    /// copy of the machine may hold a hit noted before it.
    pub(super) fn run(
        &mut self,
        mode: Mode<'p>,
        at_step: impl FnMut(&mut Self, &Mode<'p>),
    ) -> R<Result<Value<'p>, Box<Unwind<'p>>>> {
        let r = self.finish_swept(mode, at_step);
        let r = self.frozen_report(r);
        self.na_report(r)
    }

    fn finish_swept(
        &mut self,
        mode: Mode<'p>,
        at_step: impl FnMut(&mut Self, &Mode<'p>),
    ) -> R<Result<Value<'p>, Box<Unwind<'p>>>> {
        let r = self.drive(mode, at_step)?;
        // The heap is never released, so a box in it that no frame exit saw (one inside a
        // `forget` value's fields) is caught here, at a normal outcome; `Halt` promises nothing.
        // `main`'s value is handed to the root, which owns what it owns, as for any value.
        let handed = match &r {
            Ok(v) => self.owned(vec![v.clone()], false).0,
            Err(_) => HashSet::new(),
        };
        self.sweep(HEAP_REGION, "the heap", &handed)?;
        if self.sink.is_some() {
            let blocks = self.unfreed(HEAP_REGION);
            if blocks > 0 {
                step!(self, StepKind::Unfreed { blocks });
            }
        }
        Ok(r)
    }

    /// The path the run took, ended in `r`, and its result.
    pub(super) fn finish(
        mut self,
        r: R<Result<Value<'p>, Box<Unwind<'p>>>>,
        limits: Limits,
    ) -> PathRun {
        let (prep, main) = (self.prep, self.prep.entry);
        self.end_transition();
        let trace = std::mem::take(&mut self.trace);
        let stdout = std::mem::take(&mut self.stdout);
        let made = std::mem::take(&mut self.made);
        let paused = std::mem::take(&mut self.paused);
        let weakly = std::mem::take(&mut self.weakly);
        let chained = std::mem::take(&mut self.chained);
        let fixed = std::mem::take(&mut self.fixed);
        let classes = self.classes.take().unwrap_or_default();
        let mut explained =
            (self.notes.take()).map(|n| Explained::of(n, &chained, &paused, &weakly));
        let fuel = limits.fuel - self.left.fuel;
        let result = match r {
            Err(Stop::Pruned) => {
                prep.keep(&mut self.k, &mut self.cells, &mut self.objs, &mut self.hb);
                return PathRun {
                    ran: Ran::Pruned,
                    made,
                    paused,
                    weakly,
                    chained,
                    fixed,
                    fuel,
                    explained,
                    classes,
                };
            }
            Ok(Ok(v)) => RunResult::Outcome {
                outcome: match self.exit_code_of(main, &v) {
                    Some(c) => Outcome::Exit(c),
                    None => Outcome::Value(self.show(&v)),
                },
                at: None,
                trace,
                stdout,
            },
            Ok(Err(u))
                if let InstKind::Root(r) = &self.insts[u.target].kind
                    && r.effect == RootEffect::Exit =>
            {
                let code = match &u.payload {
                    Payload::Raise(_, args) => match args.first() {
                        Some(Value::Fixed(IntTy::U8, c)) => u8::try_from(*c).ok(),
                        _ => None,
                    },
                    _ => None,
                };
                match code {
                    Some(c) => RunResult::Outcome {
                        outcome: Outcome::Exit(c),
                        at: None,
                        trace,
                        stdout,
                    },
                    None => RunResult::IllFormed(IllFormed {
                        what: "`exit` takes a `u8`".into(),
                        span: Some(self.span),
                        trace,
                        stdout,
                    }),
                }
            }
            Ok(Err(u)) if matches!(self.insts[u.target].kind, InstKind::Root(_)) => {
                let reason = match &u.payload {
                    Payload::Raise(_, args) => match args.first() {
                        Some(Value::Str(s)) => s.to_string(),
                        _ => u.name().to_string(),
                    },
                    _ => u.name().to_string(),
                };
                RunResult::Outcome {
                    outcome: Outcome::Unwind(reason),
                    at: None,
                    trace,
                    stdout,
                }
            }
            Ok(Err(u)) => RunResult::Violation(Violation {
                monitor: Monitor::Ambient,
                owes: Obligation::Checker,
                detail: format!(
                    "abort `{}` reached the root with no active handler",
                    u.name()
                ),
                trace,
                stdout,
                span: self.span,
            }),
            Err(Stop::Halt(r)) => RunResult::Outcome {
                outcome: Outcome::Halt(r),
                at: None,
                trace,
                stdout,
            },
            Err(Stop::Fatal(fatal)) => RunResult::Outcome {
                outcome: Outcome::Halt(fatal.0),
                at: Some(fatal.1),
                trace,
                stdout,
            },
            Err(Stop::Violation(monitor, owes, detail)) => RunResult::Violation(Violation {
                monitor,
                owes,
                detail,
                trace,
                stdout,
                span: self.span,
            }),
            Err(Stop::Limit(limit)) => RunResult::Inconclusive {
                limit,
                fuel: limits.fuel,
                trace,
                stdout,
            },
            Err(Stop::IllFormed(what) | Stop::Foreign(what)) => RunResult::IllFormed(IllFormed {
                what,
                span: main.map(|_| self.span),
                trace,
                stdout,
            }),
        };
        step!(
            self,
            match &result {
                RunResult::Outcome { outcome, .. } => StepKind::Outcome(outcome),
                RunResult::Violation(Violation {
                    monitor, detail, ..
                }) => StepKind::Violation {
                    monitor: *monitor,
                    detail,
                },
                RunResult::Inconclusive { limit, .. } => StepKind::Inconclusive(*limit),
                RunResult::IllFormed(IllFormed { what, .. }) => StepKind::IllFormed(what),
            }
        );
        prep.keep(&mut self.k, &mut self.cells, &mut self.objs, &mut self.hb);
        if let Some(e) = &mut explained {
            e.settle(&result);
        }
        PathRun {
            classes,
            ran: Ran::Path(result),
            made,
            paused,
            weakly,
            chained,
            fixed,
            fuel,
            explained,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A `noalias` activation ends with its call (`na_end_cell`): `main` writes `n` after `g`
    /// returned, which a live activation of `g` would count as another route beside `g`'s
    /// write through `a`. Here, not in the corpus or tests/cli: the mutation driver runs this
    /// target before those, its tests one at a time in name order, stopping at the first that
    /// fails, and `a_loop_reuses_the_slots_of_what_it_ended`, whose 20 000 activations would
    /// never end, runs past its timeout (decision 7977).
    #[test]
    fn a_call_ends_its_noalias_activation() {
        let src = "fn g(a: &mut Int) -> Int { *a = 1; *a }
fn main() -> Int { let n = 0; let v = g(&mut n); n = 5; v +% n }
";
        let an = crate::Analysis::new("ends.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared::new(&idx, "main");
        let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
        let Ran::Path(RunResult::Outcome { outcome, .. }) = run.ran else {
            panic!("the run ends in an outcome");
        };
        assert_eq!(outcome, Outcome::Value("6".into()));
    }

    /// Whose obligation a `noalias` hit is (core.md §8.24 *Whose obligation*, decision 10820):
    /// the user's `unsafe` code's when a route of it went through a raw-pointer built-in the
    /// user's own file called (`alias::UNSAFE`), the parameter's argument or the other route's
    /// conflicting accesses, and the checker's when every route is safe code's or std's, though
    /// the program has `unsafe` blocks. The fuzzers excuse the first in a program with an
    /// `unsafe` block (`owes_user_unsafe`): each accepted program below was reported as a
    /// checker hole before (decision 10615).
    #[test]
    fn a_hit_through_own_raw_routes_is_the_unsafe_codes() {
        let owes = |src: &str, checked: bool| {
            let an = crate::Analysis::new("owes.w", src);
            let idx = match checked {
                true => an.accepted().expect("the program is accepted"),
                false => an.unchecked_index().expect("the program parses"),
            };
            let prep = Prepared::new(&idx, "main");
            let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
            let Ran::Path(RunResult::Violation(v)) = run.ran else {
                panic!("the run ends in a violation");
            };
            assert_eq!(v.monitor, Monitor::Noalias);
            v.owes
        };
        let ptr_mut = include_str!("../../tests/corpus/reject/R-noalias-unsafe-ptr-mut.w");
        let write_view =
            include_str!("../../tests/corpus/reject/R-noalias-unsafe-ptr-write-view.w");
        let cases = [
            (ptr_mut, Obligation::Unsafe),
            (write_view, Obligation::Unsafe),
            (
                include_str!("../../tests/corpus/reject/R-noalias-raw-slot.w"),
                Obligation::Checker,
            ),
            (
                include_str!("../../tests/corpus/reject/R-noalias-safe-beside-unsafe.w"),
                Obligation::Checker,
            ),
        ];
        for (i, (src, want)) in cases.into_iter().enumerate() {
            assert_eq!(owes(src, false), want, "case {i}");
        }
        // Accepted: the two `R-noalias-unsafe-*` cases with their unrelated `let` deleted, the
        // first with its borrows made from a pointer the user's own view gave (marked twice), and
        // an element of an array's view written through an `&mut` the user's `ptr_mut` made
        // beside one std's `index_mut` made, or through std's beside the user's `ptr_write` or
        // `ptr_read`.
        let view = "use std::slice::{index_mut as elem_mut};
fn set(x: &mut Int) -> Unit { *x = 2 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
fn w(a: &mut Int, y: Ptr[_] Int) -> Int { *a = 1; unsafe { ptr_write(y, 2) }; *a }
fn r(a: &mut Int, y: Ptr[_] Int) -> Int { *a = 1; unsafe { ptr_read(y) } }
fn main() -> Int {
    let x = [0];
    let p = slice_ptr(array_view_mut(&mut x));
";
        let mine = "    let a = unsafe { ptr_mut(p) };
    g(a, || -> Unit { set(elem_mut<Int>(array_view_mut(&mut x), 0usize)) })
}
";
        let theirs =
            |f: &str| format!("    {f}(elem_mut<Int>(array_view_mut(&mut x), 0usize), p)\n}}\n");
        let accepted = [
            ptr_mut.replace("    let bad: Bool = 1;\n", ""),
            ptr_mut
                .replace("    let bad: Bool = 1;\n", "")
                .replace("ptr_mut(q)", "ptr_mut(slice_ptr(ptr_slice_mut(q, 1usize)))"),
            write_view.replace("    let bad: Bool = 1;\n", ""),
            format!("{view}{mine}"),
            format!("{view}{}", theirs("w")),
            format!("{view}{}", theirs("r")),
        ];
        for (i, src) in accepted.iter().enumerate() {
            assert_eq!(owes(src, true), Obligation::Unsafe, "accepted program {i}");
        }
    }

    /// A box a live raw allocation's slots still own when the run ends is the `unsafe` code's
    /// obligation (decision 65): `Buf` taken apart inside `unsafe`, its storage left with two
    /// boxes, is accepted. Taken apart outside `unsafe` it is W-Move (R-take-apart-raw-glue), and
    /// a box no raw slot holds stays the checker's.
    #[test]
    fn a_box_left_in_raw_storage_is_the_unsafe_codes() {
        let owes = |src: &str, checked: bool| {
            let an = crate::Analysis::new("owes.w", src);
            let idx = match checked {
                true => an.accepted().expect("the program is accepted"),
                false => an.unchecked_index().expect("the program parses"),
            };
            let prep = Prepared::new(&idx, "main");
            let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
            let Ran::Path(RunResult::Violation(v)) = run.ran else {
                panic!("the run ends in a violation");
            };
            assert_eq!(v.monitor, Monitor::ExplicitDrop);
            v.owes
        };
        let apart = "    match v { Buf(d, l, c) => () };\n";
        let src = include_str!("../../tests/corpus/reject/R-take-apart-raw-glue.w");
        let inside = src.replace(apart, "    unsafe { match v { Buf(d, l, c) => () } };\n");
        assert_eq!(owes(&inside, true), Obligation::Unsafe);
        let lost = "struct P: forget { x: Int }\nfn main[a: Alloc]() -> Int { let b = new[a] P { x: 1 }; 0 }\n";
        assert_eq!(owes(lost, false), Obligation::Checker);
    }

    /// A frozen-referent hit on storage safe code reaches is the checker's obligation, not the
    /// `unsafe` code's (decision 65): through a view of an array (a raw view over the array's
    /// elements, `frozen`) as through a box's field. The generated-program judge excuses only an
    /// `Unsafe` hit, so one of these misattributed would hide a soundness bug.
    #[test]
    fn a_frozen_hit_on_safe_storage_is_the_checkers() {
        let cases = [
            include_str!("../../tests/corpus/reject/R-frozen-view-read-after-write.w"),
            include_str!("../../tests/corpus/reject/R-frozen-box-field-written.w"),
        ];
        for (i, src) in cases.into_iter().enumerate() {
            let an = crate::Analysis::new("owes.w", src);
            let idx = an.unchecked_index().expect("the program parses");
            let prep = Prepared::new(&idx, "main");
            let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
            let Ran::Path(RunResult::Violation(v)) = run.ran else {
                panic!("case {i}: the run ends in a violation");
            };
            assert_eq!(v.monitor, Monitor::FrozenReferent, "case {i}");
            assert_eq!(v.owes, Obligation::Checker, "case {i}");
        }
    }

    /// A run holds as many cells and objects as it ever has live at once, not one per local or
    /// copy it made (`Arena`): a loop of 20 000 iterations, each binding its counter, copying two
    /// arrays and a struct and calling a function that borrows one, ends with a handful of slots
    /// (before slots were reused it held one cell per binding and one object per copy, so this
    /// loop alone held 100 000 objects).
    #[test]
    fn a_loop_reuses_the_slots_of_what_it_ended() {
        let src = "struct P: forget copy { x: Int, y: Int }
fn bump(a: &mut Array[4] Int) -> Unit { let old = array_replace(a, 0usize, 1); }
fn main() -> Int {
    let m = [1, 2, 3, 4];
    let t = [0, 0, 0, 0];
    let p = P { x: 1, y: 2 };
    for i in 0usize..20000usize {
        t = m;
        m = t;
        let q = p;
        p = q;
        bump(&mut m);
    };
    array_get(&m, 0usize) +% p.y
}
";
        let an = crate::Analysis::new("loop.w", src);
        let idx = an.accepted().expect("the loop is accepted");
        let prep = Prepared::new(&idx, "main");
        let (mut m, mode) = M::start(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
        let r = mode.and_then(|mode| m.run(mode, |_, _| {}));
        let (cells, objs) = (m.cells.slots(), m.objs.slots());
        let run = m.finish(r, Limits::DEFAULT);
        let Ran::Path(RunResult::Outcome { outcome, .. }) = run.ran else {
            panic!("the loop ends in an outcome");
        };
        assert_eq!(outcome, Outcome::Value("3".into()));
        assert!((1..=16).contains(&cells), "{cells} cells");
        assert!((1..=16).contains(&objs), "{objs} objects");
    }

    /// A finished run leaves its frame stack and its cell and object arenas, emptied with their
    /// capacity, to the next run of its `Prepared` (`Prepared::keep`, `reuse`), so an
    /// exploration's later runs allocate none of them again; the next run takes them.
    #[test]
    fn a_finished_run_leaves_its_containers_to_the_next() {
        let src = "struct P: forget copy { x: Int, y: Int }
fn f(p: P) -> Int { p.x +% p.y }
fn main() -> Int { let p = P { x: 1, y: 2 }; f(p) }
";
        let an = crate::Analysis::new("keep.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared::new(&idx, "main");
        for i in 0..2 {
            let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
            let Ran::Path(RunResult::Outcome { outcome, .. }) = run.ran else {
                panic!("run {i} ends in an outcome");
            };
            assert_eq!(outcome, Outcome::Value("3".into()));
            let spare = prep.spare.take();
            let held = (spare.k.frames.capacity(), spare.cells.capacity());
            assert!(held.0 > 0 && held.1 > 0, "run {i} left {held:?}");
            assert!(spare.objs.capacity() > 0, "run {i} left no object slots");
            prep.spare.set(spare);
        }
    }

    /// A root panic in a library clause whose handler a library `with` installed is reported
    /// past that `with` (decision 4441, `M::trap_site`): the walk passes over the performer's
    /// frames, user ones and other `with`s among them, down to that `with`'s body, then on to
    /// the user's call of the library function. The embedded std has no clause that traps, so
    /// `run` is moved into a file marked library here; no corpus case or `weir run` reaches the
    /// walk (the round gate's mutants-diff, 2026-11-08: the clause arm and the `with` guard).
    #[test]
    fn a_trap_in_a_library_clause_names_the_user_call_past_its_library_with() {
        use crate::syntax::{FileId, SpansMut};
        let src = "effect Q { tail op q() -> Int; }
handler QH for Q { tail q() { 0 } }
fn run[f: Fatal]() -> Int { with p = PanicIsFatal[f] { mid[p]() } }
fn mid[p: Panic]() -> Int { inner[p]() }
fn inner[p: Panic]() -> Int { with q = QH { p.panic(\"x\") } }
fn main[f: Fatal]() -> Int { run[f]() }
";
        let lib = FileId::User(9);
        let mut prog = crate::Analysis::new("trap.w", src)
            .into_program()
            .expect("parses");
        let run = prog.fns.iter_mut().find(|f| f.name == "run").expect("run");
        run.spans_mut(&mut |s| s.file = lib);
        prog.std_files.push(lib);
        let idx = Index::new(&prog);
        let prep = Prepared::new(&idx, "main");
        let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
        let Ran::Path(RunResult::Outcome { outcome, at, .. }) = run.ran else {
            panic!("the run ends in an outcome");
        };
        assert_eq!(outcome, Outcome::Halt("x".into()));
        let at = at.expect("a root panic's site");
        // A span's offsets count from its item's start.
        let main = prog.fns.iter().find(|f| f.name == "main").expect("main");
        let call = src.find("run[f]()").expect("the call") - src.find("fn main").expect("main");
        assert_eq!(
            (at.file, at.item, at.lo as usize),
            (FileId::USER, main.span.item, call)
        );
    }

    /// The fastest of three runs of `std::slice::sort_by` over a view of `n` records with
    /// LCG keys, checked sorted.
    fn view_sort_time(n: usize) -> std::time::Duration {
        let opts = crate::surface::LoadOptions::default();
        let src = format!(
            "use std::buf::{{Buf}};
use std::slice;
struct Rec: copy {{ key: Int, at: Int }}
fn main() -> Int with Alloc, Panic {{
    let v: Buf<Rec> = Buf::new();
    let x = 12345;
    for i in 0..{n} {{
        x = (x * 1103515245 + 12345) % 2147483648;
        v.push(Rec {{ key: x / 16 % 1000000, at: i }});
    }};
    slice::sort_by(&mut v[..], |a: &Rec, b: &Rec| a.key < b.key);
    let bad = 0;
    for i in 1..v.len() {{
        if v[i].key < v[i - 1].key {{ bad += 1 }}
    }};
    destroy v;
    bad
}}
"
        );
        let an = crate::Analysis::load("sort.weir", &src, &crate::surface::NoFiles, opts);
        let idx = an.accepted().expect("the sort is accepted");
        let limits = Limits {
            fuel: 100_000_000,
            ..Limits::DEFAULT
        };
        (0..3)
            .map(|_| {
                let prep = Prepared::new(&idx, "main");
                let at = std::time::Instant::now();
                let run = run_with(&idx, &prep, limits, Setup::of(Forced::Made(&[])));
                let took = at.elapsed();
                let Ran::Path(RunResult::Outcome { outcome, .. }) = run.ran else {
                    panic!("the sort of {n} ends in an outcome");
                };
                assert_eq!(outcome, Outcome::Value("0".into()), "the sort of {n}");
                took
            })
            .min()
            .expect("three runs")
    }

    /// A call handing on a view costs the `noalias` monitor no work per slot of the view
    /// (`alias::Stretch`, `alias::Cover`): sorting through `&mut v[..]`, which calls
    /// `get_ref`, the comparison and `rotate_range` per step with the view live, stays
    /// O(n log² n) in interpreted time. `weir run` of this program on a gate build took 0.12 s
    /// for 128 records and 0.47 s for 1,024 (0.07 s of each is the start); with a footprint of
    /// a location per slot, each call O(n), it took 0.26 s and 33.3 s, and `weir test
    /// tests/std/buf_sort.weir` 204 s where it takes 2.7 s (decision 10586). Fuel cannot tell
    /// them apart: it counts steps, and the monitor's work is inside them.
    #[test]
    fn a_sort_through_a_view_costs_no_work_per_slot_of_the_view() {
        let small = view_sort_time(128);
        let large = view_sort_time(1024);
        let ratio = large.as_secs_f64() / small.as_secs_f64();
        assert!(
            ratio < 45.0,
            "sorting 1024 records took {large:?}, {ratio:.1} times the {small:?} of 128"
        );
    }
}
