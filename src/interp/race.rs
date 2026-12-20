//! The data-race monitor (decision 134): a vector clock per strand and the shadow of each plain
//! location, recorded from the first fork on; a task of a `cross` handler runs on a strand of its
//! own (decision 2550), after the worker code that resumes it and before the code after that
//! `resume`, but never after another task of its table through a worker (decision 2640), and on
//! a new strand of it when its resumer does not know all its strand did (decision 2680).

use std::sync::Arc as Rc;

use super::*;
use crate::por::{Chunked, Chunks, Key, Layered, Loc, Log, Owns, Total, Touch, Tracked, heap};

/// A vector clock, indexed by strand.
pub(super) type Clock = Vec<u64>;

pub(super) fn clock_join(into: &mut Clock, from: &Clock) {
    if into.len() < from.len() {
        into.resize(from.len(), 0);
    }
    for (a, b) in into.iter_mut().zip(from) {
        *a = (*a).max(*b);
    }
}

/// What a plain access does to its location.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Acc {
    Read,
    Write,
}

/// The last write and the reads since, as epochs `(strand, time)`.
#[derive(Clone, Default)]
pub(super) struct Shadow {
    write: Option<(usize, u64)>,
    reads: Reads,
    /// The representation `Reads` replaced, updated beside it: every access asserts that the
    /// two decide alike and hold the same write and reads (docs/agent/rules.md 11).
    #[cfg(debug_assertions)]
    reference: reference::Shadow,
}

/// The reads since a shadow's last write, in the order a race report reads them, the strand
/// that read last at the end: none or one held inline, as all but 0.03 to 0.2 percent of
/// shadows hold (FastTrack's read epoch: Flanagan and Freund, PLDI 2009), in a vector once a
/// second strand reads with no write between (docs/research/explore-checkpoints.md §11).
#[derive(Clone, Default)]
enum Reads {
    #[default]
    None,
    One((usize, u64)),
    Many(Vec<(usize, u64)>),
}

impl Reads {
    fn as_slice(&self) -> &[(usize, u64)] {
        match self {
            Reads::None => &[],
            Reads::One(r) => std::slice::from_ref(r),
            Reads::Many(v) => v,
        }
    }

    /// A read by strand `me` at `now`: it replaces `me`'s earlier read and goes last.
    fn read(&mut self, me: usize, now: u64) {
        match self {
            Reads::None => *self = Reads::One((me, now)),
            Reads::One(r) if r.0 == me => *r = (me, now),
            Reads::One(r) => *self = Reads::Many(vec![*r, (me, now)]),
            Reads::Many(v) => {
                v.retain(|r| r.0 != me);
                v.push((me, now));
            }
        }
    }
}

/// The shadow as it was before `Reads`, its reads a vector, kept to check `Reads` against in
/// every build with debug assertions (the suites' `gate` profile).
#[cfg(debug_assertions)]
mod reference {
    use super::Acc;

    #[derive(Clone, Default)]
    pub(super) struct Shadow {
        pub(super) write: Option<(usize, u64)>,
        pub(super) reads: Vec<(usize, u64)>,
    }

    impl Shadow {
        /// An access `acc` by strand `me` at `now`, as `Hb::access` made it: the earlier
        /// access it races with, else the shadow updated.
        pub(super) fn access(
            &mut self,
            me: usize,
            now: u64,
            acc: Acc,
            ordered: impl Fn((usize, u64)) -> bool,
        ) -> Option<(usize, &'static str)> {
            let earlier_write = self.write.filter(|&w| w.0 != me && !ordered(w));
            let conflict = match (earlier_write, acc) {
                (Some(w), _) => Some((w.0, "write")),
                (None, Acc::Write) => (self.reads.iter().copied())
                    .find(|&r| r.0 != me && !ordered(r))
                    .map(|r| (r.0, "read")),
                (None, Acc::Read) => None,
            };
            if conflict.is_some() {
                return conflict;
            }
            match acc {
                Acc::Write => {
                    self.write = Some((me, now));
                    self.reads.clear();
                }
                Acc::Read => {
                    self.reads.retain(|r| r.0 != me);
                    self.reads.push((me, now));
                }
            }
            None
        }
    }
}

/// Where code runs: the strand its accesses are recorded on, and the worker strand, the strand
/// of the code that runs it. They differ only while a task of a `cross` handler runs (`resume`
/// of a continuation its table handed out), on its own strand, for the worker on `worker`, which
/// is what a frame that hands back to a worker compares (`M::here`, `M::go_back`, decision 577).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Run {
    pub(super) strand: usize,
    pub(super) worker: usize,
}

impl Run {
    /// Code on strand `s` that no task runs: its own worker.
    pub(super) fn own(s: usize) -> Self {
        Run {
            strand: s,
            worker: s,
        }
    }

    /// The task strand it runs on, if a task runs.
    pub(super) fn task(self) -> Option<usize> {
        (self.strand != self.worker).then_some(self.strand)
    }
}

/// Whose code runs on a strand, for what it may hand a task of a `cross` handler's table.
#[derive(Clone, Default)]
struct Strand {
    /// The task whose code it runs: the table and the task's own strand, for that strand, every
    /// strand forked while one it owns runs, and every strand its continuations take up after
    /// it (`take_up`).
    owner: Option<(Id, usize)>,
    /// The tables it took a task of theirs from (`slot_next`, `slot_take_parked`), it or the
    /// strand it was forked from: it runs as their worker.
    works: Vec<Id>,
}

/// What a strand's fences order (C++ [atomics.fences]): `released`, its clock at its last
/// release fence, which each later atomic write of it that does not release puts into the cell;
/// `heard`, what the cells its atomic reads that do not acquire read had been released, which
/// its next acquire fence acquires.
#[derive(Clone, Default)]
struct Fenced {
    released: Clock,
    heard: Clock,
}

/// Happens-before state: one clock per strand (a sequential thread of execution: `main`, a `par`
/// branch, a device op, a task of a `cross` handler), and the shadow
/// of each plain location. Accesses are recorded only after the first fork or task strand;
/// earlier ones happen before everything.
#[derive(Clone)]
pub(super) struct Hb {
    on: bool,
    clocks: Tracked<Clock>,
    /// By strand, whose code runs on it (`Strand`). Set when the strand starts, and its `works`
    /// only by code running on it; read only for the running strand or one its clock has heard
    /// of, whose start, a write of `clocks` the sleep sets record, came first.
    strands: Vec<Strand>,
    /// Where the running code runs.
    cur: Run,
    /// By location, the index of its shadow in `shadows`: one resource each for the sleep sets,
    /// written by every access (`M::access`). Its entries are plain data, and a copy shares
    /// all but those added since the last fold (`Layered`).
    index: Layered<Loc, usize>,
    /// The shadows, in the order their locations were first accessed: chunks a checkpoint
    /// shares (`share`), so a run's new locations fill chunks of its own.
    shadows: Chunks<Shadow>,
    /// By strand, what its fences order (`Fenced`); only code running on it touches its entry.
    fences: Total<Fenced>,
    /// The footprint of the running transition (decision 403), the machine's (`M::log`).
    log: Rc<Log>,
}

impl Hb {
    /// `main`'s strand alone, recording nothing yet, its shadows indexed in the empty `index`
    /// and kept in the empty `shadows`.
    pub(super) fn new(log: &Rc<Log>, index: IdMap<Loc, usize>, shadows: Vec<Shadow>) -> Self {
        Hb {
            on: false,
            clocks: Tracked::new(Field::Clocks, log, vec![vec![1]]),
            strands: vec![Strand::default()],
            cur: Run::own(0),
            index: Layered::new(index),
            shadows: shadows.into(),
            fences: Total::new(Field::Fences, log),
            log: log.clone(),
        }
    }

    /// The shadow index and the shadows, emptied, for the next run to reuse.
    pub(super) fn take_shadows(&mut self) -> (IdMap<Loc, usize>, Vec<Shadow>) {
        (self.index.take(), self.shadows.take())
    }
}

impl Owns for Shadow {
    /// Its reads' vector, and its reference's under debug assertions.
    fn owned(&self) -> usize {
        #[cfg(debug_assertions)]
        let reference = heap(&self.reference.reads);
        #[cfg(not(debug_assertions))]
        let reference = 0;
        reference
            + match &self.reads {
                Reads::Many(v) => heap(v),
                Reads::None | Reads::One(_) => 0,
            }
    }
}

impl Chunked for Hb {
    /// Shares the strands' clocks, the shadow index and the shadows with a copy made next.
    fn share(&mut self) {
        self.clocks.share();
        self.index.share();
        self.shadows.share(Shadow::owned);
    }

    fn cost(&self) -> usize {
        self.clocks.cost() + self.shadows.cost(Shadow::owned)
    }

    /// Its containers' (`Chunks::kept_bytes`, `Layered::kept_bytes`) and the strands.
    fn kept(&self) -> usize {
        use std::mem::size_of_val;
        let shadows = self.shadows.kept_bytes(Shadow::owned);
        let index = self.index.kept_bytes();
        self.clocks.kept() + shadows + index + size_of_val(&self.strands[..])
    }
}

impl Hb {
    /// Whether accesses are recorded: none are before the first fork.
    pub(super) fn recording(&self) -> bool {
        self.log.touch(Key::Recording, Touch::Read);
        self.on
    }

    pub(super) fn now(&self) -> Clock {
        self.clocks[self.cur.strand].clone()
    }
    /// Strand `s`'s clock.
    pub(super) fn clock(&self, s: usize) -> Clock {
        self.clocks[s].clone()
    }
    /// The running strand and its own time: the epoch of what it does now, which a strand
    /// knows once its clock reaches it (`knows`).
    pub(super) fn epoch(&self) -> (usize, u64) {
        let c = self.cur.strand;
        (c, self.clocks[c][c])
    }
    /// Whether what strand `s` did at its time `t` happens before the running code.
    pub(super) fn knows(&self, s: usize, t: u64) -> bool {
        self.clocks[self.cur.strand].get(s).is_some_and(|&n| n >= t)
    }
    /// Whether acquiring `a` and acquiring `b` leave the running strand's clock alike: past
    /// what it knows, each carries what the other does. So does a read that does not acquire
    /// either, which its strand's next acquire fence acquires with a clock no smaller.
    pub(super) fn acquires_alike(&self, a: &Clock, b: &Clock) -> bool {
        let c = &self.clocks[self.cur.strand];
        let at = |l: &Clock, k: usize| l.get(k).copied().unwrap_or(0);
        (0..a.len().max(b.len())).all(|k| at(a, k).max(at(c, k)) == at(b, k).max(at(c, k)))
    }
    /// An atomic write with ordering `ord` into `l`, the clock its store carries: a release
    /// (`release`) for one that releases, else what the strand's last release fence knew.
    pub(super) fn atomic_write(&mut self, ord: AtomicOrd, l: &mut Clock) {
        if ord.releases() {
            self.release(l);
        } else if let Some(f) = self.fences.read(self.cur.strand) {
            clock_join(l, &f.released);
        }
    }
    /// A release into `l`: `l` learns everything this strand did so far.
    pub(super) fn release(&mut self, l: &mut Clock) {
        let c = self.cur.strand;
        clock_join(l, &self.clocks[c]);
        self.clocks[c][c] += 1;
    }
    pub(super) fn released(&mut self) -> Clock {
        let mut l = Vec::new();
        self.release(&mut l);
        l
    }
    pub(super) fn acquire(&mut self, l: &Clock) {
        let c = self.cur.strand;
        clock_join(&mut self.clocks[c], l);
    }
    /// An atomic read that does not acquire, of a cell whose clock is `l`: the strand's next
    /// acquire fence acquires it.
    pub(super) fn read_unacquired(&mut self, l: &Clock) {
        if !l.is_empty() {
            clock_join(&mut self.fences.get_mut(self.cur.strand).heard, l);
        }
    }
    /// `fence(ord)`: an acquiring one acquires what the strand's atomic reads heard, a releasing
    /// one keeps the strand's clock for its later atomic writes and then moves on, as `release`
    /// does. `SeqCst` is `AcqRel` here: its total order makes no happens-before edge, and what
    /// it orders among the cells' stores is `weak::AtomicCell::sc_fence`'s.
    pub(super) fn fence(&mut self, ord: AtomicOrd) {
        let c = self.cur.strand;
        if ord.acquires() {
            let heard = std::mem::take(&mut self.fences.get_mut(c).heard);
            self.acquire(&heard);
        }
        if ord.releases() {
            let now = self.now();
            self.fences.get_mut(c).released = now;
            self.clocks[c][c] += 1;
        }
    }
    /// A new strand starting from clock `from`, its own entry 1, whose code `strand` says from
    /// its id; the machine pays for it (`M::fork`). Accesses are recorded from now on.
    fn start(&mut self, from: Clock, strand: impl FnOnce(usize) -> Strand) -> usize {
        if !self.on {
            self.log.touch(Key::Recording, Touch::Write);
            self.on = true;
        }
        let n = self.clocks.len();
        let mut child = from;
        child.resize(n + 1, 0);
        child[n] = 1;
        self.clocks.push(child);
        self.strands.push(strand(n));
        n
    }
    /// A new strand starting from the current one's clock, running the code it runs.
    pub(super) fn fork(&mut self) -> usize {
        let strand = self.strands[self.cur.strand].clone();
        let n = self.start(self.now(), |_| strand);
        let c = self.cur.strand;
        self.clocks[c][c] += 1;
        n
    }
    fn join(&mut self, from: usize) {
        let f = self.clocks[from].clone();
        self.acquire(&f);
    }
    /// The running strand took a task of table `t` from it: it runs as `t`'s worker.
    pub(super) fn works_for(&mut self, t: Id) {
        let works = &mut self.strands[self.cur.strand].works;
        if !works.contains(&t) {
            works.push(t);
        }
    }
    /// A release into `l` for the task running on strand `keep` of table `t` (`None`: a
    /// continuation not yet a task): `l` learns everything this strand did so far, and what it
    /// knows of `t`'s other tasks only when it is not `t`'s worker. A worker (`finally`, an
    /// executor's own code) knows what the tasks it ran did and what it learned taking them from
    /// the table, but resuming or readying a task hands that on to none of the others: two tasks
    /// one worker runs are ordered only through their table, as on two workers (R-Spawn and
    /// R-Migrate check them so), and each after the worker's own code that readies or resumes
    /// it.
    pub(super) fn release_to_task(&mut self, l: &mut Clock, t: Id, keep: Option<usize>) {
        let c = self.cur.strand;
        let strands = &self.strands;
        let mask = strands[c].works.contains(&t);
        let keep = keep.and_then(|k| strands[k].owner).map(|(_, o)| o);
        let theirs =
            |j: usize| matches!(strands[j].owner, Some((u, o)) if u == t && Some(o) != keep);
        let clock = &self.clocks[c];
        if l.len() < clock.len() {
            l.resize(clock.len(), 0);
        }
        for (j, (a, &b)) in l.iter_mut().zip(clock).enumerate() {
            if !(mask && b > 0 && theirs(j)) {
                *a = (*a).max(b);
            }
        }
        self.clocks[c][c] += 1;
    }

    /// Where the running code runs.
    pub(super) fn here(&self) -> Run {
        self.cur
    }

    /// The scheduler loads a simulated thread it parked at `at` (`here` when it parked): its
    /// code runs there again.
    pub(super) fn load(&mut self, at: Run) {
        self.cur = at;
    }

    /// Code goes back to `parent`, the run it left, knowing nothing more of where it went: a
    /// `par`'s parent after an abort left its branch 0 (`K::ParJoin`).
    pub(super) fn rejoin(&mut self, parent: Run) {
        self.cur = parent;
    }

    /// A `par` runs its branch 0 on its parent's simulated thread, on the new strand `first`.
    pub(super) fn par_start(&mut self, first: usize) {
        self.cur = Run::own(first);
    }

    /// A device op completes on the strand that submitted it, `strand`; returns where the code
    /// it interrupts runs.
    pub(super) fn op_enter(&mut self, strand: usize) -> Run {
        std::mem::replace(&mut self.cur, Run::own(strand))
    }

    /// The completion `op_enter` began is done: what its strand released, and the code it
    /// interrupted runs at `back` again.
    pub(super) fn op_leave(&mut self, back: Run) -> Clock {
        let l = self.released();
        self.cur = back;
        l
    }

    /// The continuation `resume` took up or started a strand for runs on `strand`, for the
    /// resumer's worker (`M::enter_cont`, once a started strand is paid).
    pub(super) fn enter(&mut self, strand: usize) {
        self.cur.strand = strand;
    }

    /// A `par` whose branches ran on `strands` joins them: its parent goes on at `parent`,
    /// after everything they did.
    pub(super) fn par_end(&mut self, parent: Run, strands: &[usize]) {
        self.cur = parent;
        for &s in strands {
            self.join(s);
        }
    }

    /// A continuation is captured: the clock its capture releases, and the task strand it was
    /// captured on, if a task runs.
    pub(super) fn capture(&mut self) -> (Clock, Option<usize>) {
        (self.released(), self.cur.task())
    }

    /// A task's strand, starting from clock `from` (what its task knows so far), owned by that
    /// task of table `t`; the machine pays for it as for a fork (`M::task_strand`).
    pub(super) fn task_strand(&mut self, from: Clock, t: Id) -> usize {
        let task = |s| Strand {
            owner: Some((t, s)),
            works: Vec::new(),
        };
        self.start(from, task)
    }

    /// `resume` or `cancel` of a continuation whose capture (and, for a task, readying)
    /// released `clock`: the code it resumes runs where this says, which acquires `clock`.
    /// `resume` is a call, so the code it runs knows what its resumer did. A task of a `cross`
    /// handler that its table handed out (`taken`, its table) takes up its task's `strand` for
    /// the resumer's worker, knowing what the resumer did but not what it knows of the table's
    /// other tasks (`release_to_task`), or starts the task's strand when it has none yet.
    /// Another continuation carrying a task's strand takes it up too; any other runs on the
    /// resumer's strand. The machine pays for a strand started and switches to it (`M::enter_cont`).
    pub(super) fn resume(
        &mut self,
        taken: Option<Id>,
        strand: Option<usize>,
        clock: Clock,
    ) -> Resumed {
        match (taken, strand) {
            (Some(t), strand) => {
                let mut r = clock;
                self.release_to_task(&mut r, t, strand);
                match strand {
                    Some(s) => self.take_up(s, r),
                    None => Resumed::Started {
                        strand: self.task_strand(r, t),
                        from: None,
                    },
                }
            }
            (None, Some(s)) if s != self.cur.strand => {
                let mut r = self.released();
                clock_join(&mut r, &clock);
                self.take_up(s, r)
            }
            _ => {
                self.acquire(&clock);
                Resumed::Stays
            }
        }
    }

    /// Code that knows clock `r` takes up the code of task strand `s`, the strand a continuation
    /// was captured on: on `s` itself when `r` knows everything `s` did, as when the `resume`
    /// that ran `s` has returned to the code now resuming it; otherwise `s` may still run code
    /// `r` does not know (the clause that handed the continuation to the table goes on there,
    /// R-HandOut clause 1), and the continuation goes on a new strand of the same task starting
    /// from `r`, paid as a fork is. Its frames go with it (`Resumed::Started`).
    fn take_up(&mut self, s: usize, r: Clock) -> Resumed {
        if r.get(s).copied().unwrap_or(0) >= self.clocks[s][s] {
            self.cur.strand = s;
            self.acquire(&r);
            return Resumed::Took(s);
        }
        let task = self.strands[s].clone();
        let n = self.start(r, |_| task);
        Resumed::Started {
            strand: n,
            from: Some(s),
        }
    }

    /// `resume` returns to the resumer, which runs at `back` again. A task's end that its frame
    /// records first releases into its table's `done` clock of the simulated thread running it.
    /// `resume` is a call: what the continuation ran, until it suspended, ended or unwound out,
    /// happens before the resumer's code after it, wherever it ran (a task's strand),
    /// so `back`'s strand acquires the strand it returned on.
    pub(super) fn leave(&mut self, back: Run, done: Option<&mut Clock>) {
        if let Some(done) = done {
            self.release(done);
        }
        let from = self.cur.strand;
        self.cur = back;
        if from != back.strand {
            self.join(from);
        }
    }

    /// Records a plain access of `loc`, while accesses are recorded (`recording`): it races
    /// with a conflicting one its strand's clock does not order after. Each access may update
    /// the shadow: a write for the sleep sets, unless `loc` is part of an element the running
    /// transition made (`own`, `Tracked::own`).
    pub(super) fn access(&mut self, loc: Loc, acc: Acc, own: bool) -> Result<(), Race> {
        if !own {
            self.log.touch(Key::Shadow(loc), Touch::Write);
        }
        let Hb {
            clocks,
            cur,
            index,
            shadows,
            ..
        } = self;
        let me = cur.strand;
        let clock = &clocks[me];
        let now = clock[me];
        let ordered = |(u, t): (usize, u64)| clock.get(u).copied().unwrap_or(0) >= t;
        let next = shadows.len();
        let at = index.get_or_insert(loc, next);
        if at == next {
            shadows.push(Shadow::default());
        }
        let sh = shadows.get_mut(at);
        #[cfg(debug_assertions)]
        let expected = sh.reference.access(me, now, acc, ordered);
        let earlier_write = sh.write.filter(|&w| w.0 != me && !ordered(w));
        let conflict = match (earlier_write, acc) {
            (Some(w), _) => Some((w.0, "write")),
            (None, Acc::Write) => (sh.reads.as_slice().iter().copied())
                .find(|&r| r.0 != me && !ordered(r))
                .map(|r| (r.0, "read")),
            (None, Acc::Read) => None,
        };
        #[cfg(debug_assertions)]
        assert_eq!(
            conflict, expected,
            "the shadow of {loc:?} decided unlike its reference"
        );
        if let Some((other, what)) = conflict {
            return Err(Race { me, other, what });
        }
        match acc {
            Acc::Write => {
                sh.write = Some((me, now));
                sh.reads = Reads::None;
            }
            Acc::Read => sh.reads.read(me, now),
        }
        #[cfg(debug_assertions)]
        assert!(
            sh.write == sh.reference.write && sh.reads.as_slice() == &sh.reference.reads[..],
            "the shadow of {loc:?} holds unlike its reference"
        );
        Ok(())
    }
}

/// Where `Hb::resume` runs the resumed code.
pub(super) enum Resumed {
    /// On the resumer's strand.
    Stays,
    /// On task strand `0`, taken up.
    Took(usize),
    /// On the new `strand`, which the machine pays for as a fork; started for the task strand
    /// `from` the continuation was captured on, whose frames go with it, if any.
    Started { strand: usize, from: Option<usize> },
}

/// A data race an access made: on strand `me`, with a `what` (read or write) on strand `other`.
pub(super) struct Race {
    me: usize,
    other: usize,
    what: &'static str,
}

impl Race {
    /// The violation's text, for an access `acc` of the location the machine calls `name`.
    pub(super) fn detail(&self, acc: Acc, name: &str) -> String {
        let access = match acc {
            Acc::Read => "read",
            Acc::Write => "write",
        };
        let Race { me, other, what } = self;
        format!("{access} of `{name}` on thread {me} races with a {what} on thread {other}")
    }
}
