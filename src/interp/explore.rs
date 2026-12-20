//! The search over choice sequences (`explore`): its frontier, sampler, worker threads and
//! budget, and the checkpoints its paths resume from (`Kept`, `Trail`, `Snaps`, `Room`), over
//! the runs of `run.rs` and the result vocabulary of `verdict.rs`; what a caller gives it and
//! gets back is `terms.rs`.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use super::run::{Checkpoint, Forced, PathRun, Ran, Setup, run_with};
use super::{Limit, Limits, M, Mode, Outcome, Prepared, RunResult, StopReason};
use crate::check::Index;
use crate::coins::CoinPath;
use crate::conform::Walk;
use crate::por::{Continue, Reduction};

pub(super) mod terms;

use terms::{
    Exhausted, Exploration, ExploreBudget, ExploreCounts, Failed, Interrupted, PathRecord,
    Progress, Steer, StopOn, Stopped, Ticker, Watch,
};

/// A checkpoint as a trail holds it: the answers made before it and the fuel its run had left,
/// read without its lock, and what it holds of the exploration's room (`M::bytes`), given back
/// when the last trail holding it drops it.
struct Kept<'a, 'p, 't> {
    at: usize,
    left: u64,
    /// Its own bytes and those of the checkpoints its run took before it and dropped since
    /// (`Snaps::due`), whose chunks it shares.
    bytes: AtomicUsize,
    room: Arc<Room>,
    c: Mutex<Checkpoint<'a, 'p, 't>>,
}

impl<'a, 'p, 't> Kept<'a, 'p, 't> {
    /// The checkpoint's run resumed: a copy of its machine, made under its lock, going on as the
    /// path `forced` with this thread's `prep` (`M::resumed`), and the mode it goes on in.
    fn resume(
        &self,
        prep: &'t Prepared<'p>,
        forced: &[bool],
        classify: bool,
    ) -> (M<'a, 'p, 't>, Mode<'p>) {
        let (mut m, mode) = self.locked(Checkpoint::copy);
        m.resumed(prep, forced, classify);
        (m, mode)
    }

    /// `f` of the checkpoint, under its lock.
    fn locked<R>(&self, f: impl FnOnce(&Checkpoint<'a, 'p, 't>) -> R) -> R {
        f(&self.c.lock().unwrap_or_else(PoisonError::into_inner))
    }

    /// The bytes of the room it holds.
    fn bytes(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }

    /// What dropping it frees now (`Checkpoint::bytes`): its own allocation, what its copy of
    /// the machine allocated, and the chunks nothing else holds.
    fn alone(&self) -> usize {
        let mut c = self.c.lock().unwrap_or_else(PoisonError::into_inner);
        c.bytes() + std::mem::size_of::<Self>()
    }
}

impl Drop for Kept<'_, '_, '_> {
    fn drop(&mut self) {
        self.room.release(*self.bytes.get_mut());
    }
}

/// How many bytes of checkpoints one exploration may hold at once, over all its threads
/// (`ExploreBudget::checkpoint_bytes`), counted as `M::bytes` estimates each copy: its own
/// account, so two explorations in one process neither starve nor overrun each other. It also
/// counts the checkpoints held, and the most of each at once (`ExploreCounts`).
struct Room {
    cap: usize,
    bytes: AtomicUsize,
    held: AtomicUsize,
    peak_bytes: AtomicUsize,
    peak: AtomicUsize,
}

impl Room {
    fn new(cap: usize) -> Self {
        Room {
            cap,
            bytes: AtomicUsize::new(0),
            held: AtomicUsize::new(0),
            peak_bytes: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    /// Takes `bytes` of the room for a checkpoint, if they fit.
    fn admit(&self, bytes: usize) -> bool {
        let was = self.bytes.fetch_add(bytes, Ordering::Relaxed);
        let fits = was + bytes <= self.cap;
        if fits {
            self.peak_bytes.fetch_max(was + bytes, Ordering::Relaxed);
            let held = self.held.fetch_add(1, Ordering::Relaxed) + 1;
            self.peak.fetch_max(held, Ordering::Relaxed);
        } else {
            self.bytes.fetch_sub(bytes, Ordering::Relaxed);
        }
        fits
    }

    fn release(&self, bytes: usize) {
        self.bytes.fetch_sub(bytes, Ordering::Relaxed);
        self.held.fetch_sub(1, Ordering::Relaxed);
    }

    /// The checkpoints held now, and their bytes.
    fn held(&self) -> (usize, usize) {
        let held = self.held.load(Ordering::Relaxed);
        (held, self.bytes.load(Ordering::Relaxed))
    }
}

/// One run's checkpoints, in the order taken, that the paths its answers lead to resume from:
/// those it inherited at or before its own deviation, then its own.
type Trail<'a, 'p, 't> = Vec<Arc<Kept<'a, 'p, 't>>>;

/// The checkpoints a run takes (`Snaps::due`): at the first step after each answer from
/// `from` on (its forced prefix's length: no child of it deviates sooner), once it has spent
/// the fuel a copy of it costs (`M::elements`, read at the first step after the answer and
/// again only once the fuel has passed what it read), while the exploration's room has the
/// bytes for it.
struct Snaps<'a, 'p, 't> {
    taken: Trail<'a, 'p, 't>,
    from: usize,
    /// The answers between two of its checkpoints: 1, doubled each time the room is full and
    /// the run thins its own (`Snaps::due`).
    stride: usize,
    /// The fuel left at the last checkpoint, or the last the room refused, or where the run
    /// started.
    fuel: u64,
    /// The cost of a copy last read (`M::elements`), and the answers made then.
    cost: Option<(usize, u64)>,
    room: Arc<Room>,
}

impl<'a, 'p, 't> Snaps<'a, 'p, 't> {
    fn new(from: usize, fuel: u64, room: Arc<Room>) -> Self {
        let (taken, stride) = (Vec::new(), 1);
        Snaps {
            taken,
            from,
            stride,
            fuel,
            cost: None,
            room,
        }
    }

    /// Takes a checkpoint of run `m` before its next step from `mode`, when due. When the room
    /// has no bytes for it, the run drops every other checkpoint it took itself, keeping its
    /// last (none is shared yet), and takes them twice as far apart from then on, so a long
    /// run's checkpoints stay spread over it rather than the room filling with its first ones.
    /// A dropped one gives back what its drop frees, and passes the rest of its bytes to the
    /// next one kept, which shares those chunks. A checkpoint the room still refuses waits, as a
    /// taken one does, for the fuel of another copy: `bytes` walks the chunks the run wrote.
    fn due(&mut self, m: &mut M<'a, 'p, 't>, mode: &Mode<'p>) {
        let (at, left) = m.progress();
        let next = self.taken.last().map_or(self.from, |c| c.at + self.stride);
        if at < next {
            return;
        }
        if matches!(self.cost, Some((read, cost)) if read == at && self.fuel - left < cost) {
            return;
        }
        let cost = m.elements();
        self.cost = Some((at, cost));
        if self.fuel - left < cost {
            return;
        }
        let bytes = m.bytes() + std::mem::size_of::<Kept<'a, 'p, 't>>();
        self.fuel = left;
        if !self.room.admit(bytes) {
            if self.taken.len() < 2 {
                return;
            }
            let taken = std::mem::take(&mut self.taken);
            // Every other one, ending with the last: those whose index has the parity of the
            // count, which the last's has not.
            let drop = taken.len() % 2;
            let mut carry = 0;
            for (i, k) in taken.into_iter().enumerate() {
                if i % 2 == drop {
                    let held = k.bytes();
                    let freed = k.alone().min(held);
                    k.bytes.store(freed, Ordering::Relaxed);
                    carry += held - freed;
                } else {
                    k.bytes
                        .fetch_add(std::mem::take(&mut carry), Ordering::Relaxed);
                    self.taken.push(k);
                }
            }
            self.stride *= 2;
            if !self.room.admit(bytes) {
                return;
            }
        }
        let room = self.room.clone();
        let c = Mutex::new(Checkpoint::of(m, mode));
        self.taken.push(Arc::new(Kept {
            at,
            left,
            bytes: AtomicUsize::new(bytes),
            room,
            c,
        }));
    }
}

/// What one run of an [`explore`] gave: the run (`PathRun`); `home`, where its children's
/// checkpoints are kept; `taken`, the checkpoints it took, and `skipped`, the fuel its run had
/// spent at the checkpoint it resumed from, when it did (`ExploreCounts`).
struct Visit {
    run: PathRun,
    home: Option<Home>,
    taken: usize,
    skipped: Option<u64>,
}

/// Where a run's trail of checkpoints is kept: its id on the exploration's shelf, which every
/// thread reads (`Shelf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Home {
    trail: u64,
}

/// A path an exploration has yet to run: its forced answers, how many of them deviate (a
/// `true` that continues no `choice(n)` chain), and its parent run's checkpoints.
struct Item {
    forced: Vec<bool>,
    cost: usize,
    from: Option<Home>,
}

/// A run's children not yet taken, depth first: its answers `made`, each `false` among `lo..hi`
/// but those `fixed` answered `true` instead, the deepest first.
struct Node {
    made: Vec<bool>,
    lo: usize,
    hi: usize,
    fixed: Vec<usize>,
    from: Option<Home>,
}

impl Node {
    fn child(&self, j: usize) -> Item {
        let mut forced = self.made[..j].to_vec();
        forced.push(true);
        Item {
            forced,
            cost: 0,
            from: self.from,
        }
    }

    /// Whether answer `j` takes a child.
    fn branches(&self, j: usize) -> bool {
        self.fixed.binary_search(&j).is_err()
    }
}

/// The paths an exploration has yet to run, in the order it runs them. A run's children are
/// its `false` answers past its forced prefix, each answered `true` instead (they are all
/// `false` there), so each path runs once; a `fixed` answer takes none (`M::fixed`).
enum Frontier {
    /// Depth first, the deepest child of the last run first: the order of flipping the last
    /// `false` answer.
    Stack(Vec<Node>),
    /// Fewest deviations first (decisions 4006, 4310): one queue per number of deviations,
    /// each first in, first out; a child answering `true` where a `choice(n)` chain continues
    /// deviates no more than its parent. A child keeps its parent's answers shared, not its own
    /// copy of their prefix, which made the queues quadratic in a path's choices.
    Levels(Vec<std::collections::VecDeque<Queued>>),
    /// Sampled paths (`Steer::Sample`, `Steer::Grow`): the default path, then paths drawn from
    /// a seed.
    Sample(Sampler),
}

/// How many sampled paths are drawn ahead of their turn: `Runner::take` runs at most five a
/// worker ahead, so this keeps 51 workers busy.
const DRAWN_AHEAD: usize = 256;

/// How many draws in a row may give paths drawn before until the sample counts as spent
/// (`Exhausted::Sample`); under `Steer::Grow`, a generation's draws in a row.
const SPENT_AFTER: usize = 10_000;

/// A generation's paths under `Steer::Grow`.
const GENERATION: usize = 64;

/// How many of a generation's paths after the first are drawn afresh, each one deviation of the
/// default path, so that a parent with a first deviation no grown path has yet keeps coming.
const FRESH: usize = GENERATION / 4;

/// How many of a parent's choices after its last deviation a path grown from it may deviate at:
/// the window that deviation opened, where a second one that matters lies (AckBeforeSync's
/// `136,138`, VoteNotDurable's `103,124`; docs/research/explore-steer.md §6).
const WINDOW: usize = 32;

/// `Frontier::Sample`'s draws (decision 8600). Each path after the default one deviates at 1 to
/// `deviations` answers of the default path, the count drawn uniformly, each answer by drawing
/// one of the default path's classes of choice (`M::classes`) uniformly, then one of its answers
/// uniformly, so a class met 48 times (a crash point) is drawn as often as one met 900 times (a
/// delivery order). Answers past the first deviation name whatever choices that run makes there.
/// The draws depend on the seed and the default path alone, never on another path's result, so
/// the paths and their order are the same at any `--jobs`; a path drawn before is not run again.
///
/// Grown (`Steer::Grow`, decision 8604), the paths come by generations of `GENERATION`, each
/// drawn once the last path of the one before has run: the first of single deviations drawn as
/// above; each later one of `FRESH` such, then paths grown from a parent drawn uniformly among
/// every path run so far with fewer than `deviations` deviations and a choice within `WINDOW`
/// after its last deviation that may deviate (`Sampler::grown`), each the parent's answers up
/// to one of those choices, that one `true`, drawn by class of the parent's own run, then
/// uniformly. The results a generation reads are those of the paths before it in path order,
/// so its draws are a function of the seed and of them, at any `--jobs` and with or without
/// checkpoints.
struct Sampler {
    /// SplitMix64's state [from Steele, Lea and Flood 2014].
    state: u64,
    deviations: usize,
    /// The default path's answers that may deviate (`fixed` ones may not), by class, the
    /// classes in the order the path first met them.
    classes: Vec<Vec<usize>>,
    /// The default path's checkpoints, every sampled path's parent.
    root: Option<Home>,
    queue: std::collections::VecDeque<Item>,
    drawn: std::collections::HashSet<Vec<bool>>,
    /// Draws in a row that gave a path drawn before.
    misses: usize,
    /// Under `Steer::Grow`, the paths a grown path may extend.
    grown: Option<Vec<Parent>>,
}

/// A path run under `Steer::Grow` that a later generation may grow: its answers up to the end of
/// its window (`WINDOW`), and the choices in the window that may deviate (not `fixed`), each
/// with its class, in order; never none.
struct Parent {
    made: Vec<bool>,
    open: Vec<(usize, u64)>,
}

impl Sampler {
    fn new(seed: u64, deviations: usize, grow: bool) -> Sampler {
        Sampler {
            state: seed,
            deviations,
            classes: Vec::new(),
            root: None,
            queue: Default::default(),
            drawn: Default::default(),
            misses: 0,
            grown: grow.then(Vec::new),
        }
    }

    /// The next 64 bits of the seed's stream.
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// One of `0..n`, `n > 0`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// Starts from the default path, which answered `made`, those at `fixed` taking no child,
    /// each of class `classes[j]`, its checkpoints at `root`.
    fn start(&mut self, made: usize, fixed: &[usize], classes: &[u64], root: Option<Home>) {
        let mut index = std::collections::HashMap::new();
        for j in (0..made).filter(|j| fixed.binary_search(j).is_err()) {
            let c = *index.entry(classes.get(j)).or_insert(self.classes.len());
            match self.classes.get_mut(c) {
                Some(answers) => answers.push(j),
                None => self.classes.push(vec![j]),
            }
        }
        self.root = root;
        match self.grown.is_some() {
            true => self.generation(),
            false => self.fill(),
        }
    }

    /// The next path to run, drawing a generation first when none waits, then drawing ahead.
    fn pop(&mut self) -> Option<Item> {
        if self.queue.is_empty() {
            self.generation();
        }
        let item = self.queue.pop_front();
        self.fill();
        item
    }

    /// The forced answers of the paths drawn to run next, in order, with their parents'
    /// checkpoints.
    fn upcoming(&self) -> impl Iterator<Item = (std::borrow::Cow<'_, [bool]>, Option<Home>)> {
        (self.queue.iter()).map(|q| (std::borrow::Cow::Borrowed(&q.forced[..]), q.from))
    }

    /// Draws paths until `DRAWN_AHEAD` wait, unless the sample is spent or grows by
    /// generations.
    fn fill(&mut self) {
        let open: usize = self.classes.iter().map(Vec::len).sum();
        while self.grown.is_none()
            && self.queue.len() != DRAWN_AHEAD
            && self.misses != SPENT_AFTER
            && open > 0
        {
            let d = 1 + self.below(self.deviations.min(open));
            let mut at: Vec<usize> = Vec::with_capacity(d);
            while at.len() < d {
                let a = self.answer().expect("an answer that may deviate");
                if !at.contains(&a) {
                    at.push(a);
                }
            }
            let mut forced = vec![false; at.iter().max().map_or(0, |&a| a + 1)];
            at.iter().for_each(|&a| forced[a] = true);
            self.offer(forced, d);
        }
    }

    /// One of the default path's answers that may deviate: a class drawn uniformly, then one of
    /// its answers.
    fn answer(&mut self) -> Option<usize> {
        if self.classes.is_empty() {
            return None;
        }
        let c = self.below(self.classes.len());
        let j = self.below(self.classes[c].len());
        Some(self.classes[c][j])
    }

    /// Queues path `forced`, which deviates `cost` times, unless it was drawn before.
    fn offer(&mut self, forced: Vec<bool>, cost: usize) {
        if self.drawn.insert(forced.clone()) {
            self.misses = 0;
            self.queue.push_back(Item {
                forced,
                cost,
                from: self.root,
            });
        } else {
            self.misses += 1;
        }
    }

    /// Under `Steer::Grow`, draws the next generation: `FRESH` single deviations (all of the
    /// first, or of any before a parent), then paths grown from the parents, each kind until
    /// `SPENT_AFTER` draws in a row gave none new.
    fn generation(&mut self) {
        let Some(parents) = self.grown.take() else {
            return;
        };
        let fresh = match parents.is_empty() {
            true => GENERATION,
            false => FRESH,
        };
        self.misses = 0;
        while self.queue.len() < fresh && self.misses != SPENT_AFTER {
            match self.answer() {
                Some(a) => {
                    let mut forced = vec![false; a + 1];
                    forced[a] = true;
                    self.offer(forced, 1);
                }
                None => break,
            }
        }
        if !parents.is_empty() {
            self.misses = 0;
        }
        while !parents.is_empty() && self.queue.len() < GENERATION && self.misses != SPENT_AFTER {
            let p = &parents[self.below(parents.len())];
            let forced = self.grow(p);
            let cost = forced.iter().filter(|&&a| a).count();
            self.offer(forced, cost);
        }
        self.grown = Some(parents);
    }

    /// A path grown from `p`: its answers up to one of the choices in its window that may
    /// deviate, a class of them drawn uniformly then one of its answers, that one `true`.
    fn grow(&mut self, p: &Parent) -> Vec<bool> {
        let mut kinds: Vec<u64> = Vec::new();
        for &(_, c) in &p.open {
            if !kinds.contains(&c) {
                kinds.push(c);
            }
        }
        let kind = kinds[self.below(kinds.len())];
        let at: Vec<usize> = (p.open.iter())
            .filter_map(|&(j, c)| (c == kind).then_some(j))
            .collect();
        let j = at[self.below(at.len())];
        let mut forced = p.made[..j].to_vec();
        forced.push(true);
        forced
    }

    /// Under `Steer::Grow`, keeps drawn path `forced`'s run as a parent when it deviates fewer
    /// than `deviations` times and a choice in its window may deviate: it answered `made`,
    /// those at `fixed` taking no child, the last of them of class `classes[i]` each, a run
    /// resumed from a checkpoint recording only those after it.
    fn ran(&mut self, forced: &[bool], mut made: Vec<bool>, classes: &[u64], fixed: &[usize]) {
        let deviations = self.deviations;
        let Some(parents) = &mut self.grown else {
            return;
        };
        if forced.iter().filter(|&&a| a).count() >= deviations {
            return;
        }
        // The window, none past a run that ended before it; a run resumed from the default
        // path's checkpoints at or before its first deviation.
        let (lo, hi) = (forced.len(), made.len().min(forced.len() + WINDOW));
        let skipped = made.len() - classes.len();
        let open: Vec<(usize, u64)> = (lo..hi)
            .filter(|j| fixed.binary_search(j).is_err())
            .map(|j| (j, classes[j - skipped]))
            .collect();
        if !open.is_empty() {
            made.truncate(hi);
            parents.push(Parent { made, open });
        }
    }

    /// Whether the draws stopped giving new paths: `SPENT_AFTER` in a row gave old ones.
    fn spent(&self) -> bool {
        self.misses == SPENT_AFTER
    }
}

/// A child in `Frontier::Levels`: answer `j` of its parent's `made` flipped to `true`.
struct Queued {
    made: Arc<[bool]>,
    j: usize,
    cost: usize,
    from: Option<Home>,
}

impl Queued {
    fn forced(&self) -> Vec<bool> {
        let mut forced = self.made[..self.j].to_vec();
        forced.push(true);
        forced
    }
}

impl Frontier {
    /// The children of `item`'s run, which answered `made`, `chained` continuing a chain and
    /// `fixed` taking no child, each of class `classes[j]`, its checkpoints at `from`; returns
    /// how many there are. Sampled, the default path's children are every path drawn, and a
    /// drawn path has none.
    fn push_children(
        &mut self,
        item: &Item,
        made: Vec<bool>,
        chained: &[usize],
        fixed: Vec<usize>,
        from: Option<Home>,
        classes: &[u64],
    ) -> usize {
        let lo = item.forced.len();
        match self {
            Frontier::Stack(s) => {
                let hi = made.len();
                let n = (lo..hi).filter(|j| fixed.binary_search(j).is_err()).count();
                if n > 0 {
                    s.push(Node {
                        made,
                        lo,
                        hi,
                        fixed,
                        from,
                    });
                }
                n
            }
            Frontier::Levels(l) => {
                let made: Arc<[bool]> = made.into();
                let mut n = 0;
                for j in lo..made.len() {
                    if fixed.binary_search(&j).is_ok() {
                        continue;
                    }
                    let cost = item.cost + usize::from(chained.binary_search(&j).is_err());
                    if l.len() <= cost {
                        l.resize_with(cost + 1, Default::default);
                    }
                    let made = made.clone();
                    l[cost].push_back(Queued {
                        made,
                        j,
                        cost,
                        from,
                    });
                    n += 1;
                }
                n
            }
            // Only the default path has no forced answer: every drawn one deviates.
            Frontier::Sample(s) if lo == 0 => {
                s.start(made.len(), &fixed, classes, from);
                usize::MAX
            }
            Frontier::Sample(s) => {
                s.ran(&item.forced, made, classes, &fixed);
                0
            }
        }
    }

    fn pop(&mut self) -> Option<Item> {
        match self {
            Frontier::Stack(s) => loop {
                let top = s.last_mut()?;
                top.hi -= 1;
                let j = top.hi;
                let item = top.branches(j).then(|| top.child(j));
                if top.hi == top.lo {
                    s.pop();
                }
                if item.is_some() {
                    return item;
                }
            },
            Frontier::Levels(l) => l.iter_mut().find_map(|q| q.pop_front()).map(|q| Item {
                forced: q.forced(),
                cost: q.cost,
                from: q.from,
            }),
            Frontier::Sample(s) => s.pop(),
        }
    }

    /// The forced answers of the paths that run next, in order, as far as is known before
    /// any of them ran, with their parents' checkpoints.
    fn upcoming(&self) -> Upcoming<'_> {
        use std::borrow::Cow;
        match self {
            Frontier::Stack(s) => Box::new((s.iter().rev()).flat_map(|n| {
                ((n.lo..n.hi).rev())
                    .filter(|&j| n.branches(j))
                    .map(|j| (Cow::Owned(n.child(j).forced), n.from))
            })),
            Frontier::Levels(l) => {
                Box::new((l.iter().flatten()).map(|q| (Cow::Owned(q.forced()), q.from)))
            }
            Frontier::Sample(s) => Box::new(s.upcoming()),
        }
    }
}

/// The trails of checkpoints an exploration's runs left, by run id, while a child of the run
/// has yet to start: one shelf for every thread, so a child resumes from its parent's trail
/// whichever worker ran the parent (`run_snapped`). Its lock is held only to put, find or take
/// a trail; a checkpoint is cloned under its own (`Kept`).
struct Shelf<'r, 'p> {
    trails: Mutex<std::collections::HashMap<u64, Trail<'r, 'p, 'r>>>,
    room: Option<Arc<Room>>,
}

impl<'r, 'p> Shelf<'r, 'p> {
    fn trails(
        &self,
    ) -> std::sync::MutexGuard<'_, std::collections::HashMap<u64, Trail<'r, 'p, 'r>>> {
        self.trails.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Runs `job` with `prep`, the memo tables of the thread it runs on, keeping its trail
    /// under its id when it has one.
    fn run(
        &self,
        idx: &'r Index<'p>,
        prep: &'r Prepared<'p>,
        limits: Limits,
        job: &Job<'r, 'p>,
    ) -> Visit {
        let room = self.room.as_ref().filter(|_| job.keeps.trail());
        let classify = matches!(job.keeps, Keeps::Classes | Keeps::Choices);
        let (forced, from) = (&job.forced, job.from.as_ref().map(|t| (t, job.leaves)));
        let (mut r, trail) = run_snapped(idx, prep, limits, forced, from, room, classify);
        // A drawn path has no child: it keeps none of the default path's checkpoints it took
        // (tests/por.rs counts the kept trails: one, the default path's).
        if !trail.is_empty() && job.keeps.trail() {
            self.trails().insert(job.id, trail);
            r.home = Some(Home { trail: job.id });
        }
        r
    }

    /// Trail `t`, for a child of its run to resume from.
    fn get(&self, t: Home) -> Option<Trail<'r, 'p, 'r>> {
        self.trails().get(&t.trail).cloned()
    }

    /// Drops trail `t`, no child of its run being left to start, outside the lock: dropping
    /// the last holder of a checkpoint frees a run's state.
    fn release(&self, t: Home) {
        let trail = self.trails().remove(&t.trail);
        drop(trail);
    }
}

/// A path for a thread to run, from its parent's trail `from`, its own trail to be kept as
/// `id`, and what of its run the exploration keeps. `leaves` is the first answer at which
/// `forced` leaves the answers of the run `from` is the trail of: only the checkpoints at or
/// before it share this path's answers.
struct Job<'r, 'p> {
    forced: Vec<bool>,
    leaves: usize,
    from: Option<Trail<'r, 'p, 'r>>,
    id: u64,
    keeps: Keeps,
}

/// What an exploration keeps of a run besides its result (`Job`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keeps {
    /// Its checkpoints, for its children to resume from (`Trail`).
    Trail,
    /// Its checkpoints and its choices' classes: a sample's default path (`Sampler::start`).
    Classes,
    /// Its choices' classes: a grown sample's drawn path, which a later generation may grow
    /// from the default path's checkpoints (`Sampler::ran`).
    Choices,
    /// Nothing: a sampled path, which has no children.
    Nothing,
}

impl Keeps {
    /// Whether the run takes checkpoints, for its children to resume from.
    fn trail(self) -> bool {
        matches!(self, Keeps::Trail | Keeps::Classes)
    }
}

/// A worker's own `Prepared`, lent to its thread (`explore_runs`).
struct Lent<'r, 'p>(&'r Prepared<'p>);

// SAFETY: `Prepared` is not `Sync`: its memo tables are `RefCell`s. Each worker's is made in
// `explore_runs`, outlives the worker threads, and is touched by its own thread only: through
// this, and through the checkpoints its runs take, whose `prep` no thread dereferences
// (`Checkpoint`).
unsafe impl Send for Lent<'_, '_> {}

impl<'r, 'p> Lent<'r, 'p> {
    fn get(self) -> &'r Prepared<'p> {
        self.0
    }
}

/// The paths due next, with their parents' checkpoints (`Frontier::upcoming`).
type Upcoming<'f> = Box<dyn Iterator<Item = (std::borrow::Cow<'f, [bool]>, Option<Home>)> + 'f>;

/// A worker's run of a path: its forced answers, the worker, and the run or its panic.
type Reported = (Vec<bool>, usize, std::thread::Result<Visit>);

/// Runs the paths of one exploration, one at a time or, with `jobs > 1`, on worker threads
/// that run the paths due next ahead of their turn: a run depends only on its forced answers,
/// so its result waits until the exploration takes the path in its own order, which is the
/// order of one at a time (decision 4312). A path runs on the least busy worker, from the
/// latest checkpoint of its parent's trail before it deviates, whichever thread took it.
struct Runner<'s, 'r, 'p> {
    idx: &'r Index<'p>,
    prep: &'r Prepared<'p>,
    limits: Limits,
    jobs: usize,
    shelf: &'s Shelf<'r, 'p>,
    workers: Vec<std::sync::mpsc::Sender<Job<'r, 'p>>>,
    /// Each run's result, or the panic that ended it, which the driver goes on with.
    done: Option<std::sync::mpsc::Receiver<Reported>>,
    /// The paths running ahead, and on which worker.
    running: std::collections::HashMap<Vec<bool>, usize>,
    ready: std::collections::HashMap<Vec<bool>, Visit>,
    /// By trail, the children of its run not yet started.
    owed: std::collections::HashMap<Home, usize>,
    next_id: u64,
    /// Each path's record, when the caller asked (`explore_recorded`).
    record: Option<Vec<PathRecord>>,
    counts: ExploreCounts,
    watch: Option<&'static Watch>,
    /// How the paths are chosen: `Enumerate` under sleep sets or a walk, which read every run
    /// from its start in order (`explore_runs`).
    steer: Steer,
}

impl<'r, 'p> Runner<'_, 'r, 'p> {
    /// The run of `item`, the path taken next; `frontier` holds the paths after it, which idle
    /// workers start on meanwhile. `None` when the watch asked to stop while it ran ahead.
    fn take(
        &mut self,
        item: &Item,
        frontier: &Frontier,
        sleep: Option<&mut Vec<Continue>>,
        walk: Option<&mut Walk>,
    ) -> Option<Visit> {
        if self.workers.is_empty() {
            let (idx, prep, limits) = (self.idx, self.prep, self.limits);
            // A sample's runs go through the shelf even with no room: its default path records
            // its choices' classes there.
            let r = match self.shelf.room.is_none() && self.steer == Steer::Enumerate {
                true => {
                    let setup = Setup {
                        sleep,
                        walk,
                        ..Setup::of(Forced::Made(&item.forced))
                    };
                    Visit {
                        run: run_with(idx, prep, limits, setup),
                        home: None,
                        taken: 0,
                        skipped: None,
                    }
                }
                false => {
                    let job = self.job(item.forced.clone(), item.from);
                    self.shelf.run(idx, prep, limits, &job)
                }
            };
            self.count(0, &r);
            return Some(r);
        }
        if let Some(r) = self.ready.remove(&item.forced) {
            return Some(r);
        }
        if !self.running.contains_key(&item.forced) {
            self.send(item.forced.clone(), item.from);
        }
        // At most `4 * jobs` results run or wait ahead of their turn: depth first, a run's
        // shallower children wait for the whole subtree of its deepest one, so an unbounded
        // cache would fill with them (and the scan, which stops past them, would grow with it).
        let cap = 4 * self.jobs;
        let window = self.jobs + self.ready.len() + self.running.len();
        for (next, from) in frontier.upcoming().take(window) {
            if self.running.len() >= self.jobs || self.running.len() + self.ready.len() >= cap {
                break;
            }
            if !self.ready.contains_key(&*next) && !self.running.contains_key(&*next) {
                self.send(next.into_owned(), from);
            }
        }
        loop {
            // Each wait ends on a result while this path's is still to come: a path sent nowhere,
            // or its result kept as another's, would leave the wait hanging.
            assert!(
                self.running.contains_key(&item.forced),
                "the path taken runs on a worker"
            );
            let done = self
                .done
                .as_ref()
                .expect("workers report to the exploration");
            let (forced, worker, r) = match done.recv_timeout(Duration::from_millis(100)) {
                Ok(got) => got,
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    if self.watch.is_some_and(|w| w.stopped().is_some()) {
                        return None;
                    }
                    continue;
                }
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    panic!("a worker runs every path sent to it")
                }
            };
            let r = r.unwrap_or_else(|p| std::panic::resume_unwind(p));
            self.running.remove(&forced);
            self.count(worker, &r);
            if forced == item.forced {
                return Some(r);
            }
            self.ready.insert(forced, r);
        }
    }

    /// Adds run `r`, made on `worker`, to the exploration's `ExploreCounts`.
    fn count(&mut self, worker: usize, r: &Visit) {
        let c = &mut self.counts;
        c.taken += r.taken;
        c.resumed += usize::from(r.skipped.is_some());
        c.fuel += r.run.fuel - r.skipped.unwrap_or(0);
        c.by_worker[worker] += 1;
    }

    /// The job of running path `forced` from its parent's trail at `from`, which is released
    /// once the last of its run's children has one: the job holds the checkpoints it needs.
    fn job(&mut self, forced: Vec<bool>, from: Option<Home>) -> Job<'r, 'p> {
        self.next_id += 1;
        // An enumerated path is its parent's answers up to its one deviation, its last forced
        // answer; a drawn one is its default path's, all `false`, up to its first `true`.
        let first = || {
            forced
                .iter()
                .position(|&b| b)
                .expect("a drawn path deviates")
        };
        let (keeps, leaves) = match (self.steer, forced.is_empty()) {
            (Steer::Enumerate, _) => (Keeps::Trail, forced.len().saturating_sub(1)),
            (_, true) => (Keeps::Classes, 0),
            (Steer::Sample { .. }, false) => (Keeps::Nothing, first()),
            (Steer::Grow { .. }, false) => (Keeps::Choices, first()),
        };
        let trail = from.and_then(|h| self.shelf.get(h));
        if let Some(h) = from
            && self.started(h)
        {
            self.shelf.release(h);
        }
        Job {
            forced,
            leaves,
            from: trail,
            id: self.next_id,
            keeps,
        }
    }

    /// Starts path `forced`, its parent's trail at `from`, on the least busy worker: any of
    /// them resumes it from that trail (`Shelf`).
    fn send(&mut self, forced: Vec<bool>, from: Option<Home>) {
        let busy = |w: usize| self.running.values().filter(|&&v| v == w).count();
        let worker = (0..self.workers.len())
            .min_by_key(|&w| busy(w))
            .unwrap_or(0);
        self.running.insert(forced.clone(), worker);
        let job = self.job(forced, from);
        let _ = self.workers[worker].send(job);
    }

    /// Records that `n` children of the run whose trail is at `home` are to run.
    fn owe(&mut self, home: Option<Home>, n: usize) {
        let Some(h) = home else { return };
        match n {
            0 => self.shelf.release(h),
            _ => drop(self.owed.insert(h, n)),
        }
    }

    /// Records that a child of the run whose trail is at `h` started: whether it was the last.
    fn started(&mut self, h: Home) -> bool {
        let n = self
            .owed
            .get_mut(&h)
            .expect("a trail is kept while a child is owed");
        *n -= 1;
        let last = *n == 0;
        if last {
            self.owed.remove(&h);
        }
        last
    }

    /// The result of exploration `ex`, its worker threads ended: its record and counts, read
    /// once every checkpoint is dropped.
    fn ended(mut self, ex: Exploration) -> (Exploration, Vec<PathRecord>, ExploreCounts) {
        let mut counts = std::mem::take(&mut self.counts);
        let trails = std::mem::take(&mut *self.shelf.trails());
        counts.kept = trails.len();
        drop(trails);
        if let Some(room) = &self.shelf.room {
            counts.peak = room.peak.load(Ordering::Relaxed);
            counts.peak_bytes = room.peak_bytes.load(Ordering::Relaxed);
            counts.live = room.bytes.load(Ordering::Relaxed);
        }
        (ex, self.record.unwrap_or_default(), counts)
    }
}
/// Runs the function named `entry` (`main`, or a test of `weir test --explore`) once per
/// sequence of choices, depth first with `false` before `true`, until a violation or an
/// ill-formed construct, or until `budget` runs out. Besides `coin()`, the scheduler offers
/// ghost choices: a prelude executor may cancel a `once` suspension (core.md §4). The default
/// path runs
/// first. The interpreter is otherwise deterministic, so re-running a prefix replays the same
/// execution. With `Reduction::SleepSets`, a run whose schedule is equivalent to one already
/// explored is cut short and counted in `Exploration::pruned`, not in `paths` (decision 403);
/// its fuel counts against the budget like a path's. Given `walk`, every path records into it
/// the run-order edges it runs code at, for the control-conformance oracle (`crate::conform`).
pub fn explore(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    budget: ExploreBudget,
    reduction: Reduction,
    walk: Option<&mut Walk>,
) -> Exploration {
    explore_on(
        idx,
        entry,
        limits,
        budget,
        reduction,
        walk,
        StopOn::Violation,
    )
}

/// [`explore`], also stopping at the first path that ends in a halt or an unwind under
/// `StopOn::Failure` (`Exploration::failed`). A search for a failure runs its paths in order of
/// how many of their answers deviate, fewest first (breadth first over the answer tree, each
/// path once: a run's untaken `false` answers past its forced prefix are its children), so the
/// path it reports takes the fewest deviations from the default and a bug `Draws::Search(f)`
/// reaches in few rare arms is met before the paths that spend the whole budget (decision
/// 4006). A deviation is a `true` answer that continues no `choice(n)` chain: a `choice(n)` that
/// answers 3 deviates once, as a `std::sim` draw's rare arm spends its budget once (decision
/// 4310). Sleep sets keep the depth-first order their table needs. With `budget.jobs > 1` and
/// neither sleep sets nor a walk, which read the runs in order, worker threads run the paths
/// due next ahead of their turn; the result is the one-thread result (decision 4312). Without
/// them, a path resumes from the latest checkpoint its parent run took before it deviates
/// (`run_snapped`), which changes no run.
pub fn explore_on(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    budget: ExploreBudget,
    reduction: Reduction,
    walk: Option<&mut Walk>,
    stop_on: StopOn,
) -> Exploration {
    let record = false;
    explore_runs(idx, entry, limits, budget, reduction, walk, stop_on, record).0
}

/// [`explore_on`] without sleep sets or a walk, also giving the record of every path it ran,
/// in order (what the checkpoint differential compares, `tests/por.rs`), and its counts.
pub fn explore_recorded(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    budget: ExploreBudget,
    stop_on: StopOn,
) -> (Exploration, Vec<PathRecord>, ExploreCounts) {
    let reduction = Reduction::None;
    explore_runs(idx, entry, limits, budget, reduction, None, stop_on, true)
}

/// The checkpoints the run of `entry` whose first answers are `forced` takes when the room has
/// bytes for every one, once the run has ended, the last first: `measure` hears, for each, the
/// bytes the room charged it (`M::bytes`), a function that makes a copy of it, as a path that
/// resumes from it does, and drops that, and one that drops the checkpoint itself, freeing what
/// its own copy of the machine allocated and the chunks no earlier checkpoint shares. What
/// tests/copies.rs holds the charge to, counting what each drop frees.
#[allow(clippy::type_complexity)]
pub fn checkpoint_copies(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    forced: &[bool],
    measure: &mut dyn FnMut(usize, &dyn Fn(), &mut dyn FnMut()),
) {
    let prep = Prepared::new(idx, entry);
    let room = Arc::new(Room::new(usize::MAX));
    let (_, mut trail) = run_snapped(idx, &prep, limits, forced, None, Some(&room), false);
    while let Some(k) = trail.pop() {
        let bytes = k.bytes();
        let held = std::cell::RefCell::new(Some(k));
        let copy = || {
            if let Some(k) = &*held.borrow() {
                drop(k.locked(Checkpoint::copy_machine));
            }
        };
        let mut free = || drop(held.borrow_mut().take());
        measure(bytes, &copy, &mut free);
    }
}

/// [`explore_on`], with the record of each path when `record`, and its counts.
#[allow(clippy::too_many_arguments)]
fn explore_runs(
    idx: &Index<'_>,
    entry: &str,
    limits: Limits,
    budget: ExploreBudget,
    reduction: Reduction,
    walk: Option<&mut Walk>,
    stop_on: StopOn,
    record: bool,
) -> (Exploration, Vec<PathRecord>, ExploreCounts) {
    let prepared = || Prepared {
        steps: budget.steps,
        ..Prepared::new(idx, entry)
    };
    let prep = prepared();
    let jobs = match (reduction, &walk) {
        (Reduction::None, None) => budget.jobs.max(1),
        _ => 1,
    };
    // Each worker's own memo tables, made before the shelf, which outlives the threads and
    // holds checkpoints naming them (`Lent`).
    let preps: Vec<Prepared<'_>> = (0..jobs).filter(|_| jobs > 1).map(|_| prepared()).collect();
    // Sleep sets and a walk read every run from its start (`run_with`); a run reaching the
    // host's own files holds what no copy can share (`FileRef::Host`).
    let copyable = limits.world.is_none_or(|h| h.overlay.is_some());
    let snapped = reduction == Reduction::None && walk.is_none() && copyable;
    let bytes = budget.checkpoint_bytes;
    let shelf = Shelf {
        trails: Default::default(),
        room: (snapped && bytes > 0).then(|| Arc::new(Room::new(bytes))),
    };
    let mut runner = Runner {
        idx,
        prep: &prep,
        limits,
        jobs,
        shelf: &shelf,
        workers: Vec::new(),
        done: None,
        running: Default::default(),
        ready: Default::default(),
        owed: Default::default(),
        next_id: 0,
        record: record.then(Vec::new),
        counts: ExploreCounts {
            by_worker: vec![0; jobs],
            ..Default::default()
        },
        watch: budget.watch,
        steer: match (reduction, &walk) {
            (Reduction::None, None) => budget.steer,
            _ => Steer::Enumerate,
        },
    };
    if jobs == 1 {
        let ex = drive(&mut runner, budget, reduction, walk, stop_on);
        return runner.ended(ex);
    }
    let (ran, done) = std::sync::mpsc::channel();
    std::thread::scope(|s| {
        let mut threads = Vec::new();
        for (worker, prep) in preps.iter().enumerate() {
            let (send, jobs) = std::sync::mpsc::channel::<Job<'_, '_>>();
            runner.workers.push(send);
            let (ran, shelf, lent) = (ran.clone(), &shelf, Lent(prep));
            #[expect(
                clippy::disallowed_methods,
                reason = "workers only when the caller asks for more than one job; the engine's \
                          `ExploreBudget::SMALL` asks for one"
            )]
            let thread = std::thread::Builder::new()
                .name("weir-explore".into())
                .stack_size(crate::STACK_BYTES)
                .spawn_scoped(s, move || {
                    let prep = lent.get();
                    while let Ok(job) = jobs.recv() {
                        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            shelf.run(idx, prep, limits, &job)
                        }));
                        if ran.send((job.forced, worker, r)).is_err() {
                            break;
                        }
                    }
                })
                .expect("spawn an explore worker");
            threads.push(thread);
        }
        runner.done = Some(done);
        let ex = drive(&mut runner, budget, reduction, walk, stop_on);
        // Each worker ends once its run does: no path is sent any more, and none is awaited.
        runner.workers.clear();
        runner.done = None;
        for t in threads {
            t.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        }
        runner.ended(ex)
    })
}

/// Records in `ex` that `signal` stopped it, with how deep it got and what its room held.
fn interrupt(ex: &mut Exploration, signal: i32, levels: bool, room: Option<&Room>) {
    ex.interrupted = Some(Interrupted {
        signal,
        below: levels.then_some(ex.deviations),
        held: room.map_or((0, 0), Room::held),
    });
}

/// The exploration of [`explore_on`], its runs from `r`.
fn drive(
    r: &mut Runner<'_, '_, '_>,
    budget: ExploreBudget,
    reduction: Reduction,
    mut walk: Option<&mut Walk>,
    stop_on: StopOn,
) -> Exploration {
    let mut ex = Exploration {
        path_fuel: r.limits.fuel,
        ..Exploration::default()
    };
    let mut table: Vec<Continue> = Vec::new();
    let mut frontier = match (r.steer, stop_on) {
        (Steer::Sample { seed, deviations }, _) => {
            Frontier::Sample(Sampler::new(seed, deviations, false))
        }
        (Steer::Grow { seed, deviations }, _) => {
            Frontier::Sample(Sampler::new(seed, deviations, true))
        }
        (Steer::Enumerate, StopOn::Failure) if reduction == Reduction::None => {
            Frontier::Levels(Vec::new())
        }
        (Steer::Enumerate, _) => Frontier::Stack(Vec::new()),
    };
    let mut next = Some(Item {
        forced: Vec::new(),
        cost: 0,
        from: None,
    });
    let mut spent = 0u64;
    let levels = matches!(frontier, Frontier::Levels(_));
    let mut ticker = r.watch.map(Ticker::new);
    while let Some(item) = next.take().or_else(|| frontier.pop()) {
        if let Some(signal) = r.watch.and_then(Watch::stopped) {
            interrupt(&mut ex, signal, levels, r.shelf.room.as_deref());
            return ex;
        }
        if ex.paths == budget.paths {
            ex.exhausted = Some(Exhausted::Paths(budget.paths));
            return ex;
        }
        if spent >= budget.fuel {
            ex.exhausted = Some(Exhausted::Fuel(budget.fuel));
            return ex;
        }
        let sleep = match reduction {
            Reduction::SleepSets => {
                // Continuations at later points than the answer this path flipped were recorded
                // under answers it drops.
                if let Some(j) = item.forced.len().checked_sub(1) {
                    table.retain(|c| c.at <= j);
                }
                Some(&mut table)
            }
            Reduction::None => None,
        };
        let taken = r.take(&item, &frontier, sleep, walk.as_deref_mut());
        let Some(Visit {
            run:
                PathRun {
                    ran,
                    made,
                    paused,
                    weakly,
                    chained,
                    fixed,
                    classes,
                    fuel,
                    ..
                },
            home,
            ..
        }) = taken
        else {
            let signal = r
                .watch
                .and_then(Watch::stopped)
                .expect("a stop the run saw");
            interrupt(&mut ex, signal, levels, r.shelf.room.as_deref());
            return ex;
        };
        spent += fuel;
        let deviations = (made.iter().enumerate())
            .filter(|&(i, &a)| a && chained.binary_search(&i).is_err())
            .count();
        ex.deviations = ex.deviations.max(deviations);
        if let Some(rec) = &mut r.record {
            rec.push(PathRecord {
                forced: item.forced.clone(),
                made: made.clone(),
                run: match &ran {
                    Ran::Path(run) => Some(run.clone()),
                    Ran::Pruned => None,
                },
                fuel,
            });
        }
        match ran {
            Ran::Pruned => ex.pruned += 1,
            Ran::Path(run) => {
                ex.paths += 1;
                if stop_on == StopOn::Failure
                    && let RunResult::Outcome { outcome, .. } = &run
                    && !matches!(outcome, Outcome::Value(_))
                {
                    let setup = Setup {
                        explain: true,
                        ..Setup::of(Forced::Made(&made))
                    };
                    let explained =
                        (run_with(r.idx, r.prep, r.limits, setup).explained).unwrap_or_default();
                    ex.failed = Some(Failed {
                        coins: CoinPath::of(&made, &paused, &weakly),
                        run,
                        explained,
                    });
                    return ex;
                }
                let stop = match run {
                    RunResult::Violation(v) => Some(StopReason::Violation(v)),
                    RunResult::IllFormed(i) => Some(StopReason::IllFormed(i)),
                    RunResult::Inconclusive { limit, .. } => {
                        ex.inconclusive += 1;
                        ex.out_of_fuel += usize::from(limit == Limit::Fuel);
                        None
                    }
                    RunResult::Outcome { outcome, .. } => {
                        match ex.outcomes.iter_mut().find(|(o, ..)| *o == outcome) {
                            Some((_, n, _)) => *n += 1,
                            None => ex.outcomes.push((
                                outcome,
                                1,
                                CoinPath::of(&made, &paused, &weakly),
                            )),
                        }
                        None
                    }
                };
                if let Some(reason) = stop {
                    ex.stopped = Some(Stopped {
                        coins: CoinPath::of(&made, &paused, &weakly),
                        reason,
                    });
                    return ex;
                }
            }
        }
        let n = frontier.push_children(&item, made, &chained, fixed, home, &classes);
        r.owe(home, n);
        if let Some(t) = &mut ticker {
            t.tick(|elapsed| Progress {
                paths: ex.paths,
                elapsed,
                deviations: ex.deviations,
                inconclusive: ex.inconclusive,
                held: r.shelf.room.as_deref().map_or((0, 0), Room::held),
            });
        }
    }
    if let Frontier::Sample(s) = &frontier
        && s.spent()
    {
        ex.exhausted = Some(Exhausted::Sample(SPENT_AFTER));
    }
    ex
}

/// Runs an exploration's path `forced` from checkpoint `from`, a trail and the first answer at
/// which `forced` leaves the answers of the run it is the trail of, else from the start, taking
/// checkpoints in `room` when given one (`Snaps`), recording its choices' classes when
/// `classify` (from where it resumed); returns the run and the checkpoints its children resume
/// from: `from`'s trail up to that answer (`trail`), then its own. Its run is the one `run_with`
/// gives (`Checkpoint`). A checkpoint another thread took is copied under its lock and given
/// this thread's `prep` before it runs (`M::resumed`).
fn run_snapped<'r, 'p>(
    idx: &'r Index<'p>,
    prep: &'r Prepared<'p>,
    limits: Limits,
    forced: &[bool],
    from: Option<(&Trail<'r, 'p, 'r>, usize)>,
    room: Option<&Arc<Room>>,
    classify: bool,
) -> (Visit, Trail<'r, 'p, 'r>) {
    // Every checkpoint of the trail at or before the answer the path leaves it at shares this
    // path's answers; a later one has taken that answer the trail's way.
    let mut trail: Trail<'r, 'p, 'r> = (from.into_iter())
        .flat_map(|(t, leaves)| t.iter().take_while(move |c| c.at <= leaves))
        .cloned()
        .collect();
    let (mut m, mode, fuel) = match trail.last() {
        Some(k) => {
            let (m, mode) = k.resume(prep, forced, classify);
            (m, Ok(mode), k.left)
        }
        None => {
            let setup = Setup {
                classify,
                ..Setup::made(forced)
            };
            let (m, mode) = M::start(idx, prep, limits, setup);
            (m, mode, limits.fuel)
        }
    };
    let mut snaps = room.map(|room| Snaps::new(forced.len(), fuel, room.clone()));
    let r = mode.and_then(|mode| {
        m.run(mode, |m, mode| {
            if let Some(s) = &mut snaps {
                s.due(m, mode);
            }
        })
    });
    let skipped = trail.last().map(|c| limits.fuel - c.left);
    let taken = snaps.map_or_else(Vec::new, |s| s.taken);
    let n = taken.len();
    trail.extend(taken);
    let run = m.finish(r, limits);
    let visit = Visit {
        run,
        home: None,
        taken: n,
        skipped,
    };
    (visit, trail)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two coins, before and after each a loop that spends far more fuel than a copy of the
    /// run costs (`M::elements`).
    const SPUN: &str = "fn spin(n: usize) -> Unit { for i in 0usize..n { } }
fn main() -> Int {
    spin(300usize);
    let a = if coin() { 1 } else { 0 };
    spin(300usize);
    let b = if coin() { 2 } else { 0 };
    spin(300usize);
    a +% b
}
";

    /// A room for every checkpoint the tests' programs take.
    const ROOMY: usize = 1 << 30;

    /// `src`'s `main` explored depth first to its end, with `bytes` of checkpoints on `jobs`
    /// threads.
    fn counted(src: &str, bytes: usize, jobs: usize) -> (Vec<PathRecord>, ExploreCounts) {
        let an = crate::Analysis::new("snaps.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let budget = ExploreBudget {
            checkpoint_bytes: bytes,
            jobs,
            ..ExploreBudget::SMALL
        };
        let (ex, runs, counts) =
            explore_recorded(&idx, "main", Limits::DEFAULT, budget, StopOn::Violation);
        assert!(ex.exhaustive(), "{ex:?}");
        (runs, counts)
    }

    /// How many checkpoints the runs could take at most: one per answer from each run's forced
    /// prefix on, the first before its first own answer (`Snaps`).
    fn answers_past_prefix(runs: &[PathRecord]) -> usize {
        (runs.iter())
            .map(|r| r.made.len() - r.forced.len() + 1)
            .sum()
    }

    /// A sample's drawn paths, and a grown sample's, resume from the default path's checkpoints
    /// at or before their first deviation and keep none of their own: the same runs and result
    /// as from the start, on one thread or three, one trail held (decisions 8600, 8603, 8604).
    /// SPUN's `1,1` resumed past its first deviation would answer it `false`.
    #[test]
    fn a_drawn_path_resumes_from_the_default_paths_checkpoints() {
        let an = crate::Analysis::new("snaps.w", SPUN);
        let idx = an.accepted().expect("the program is accepted");
        let steers = [
            Steer::Sample {
                seed: 1,
                deviations: 2,
            },
            Steer::Grow {
                seed: 1,
                deviations: 2,
            },
        ];
        for steer in steers {
            let explore = |bytes, jobs| {
                let budget = ExploreBudget {
                    checkpoint_bytes: bytes,
                    jobs,
                    steer,
                    ..ExploreBudget::SMALL
                };
                explore_recorded(&idx, "main", Limits::DEFAULT, budget, StopOn::Violation)
            };
            let (ex, runs, _) = explore(0, 1);
            assert_eq!(runs.len(), 4, "{steer:?}: {runs:?}");
            for jobs in [1, 3] {
                let (ex2, runs2, on) = explore(ROOMY, jobs);
                assert_eq!(runs, runs2, "{steer:?}, {jobs} jobs");
                assert_eq!(
                    format!("{ex:?}"),
                    format!("{ex2:?}"),
                    "{steer:?}, {jobs} jobs"
                );
                // The default path's checkpoints are the only ones taken.
                assert_eq!(
                    (on.resumed, on.kept, on.taken),
                    (3, 1, answers_past_prefix(&runs[..1])),
                    "{steer:?}, {jobs} jobs: {on:?}"
                );
            }
        }
    }

    /// A drawn path keeps no trail of its own, even the one that ends the search, whose home
    /// no later step releases (`Shelf::run`): the default path's is the only one left. SPUN
    /// with its second coin's `true` halting, sampled and grown until the first failure; the
    /// path that halts resumes from the default path's checkpoints. tests/por.rs counts the
    /// same over the suites, which the mutation pass does not build.
    #[test]
    fn a_drawn_path_that_ends_the_search_keeps_no_trail() {
        let src = SPUN
            .replace("fn main() -> Int {", "fn main[f: Fatal]() -> Int {")
            .replace("{ 2 } else", "{ boom[f]() } else")
            + "fn boom[f: Fatal]() -> Int { with p = PanicIsFatal[f] { p.panic(\"b\") } }\n";
        let an = crate::Analysis::new("snaps.w", &src);
        let idx = an.accepted().expect("the program is accepted");
        for steer in [
            Steer::Sample {
                seed: 1,
                deviations: 2,
            },
            Steer::Grow {
                seed: 1,
                deviations: 2,
            },
        ] {
            let budget = ExploreBudget {
                checkpoint_bytes: ROOMY,
                jobs: 1,
                steer,
                ..ExploreBudget::SMALL
            };
            let (ex, runs, on) =
                explore_recorded(&idx, "main", Limits::DEFAULT, budget, StopOn::Failure);
            let failed = ex.failed.as_ref().map(|f| &f.run);
            assert!(
                matches!(failed, Some(RunResult::Outcome { outcome: Outcome::Halt(m), .. }) if m == "b"),
                "{steer:?}: {ex:?}"
            );
            assert!(
                runs.len() > 1 && on.resumed > 0,
                "{steer:?}: {runs:?} {on:?}"
            );
            assert_eq!(on.kept, 1, "{steer:?}: {on:?}");
        }
    }

    /// An exploration takes the steps its budget asks (`ExploreBudget::steps`, tests/steps.rs's
    /// plain reference): with a binary operator on two leaves in each loop's body, a fused turn
    /// takes that operator's three steps, so the checkpoint after the second coin, taken between
    /// turns once the run has paid for its copy (`Snaps::due`), holds other frames than on the
    /// plain machine and the room's peak differs. The paths, the checkpoints taken and resumed
    /// from and the fuel are the same.
    #[test]
    fn an_exploration_takes_the_steps_its_budget_asks() {
        let src = "fn spin(n: usize) -> Unit { for i in 0usize..n { let x = 1 +% 2; } }
fn main() -> Int {
    spin(300usize);
    let a = if coin() { 1 } else { 0 };
    let b = if coin() { 2 } else { 0 };
    spin(300usize);
    a +% b
}
";
        let an = crate::Analysis::new("steps.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let explore = |steps| {
            let budget = ExploreBudget {
                checkpoint_bytes: ROOMY,
                jobs: 1,
                steps,
                ..ExploreBudget::SMALL
            };
            explore_recorded(&idx, "main", Limits::DEFAULT, budget, StopOn::Violation)
        };
        let (ex, runs, plain) = explore(super::super::Steps::Plain);
        let (fused_ex, fused_runs, fused) = explore(super::super::Steps::Fused);
        assert_eq!(runs, fused_runs);
        assert_eq!(format!("{ex:?}"), format!("{fused_ex:?}"));
        let same = |c: &ExploreCounts| (c.taken, c.resumed, c.peak, c.fuel);
        assert_eq!(same(&plain), same(&fused));
        assert_ne!(plain.peak_bytes, fused.peak_bytes);
    }

    /// Checkpoints are taken, used and released, and change no path (the mutation pass of the
    /// checkpoints' landing, decisions 6540–6543: nothing printed showed any of it). Each of
    /// SPUN's four runs takes one per answer from its forced prefix on, the loop after each
    /// paying for the copy; every path after the first resumes from its parent's, so fewer
    /// steps run in all. Depth first, the most held at once is 5: the first run's three and
    /// the third run's two (its parent's trail is released once that run, its last child,
    /// has started; the second run's own is released at its end, having no child).
    #[test]
    fn a_path_resumes_from_its_parents_checkpoint() {
        let (runs, off) = counted(SPUN, 0, 1);
        let (runs_on, on) = counted(SPUN, ROOMY, 1);
        assert_eq!(runs, runs_on);
        let fuel: u64 = runs.iter().map(|r| r.fuel).sum();
        let none = ExploreCounts {
            fuel,
            by_worker: vec![4],
            ..Default::default()
        };
        assert_eq!(off, none);
        assert_eq!(runs.len(), 4);
        assert_eq!(on.taken, answers_past_prefix(&runs), "{on:?}");
        assert_eq!(
            (on.resumed, on.peak, on.kept, on.live),
            (3, 5, 0, 0),
            "{on:?}"
        );
        assert!(on.fuel < fuel, "{on:?}");
    }

    /// A run takes its first checkpoint at the step whose fuel pays for the copy: in SPUN's
    /// first loop, where each step costs a unit and the frames and slots stay put, the fuel
    /// it spent equals its elements there; later ones come one per answer.
    #[test]
    fn a_run_takes_a_checkpoint_once_its_steps_pay_for_it() {
        let (taken, at, spent, elements, _) = spun_alone();
        assert_eq!((taken, at), (3, vec![0, 1, 2]));
        assert_eq!(spent, elements);
    }

    /// A checkpoint taken while marked activations are live counts the `noalias` monitor's
    /// footprints (`Na::bytes`): `A-noalias-checkpoint-footprints` explored with checkpoints,
    /// where an estimate that subtracts or divides in place of adding or multiplying overflows
    /// or divides by zero (decision 7977). The corpus harness's exploration did not reach every
    /// such mutant.
    #[test]
    fn a_checkpoint_counts_the_noalias_footprints() {
        let src = include_str!("../../tests/corpus/accept/A-noalias-checkpoint-footprints.w");
        let (runs, _) = counted(src, ROOMY, 1);
        assert_eq!(runs.len(), 2);
    }

    /// SPUN's first run alone, from its start: the checkpoints it took, the answers made
    /// before each, the fuel spent at the first, the elements a copy cost at the first step
    /// whose fuel spent covered them (read by a run that takes none) and that checkpoint's
    /// bytes.
    fn spun_alone() -> (usize, Vec<usize>, u64, u64, usize) {
        let an = crate::Analysis::new("snaps.w", SPUN);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared::new(&idx, "main");
        let room = Arc::new(Room::new(ROOMY));
        let (visit, trail) =
            run_snapped(&idx, &prep, Limits::DEFAULT, &[], None, Some(&room), false);
        let at: Vec<usize> = trail.iter().map(|c| c.at).collect();
        let spent = Limits::DEFAULT.fuel - trail[0].left;
        let (mut m, mode) = M::start(&idx, &prep, Limits::DEFAULT, Setup::made(&[]));
        let mut elements = None;
        let r = mode.and_then(|mode| {
            m.run(mode, |m, _| {
                let e = m.elements();
                if elements.is_none() && Limits::DEFAULT.fuel - m.progress().1 >= e {
                    elements = Some(e);
                }
            })
        });
        m.finish(r, Limits::DEFAULT);
        let elements = elements.expect("the run spends that fuel");
        (visit.taken, at, spent, elements, trail[0].bytes())
    }

    /// A checkpoint costs the frames a copy copies, and a count per chunk of what the run holds:
    /// a run 200 frames deep takes none at an answer a few steps after its last, while a run
    /// holding 200 locals it does not write, shared chunk by chunk, takes one at every answer.
    /// (Writes cost the fuel of the steps that make them, so they pay for the chunks they copy.)
    #[test]
    fn a_checkpoint_costs_its_frames_and_a_count_per_chunk() {
        let coins = |locals: &str| {
            format!(
                "fn spin(n: usize) -> Unit {{ for i in 0usize..n {{ }} }}
fn coins() -> Int {{
    {locals}spin(300usize);
    let a = if coin() {{ 1 }} else {{ 0 }};
    spin(5usize);
    let b = if coin() {{ 2 }} else {{ 0 }};
    spin(5usize);
    let c = if coin() {{ 4 }} else {{ 0 }};
    a +% b +% c
}}
"
            )
        };
        let locals: String = (0..200).map(|i| format!("let x{i} = 0;\n    ")).collect();
        let deep = format!(
            "{}fn main() -> Int {{ {}coins(){} }}\n",
            coins(""),
            "0 +% (".repeat(200),
            ")".repeat(200)
        );
        let held = format!("{}fn main() -> Int {{ coins() }}\n", coins(&locals));
        for (src, cheap) in [(deep, false), (held, true)] {
            let (runs, on) = counted(&src, ROOMY, 1);
            assert_eq!(runs.len(), 8);
            assert_eq!(on.taken == answers_past_prefix(&runs), cheap, "{on:?}");
            assert_eq!(on.resumed, 7, "{on:?}");
        }
    }

    /// The race monitor's containers count in a copy's cost (`Hb::cost`): a clause runs 200
    /// two-branch `par`s, 400 strands each with a clock and a fork entry (the forks flat, at a
    /// count each), then writes 2500 bytes, each a shadow. The 300 steps before each of its
    /// coins pay for a copy, so the run takes a checkpoint at every answer, the coins' included;
    /// a cost that multiplied two of its containers' counts would outrun them (1029 elements
    /// against 91 at the coins, decision 13513), and the last coins would go unchecked.
    #[test]
    fn a_checkpoint_costs_the_race_monitors_strands_forks_and_shadows() {
        let src = "fn spin(n: usize) -> Unit { for i in 0usize..n { } }
effect E { tail op go() -> Unit; }
handler Far[th: Threads] for E shared cross {
    tail go() {
        for i in 0usize..200usize { par[th] j in 0..2 { () } };
        let bs: Array[2500] u8 = array_repeat(0u8, 2500usize);
        for j in 0usize..2500usize { let w = byte_put(array_view_mut(&mut bs), j, 1u8); () };
        spin(300usize);
        let a = coin();
        spin(300usize);
        let b = coin();
        spin(300usize);
        let c = coin();
        ()
    }
}
fn main[th: Threads]() -> Int { with s = Far[th] { s.go() }; 0 }
";
        let an = crate::Analysis::new("forks.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared::new(&idx, "main");
        let room = Arc::new(Room::new(ROOMY));
        let (_, trail) = run_snapped(&idx, &prep, Limits::DEFAULT, &[], None, Some(&room), false);
        let at: Vec<usize> = trail.iter().map(|c| c.at).collect();
        // The last answer a run of it reaches.
        let (mut m, mode) = M::start(&idx, &prep, Limits::DEFAULT, Setup::made(&[]));
        let mut last = 0;
        let r = mode.and_then(|mode| m.run(mode, |m, _| last = m.progress().0));
        m.finish(r, Limits::DEFAULT);
        // The `par`s answer their own choices before the coins; every answer is checkpointed,
        // the coins' after the 400 strands included.
        assert!(last > 3, "{at:?}");
        assert_eq!(at, (0..=last).collect::<Vec<_>>());
    }

    /// The checkpoint budget bounds the bytes held at once, and a checkpoint gives them back
    /// when dropped: with room for the first only, SPUN's first checkpoint is the only one, and
    /// every later path resumes from it, skipping the steps its run ran before it; with none,
    /// every path runs from its start.
    #[test]
    fn checkpoints_stay_within_their_budget() {
        let (_, _, spent, _, bytes) = spun_alone();
        let (runs, off) = counted(SPUN, 0, 1);
        let (runs_one, one) = counted(SPUN, bytes, 1);
        assert_eq!(runs, runs_one);
        let held = (one.taken, one.resumed, one.peak, one.kept, one.live);
        assert_eq!(held, (1, 3, 1, 0, 0), "{one:?}");
        assert_eq!(one.peak_bytes, bytes, "{one:?}");
        assert_eq!(off.fuel - one.fuel, 3 * spent, "{one:?}");
        assert_eq!((off.taken, off.resumed, off.peak), (0, 0, 0), "{off:?}");
    }

    /// The room admits a checkpoint only while the bytes held stay within it, counts what it
    /// holds and gives back what a dropped one held.
    #[test]
    fn the_room_admits_what_fits_and_counts_what_it_holds() {
        let room = Room::new(10);
        assert!(room.admit(6));
        assert!(!room.admit(5), "6 + 5 bytes pass a room of 10");
        assert_eq!(room.held(), (1, 6));
        assert!(room.admit(4));
        assert_eq!(room.held(), (2, 10));
        assert!(!room.admit(1));
        room.release(6);
        assert_eq!(room.held(), (1, 4));
        assert!(room.admit(3));
        assert_eq!(room.held(), (2, 7));
        let peak = (
            room.peak.load(Ordering::Relaxed),
            room.peak_bytes.load(Ordering::Relaxed),
        );
        assert_eq!(peak, (2, 10));
    }

    /// A coin after each of ten loops, each paying for a checkpoint, run alone with a room for
    /// its first three (`Snaps::due`): the first holds the 1000-element array, whose literal's
    /// operands are delivered in its frame's one turn (`M::fused`), so no step lies before it;
    /// each later one holds what its copy of the machine allocates and the chunks the run wrote
    /// since the one before. It takes them at answers 0, 1 and 2; at 3 the room is full, so it
    /// keeps every other one of its own, ending with its last (0 and 2), gives back what 1
    /// alone held, doubles its stride to 2, and finds the room still too full for 3; full again
    /// at 4, it keeps 2, which takes over the array's chunks from 0, strides 4 and takes 4;
    /// full again at 8, it keeps 4, which takes them over from 2, strides 8 and takes 8. The
    /// bytes held never pass the room, and the run never stops taking checkpoints.
    #[test]
    fn a_full_room_thins_a_runs_checkpoints_and_doubles_its_stride() {
        let zeros = vec!["0"; 1000].join(", ");
        let src = format!(
            "fn spin(n: usize) -> Unit {{ for i in 0usize..n {{ }} }}
fn main() -> Int {{
    let a: Array[1000] Int = [{zeros}];
    let n = 0;
    for i in 0usize..10usize {{
        spin(300usize);
        if coin() {{ n = n +% 1 }} else {{ n = n +% 2 }};
    }};
    n +% array_get(&a, 0usize)
}}
"
        );
        let an = crate::Analysis::new("stride.w", &src);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared::new(&idx, "main");
        let run = |room: &Arc<Room>| {
            let (_, trail) =
                run_snapped(&idx, &prep, Limits::DEFAULT, &[], None, Some(room), false);
            let at: Vec<usize> = trail.iter().map(|c| c.at).collect();
            let bytes: Vec<usize> = trail.iter().map(|c| c.bytes()).collect();
            (at, bytes, room.held())
        };
        let (at, bytes, _) = run(&Arc::new(Room::new(ROOMY)));
        assert_eq!(at, (0..=10).collect::<Vec<_>>());
        assert!(bytes[1..].iter().all(|&b| 2 * b < bytes[0]), "{bytes:?}");
        let fits = bytes[0] + bytes[1] + bytes[2];
        let room = Arc::new(Room::new(fits));
        let (at, held_bytes, held) = run(&room);
        assert_eq!(at, [4, 8], "{bytes:?} {held_bytes:?}");
        assert!(held_bytes[0] > 4 * held_bytes[1], "{held_bytes:?}");
        assert_eq!(held, (2, held_bytes.iter().sum()));
        assert!(room.peak_bytes.load(Ordering::Relaxed) <= fits);
        assert_eq!(
            room.held(),
            (0, 0),
            "every checkpoint dropped gives its bytes back"
        );
    }

    /// The harnesses' budget (`ExploreBudget::paths`, `SMALL`'s 32 MiB) has room for SPUN's
    /// checkpoints: its paths resume from them as with a room for every one.
    #[test]
    fn a_harness_budget_keeps_checkpoints() {
        let (_, roomy) = counted(SPUN, ROOMY, 1);
        let an = crate::Analysis::new("snaps.w", SPUN);
        let idx = an.accepted().expect("the program is accepted");
        let budget = ExploreBudget::paths(8);
        let (_, _, counts) =
            explore_recorded(&idx, "main", Limits::DEFAULT, budget, StopOn::Violation);
        assert_eq!(counts, roomy);
    }

    /// The most deviations of a path (`Exploration::deviations`, what a progress line and an
    /// interrupted search report) count its `true` answers that continue no `choice(n)` chain:
    /// a coin then `choice(3)` deviate at most twice (the coin's `true` and the choice's
    /// first), though the path that answers `false` then 2 makes three answers.
    #[test]
    fn a_paths_deviations_are_its_true_answers_outside_a_chain() {
        let src =
            "fn main() -> Int { let a = coin(); let b = choice(3); if a { b } else { b +% 3 } }\n";
        let an = crate::Analysis::new("chain.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let budget = ExploreBudget::paths(16);
        let ex = explore(&idx, "main", Limits::DEFAULT, budget, Reduction::None, None);
        assert!(ex.exhaustive(), "{ex:?}");
        assert_eq!((ex.paths, ex.deviations), (6, 2), "{ex:?}");
    }

    /// Three coins, a loop after each, make the first run three children: with three workers,
    /// each runs one, and every path after the first resumes from a checkpoint, whichever
    /// worker took it (the shelf every worker reads; decision 6543 kept checkpoints per
    /// worker, so two of the three ran from the start); every trail is released by the end.
    #[test]
    fn each_worker_runs_a_path_when_the_frontier_holds_one_for_each() {
        let src = "fn spin(n: usize) -> Unit { for i in 0usize..n { } }
fn main() -> Int {
    spin(300usize);
    let a = if coin() { 1 } else { 0 };
    spin(300usize);
    let b = if coin() { 2 } else { 0 };
    spin(300usize);
    let c = if coin() { 4 } else { 0 };
    spin(300usize);
    a +% b +% c
}
";
        let (runs, _) = counted(src, 0, 1);
        let (runs_on, on) = counted(src, ROOMY, 3);
        assert_eq!(runs, runs_on);
        assert_eq!(on.by_worker.len(), 3);
        assert!(on.by_worker.iter().all(|&n| n > 0), "{on:?}");
        assert_eq!(on.by_worker.iter().sum::<usize>(), runs.len(), "{on:?}");
        assert_eq!(on.resumed, runs.len() - 1, "{on:?}");
        assert_eq!((on.kept, on.live), (0, 0), "{on:?}");
    }

    /// The harnesses' budget is the paths they ask for, not `SMALL`'s: three coins make eight
    /// paths, of which `ExploreBudget::paths(2)` runs two and reports the path budget spent (the
    /// round gate's mutants-diff, 2026-11-09: with the field dropped every corpus, std and
    /// generator exploration ran up to 4096 paths and only timed out).
    #[test]
    fn a_harness_budget_runs_the_paths_it_names() {
        let src = "fn main() -> Int {
    let a = if coin() { 1 } else { 0 };
    let b = if coin() { 2 } else { 0 };
    let c = if coin() { 4 } else { 0 };
    a +% b +% c
}
";
        let an = crate::Analysis::new("coins.w", src);
        let idx = an.accepted().expect("the coins are accepted");
        let ex = explore(
            &idx,
            "main",
            Limits::DEFAULT,
            ExploreBudget::paths(2),
            Reduction::None,
            None,
        );
        assert_eq!(ex.paths, 2);
        assert!(
            matches!(ex.exhausted, Some(Exhausted::Paths(2))),
            "{:?}",
            ex.exhausted
        );
    }
}
