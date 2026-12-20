//! A round's instance checks run ahead on worker threads (`Pool`), each over a checker and an
//! index of its own and a fork of the round's `View`; the driver takes each check back in the
//! round's own order and adopts it only where every read it made reads the same at that point
//! of the order (`View::adopt`), checking it itself otherwise (`Driver::fresh_check`). So a run
//! is the sequential one at any thread count: which checks run where changes, never what any
//! check reads or the order in which the driver settles them.

use std::collections::VecDeque;
use std::sync::{Arc, Condvar, LazyLock, Mutex, MutexGuard, PoisonError};

use super::*;
use driver::UnitCheck;

/// The variable naming how many threads a check runs its instance checks on (docs/commands.md).
const SWITCH: &str = "WEIR_CHECK_THREADS";

/// How many threads a program's check runs its rounds' instance checks on (`Driver::run`):
/// `WEIR_CHECK_THREADS` when it is a positive number, else the threads the process may run on;
/// one in the playground's wasm engine, which has no threads.
pub(in crate::check) static THREADS: LazyLock<usize> = LazyLock::new(|| {
    if cfg!(target_family = "wasm") {
        return 1;
    }
    let set = std::env::var(SWITCH).ok().and_then(|v| v.parse().ok());
    set.filter(|&n: &usize| n > 0).unwrap_or_else(|| {
        std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
    })
});

/// What a worker builds its checker from: the program and what the driver's index and checker
/// share of it, each a function of the program alone.
#[derive(Clone)]
pub(in crate::check) struct Setup<'p> {
    pub(in crate::check) prog: &'p Program,
    pub(in crate::check) live: Arc<Liveness>,
    pub(in crate::check) expansive: Arc<[ExpansiveUse]>,
    pub(in crate::check) divergence: Arc<Divergence>,
    pub(in crate::check) cancel: Option<&'p AtomicBool>,
}

/// One instance check offered to the workers: instance `id` of `unit`, over a fork of `base`,
/// the round's view.
pub(in crate::check) struct Job<'p> {
    pub(in crate::check) id: usize,
    pub(in crate::check) unit: Unit<'p>,
    pub(in crate::check) base: Arc<View<'p>>,
}

/// The checks offered and not yet taken back: those no worker has started, in the order
/// offered, those running, and those done, by instance; and the drop-glue memo's entries the
/// driver's view made this round since its fork, in order (`learn`).
struct State<'p> {
    queued: VecDeque<Job<'p>>,
    running: FxSet<usize>,
    done: FxMap<usize, std::thread::Result<UnitCheck<'p>>>,
    learnt: Vec<(&'p str, GlueRegions)>,
    stop: bool,
}

struct Shared<'p> {
    state: Mutex<State<'p>>,
    /// Told when a check is queued or the pool stops.
    queued: Condvar,
    /// Told when a check is done.
    done: Condvar,
}

impl<'p> Shared<'p> {
    fn lock(&self) -> MutexGuard<'_, State<'p>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The next queued check, once there is one; `None` once the pool stops.
    fn next(&self) -> Option<Job<'p>> {
        let mut s = self.lock();
        loop {
            if s.stop {
                return None;
            }
            if let Some(job) = s.queued.pop_front() {
                s.running.insert(job.id);
                return Some(job);
            }
            s = self.queued.wait(s).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// The entries `learn` gave since the first `from`, which then counts them.
    fn learnt(&self, from: &mut usize) -> Vec<(&'p str, GlueRegions)> {
        let s = self.lock();
        let new = s.learnt.get(*from..).unwrap_or_default().to_vec();
        *from = s.learnt.len();
        new
    }

    fn finish(&self, id: usize, got: std::thread::Result<UnitCheck<'p>>) {
        let mut s = self.lock();
        s.running.remove(&id);
        s.done.insert(id, got);
        self.done.notify_all();
    }
}

/// The worker threads of one run, started as checks queue up, stopped when dropped.
pub(in crate::check) struct Pool<'scope, 'env, 'p: 'scope> {
    scope: &'scope std::thread::Scope<'scope, 'env>,
    shared: Arc<Shared<'p>>,
    /// The workers started, and how many more may start.
    started: usize,
    room: usize,
    /// What they start from, made at the first start.
    setup: Option<Setup<'p>>,
}

impl<'scope, 'env, 'p: 'scope> Pool<'scope, 'env, 'p> {
    /// A pool of `workers` threads in `scope`, none started yet.
    pub(in crate::check) fn new(
        scope: &'scope std::thread::Scope<'scope, 'env>,
        workers: usize,
    ) -> Self {
        let state = State {
            queued: VecDeque::new(),
            running: FxSet::default(),
            done: FxMap::default(),
            learnt: Vec::new(),
            stop: false,
        };
        Pool {
            scope,
            shared: Arc::new(Shared {
                state: Mutex::new(state),
                queued: Condvar::new(),
                done: Condvar::new(),
            }),
            started: 0,
            room: workers,
            setup: None,
        }
    }

    /// Queues `job`, starting a worker from `setup` if two checks wait for each started then, at
    /// most the pool's: a run with few checks at a time starts few, each building an index of
    /// its own (the driver takes back a check no worker started and runs it itself). An offer
    /// adds one waiting check, so it starts one worker at most.
    #[expect(
        clippy::disallowed_methods,
        reason = "a pool is made only where `threads` is above one, never in the playground's wasm engine"
    )]
    pub(in crate::check) fn offer(&mut self, job: Job<'p>, setup: impl FnOnce() -> Setup<'p>) {
        let waiting = {
            let mut s = self.shared.lock();
            s.queued.push_back(job);
            s.queued.len()
        };
        self.shared.queued.notify_one();
        if self.room == 0 || 2 * (self.started + 1) > waiting {
            return;
        }
        let setup = self.setup.get_or_insert_with(setup).clone();
        let shared = Arc::clone(&self.shared);
        // A worker that cannot start leaves its share to the others and the driver.
        let _ = std::thread::Builder::new()
            .name("weir-check".into())
            .stack_size(crate::STACK_BYTES)
            .spawn_scoped(self.scope, move || work(&shared, setup));
        self.room -= 1;
        self.started += 1;
    }

    /// A round's view is forked for the workers: no entry of the drop-glue memo is learnt since.
    pub(in crate::check) fn forked(&self) {
        self.shared.lock().learnt.clear();
    }

    /// The driver's view made these entries of the drop-glue memo, taking back a check: each
    /// worker takes them before its next check, so that each reads the memo as near as may be
    /// to how the checks before it in the round's order leave it.
    pub(in crate::check) fn learn(
        &self,
        entries: impl IntoIterator<Item = (&'p str, GlueRegions)>,
    ) {
        self.shared.lock().learnt.extend(entries);
    }

    /// The workers started.
    #[cfg(test)]
    pub(in crate::check) fn started(&self) -> usize {
        self.started
    }

    /// Instance `id`'s check offered this round, taken back: `None` when no worker started it,
    /// which leaves it to the driver; else, once done, what it gave or the panic it ended in.
    pub(in crate::check) fn take(&self, id: usize) -> Option<std::thread::Result<UnitCheck<'p>>> {
        let mut s = self.shared.lock();
        if let Some(i) = s.queued.iter().position(|j| j.id == id) {
            s.queued.remove(i);
            return None;
        }
        loop {
            if let Some(got) = s.done.remove(&id) {
                return Some(got);
            }
            if !s.running.contains(&id) {
                return None;
            }
            s = self
                .shared
                .done
                .wait(s)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }
}

impl<'scope, 'env, 'p: 'scope> Drop for Pool<'scope, 'env, 'p> {
    fn drop(&mut self) {
        let mut s = self.shared.lock();
        s.stop = true;
        s.queued.clear();
        drop(s);
        self.shared.queued.notify_all();
    }
}

/// A worker: checks each job over a fork of its round's view, kept from one job of the round
/// to the next with the drop-glue memo it fills and the entries the driver's made (`learn`),
/// until the pool stops or a check panics. A cancelled check (`Checker::poll_cancel`) ends in a
/// panic too, which the driver resumes.
fn work<'p>(shared: &Shared<'p>, setup: Setup<'p>) {
    let idx = Index::with_parts(setup.prog, Some(setup.expansive), Some(setup.divergence));
    let mut c = Checker::instances(idx, setup.live, None, setup.cancel);
    let mut round: Option<Arc<View<'p>>> = None;
    let mut view = View::default();
    let mut learnt = 0;
    while let Some(job) = shared.next() {
        let (id, unit) = (job.id, job.unit);
        // A job taken is finished, whatever it ends in: the driver waits for it.
        let check = || {
            if !round.as_ref().is_some_and(|r| Arc::ptr_eq(r, &job.base)) {
                view = job.base.fork();
                round = Some(job.base);
                learnt = 0;
            }
            for (s, g) in shared.learnt(&mut learnt) {
                view.learn(s, g);
            }
            c.check_instance(unit, id, &mut view)
        };
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check));
        let failed = got.is_err();
        shared.finish(id, got);
        if failed {
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "fn f(x: Int) -> Int { x +% 1 }\nfn main() -> Int { f(1) }";

    fn program(src: &str) -> Program {
        crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses")
    }

    /// A job of `main` numbered `id`, over `base`.
    fn job<'p>(id: usize, base: &Arc<View<'p>>) -> Job<'p> {
        Job {
            id,
            unit: Unit::Fn("main"),
            base: Arc::clone(base),
        }
    }

    /// Workers start from the pool's setup, made at the first start, only while two checks wait
    /// for each one started, up to the pool's threads (`Pool::offer`): offered checks one after
    /// another with none taken, a pool of three starts its first at the second, its second at
    /// the fourth and its third at the sixth.
    #[test]
    fn a_pool_starts_a_worker_for_each_two_waiting_checks() {
        let prog = program(SRC);
        let (d, _) = driver::Driver::check_program(&prog, None);
        let made = std::cell::Cell::new(0);
        std::thread::scope(|s| {
            let mut pool = Pool::new(s, 3);
            // The workers started leave the queue as it is.
            pool.shared.lock().stop = true;
            let base = Arc::new(View::default());
            let started: Vec<(usize, usize)> = (0..9)
                .map(|id| {
                    pool.offer(job(id, &base), || {
                        made.set(made.get() + 1);
                        d.setup()
                    });
                    (pool.started, made.get())
                })
                .collect();
            let want = [0, 1, 1, 2, 2, 3, 3, 3, 3].map(|n| (n, usize::from(n > 0)));
            assert_eq!(started, want, "(workers, setups) after each offer");
        });
    }

    /// A check taken back that no worker started leaves the others queued, and one a worker runs
    /// is waited for (`Pool::take`): taking the second of three queued checks leaves the first
    /// and the third, and taking the first once a worker runs it gives what it ends in.
    #[test]
    fn a_check_taken_back_is_unqueued_or_waited_for() {
        std::thread::scope(|s| {
            let mut pool = Pool::new(s, 0);
            let base = Arc::new(View::default());
            for id in 0..3 {
                pool.offer(job(id, &base), || unreachable!("a pool of no threads"));
            }
            let queued = |pool: &Pool<'_, '_, '_>| -> Vec<usize> {
                pool.shared.lock().queued.iter().map(|j| j.id).collect()
            };
            assert!(pool.take(1).is_none());
            assert_eq!(queued(&pool), [0, 2]);
            // As a worker takes it, ending a while later.
            assert_eq!(pool.shared.next().map(|j| j.id), Some(0));
            let shared = Arc::clone(&pool.shared);
            s.spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(50));
                shared.finish(0, Err(Box::new("ended")));
            });
            assert!(
                pool.take(0).is_some_and(|got| got.is_err()),
                "not waited for"
            );
            assert_eq!(queued(&pool), [2]);
        });
    }

    /// A worker checks a job over a fork of its round's view (`work`): `main`'s job over the
    /// driver's view after its check reads `f`'s summary as published there, so the driver
    /// adopts it.
    #[test]
    fn a_worker_checks_a_job_over_its_rounds_view() {
        let prog = program(SRC);
        let (d, diags) = driver::Driver::check_program(&prog, None);
        assert!(diags.is_empty(), "{diags:?}");
        let id = d
            .view
            .instance_of(Unit::Fn("main"))
            .expect("main's instance");
        let got = std::thread::scope(|s| {
            let pool = Pool::new(s, 0);
            let base = Arc::new(d.view.fork());
            pool.shared.lock().queued.push_back(job(id, &base));
            let (shared, setup) = (Arc::clone(&pool.shared), d.setup());
            s.spawn(move || work(&shared, setup));
            let mut state = pool.shared.lock();
            let got = loop {
                if let Some(got) = state.done.remove(&id) {
                    break got;
                }
                state = (pool.shared.done.wait(state)).unwrap_or_else(PoisonError::into_inner);
            };
            drop(state);
            got
        });
        let check = got.unwrap_or_else(|_| panic!("the worker's check panicked"));
        assert!(d.view.fork().adopt(&check.reads), "not the driver's check");
    }

    /// A check runs its instance checks on `WEIR_CHECK_THREADS` threads when that is a positive
    /// number, else on every thread the process may run on (docs/commands.md), and `main` tunes
    /// the allocator for that count (`check::threads`, `Command::threads`).
    #[test]
    fn a_check_runs_on_its_switchs_threads_or_the_hosts() {
        let set = (std::env::var(SWITCH).ok())
            .and_then(|v| v.parse().ok())
            .filter(|&n: &usize| n > 0);
        let host = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        assert_eq!(crate::check::threads(), set.unwrap_or(host));
    }

    /// The drop-glue entries the driver's view makes after a round's fork reach a worker once
    /// each, in order, and the next round's fork starts them afresh (`Pool::learn`,
    /// `Pool::forked`, `Shared::learnt`): so a worker reads the memo as near as may be to how the
    /// checks before its own in the round's order leave it.
    #[test]
    fn a_worker_learns_each_entry_the_driver_made_since_its_rounds_fork_once() {
        std::thread::scope(|s| {
            let pool = Pool::new(s, 2);
            let learnt = |from: &mut usize| -> Vec<&str> {
                (pool.shared.learnt(from).into_iter())
                    .map(|(n, _)| n)
                    .collect()
            };
            let entry = |n| (n, GlueRegions::default());
            pool.forked();
            pool.learn([entry("A"), entry("B")]);
            let mut from = 0;
            assert_eq!(learnt(&mut from), ["A", "B"]);
            pool.learn([entry("C")]);
            assert_eq!(learnt(&mut from), ["C"]);
            assert!(learnt(&mut from).is_empty());
            pool.forked();
            pool.learn([entry("D")]);
            assert_eq!(learnt(&mut 0), ["D"]);
        });
    }
}
