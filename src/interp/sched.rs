//! The scheduler: simulated threads of a `par`, their parking and switching, and preemption at
//! scheduling points.

use super::desc::Ask;
use super::*;

/// A simulated thread of a `par`: its own frame stack. The running one's stack is `M::k`.
#[derive(Clone)]
pub(super) struct Sim<'p> {
    pub(super) k: Stack<'p>,
    pub(super) mode: Option<Mode<'p>>,
    pub(super) thread: Thread,
    pub(super) strand: Run,
    pub(super) state: SimState,
    /// Whether it began, or begins at a `slot_next` (`Block::begins_at_next`): a thread beside a
    /// row of yielding tasks is handed the run only then (`M::next_beside`).
    pub(super) asks: bool,
    /// Its `M::point` while it is parked.
    pub(super) point: Option<&'p Expr>,
    /// The CPUs it may run on, bit `i` for CPU `i` of the machine's two (`M::threads_op`).
    pub(super) cpus: u8,
}

/// Every CPU of the interpreter's machine.
pub(super) const CPUS: u8 = 0b11;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SimState {
    Running,
    Ready,
    /// In `slot_next` on table `.0` with none ready and some running.
    SlotNext(Id),
    /// Waiting to acquire mutex `.0` in `Lock.with_lock`.
    MutexWait(Id),
    /// At the end of its branch of group `.0`, which other branches have not finished.
    Join(Id),
    /// Waiting in `slot_reap` on table `.0` until one of its in-flight ops is enabled.
    ReapWait(Id),
    /// Waiting in `sys_run`, or `sys_run_in` on table `.0`, until its op is enabled (`enabled_on`)
    /// or its deadline on the device clock, if it has one, falls due (`due`): it sleeps then, a
    /// positive `op_timeout` for nothing else (`Ask::sleep`). Under `sys_run_in` a cancel
    /// requested on the table ends it too.
    DeviceWait(Option<Id>, Ask),
    Done,
}

impl SimState {
    /// Whether the thread waits for a deadline (`M::sleepers`).
    fn sleeps(self) -> bool {
        matches!(self, SimState::DeviceWait(_, ask) if ask.until.is_some() || ask.child)
    }
}

/// The branches of one `par`.
#[derive(Clone)]
pub(super) struct ParGroup {
    pub(super) left: usize,
    pub(super) parent: usize,
    pub(super) parent_strand: Run,
    pub(super) strands: Vec<usize>,
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    pub(super) fn set_thread(&mut self, t: Thread) {
        if t != self.thread {
            step!(
                self,
                StepKind::Thread {
                    from: self.thread,
                    to: t,
                }
            );
            self.thread = t;
        }
    }

    pub(super) fn fresh_thread(&mut self) -> Thread {
        self.threads += 1;
        self.threads
    }

    /// Blocks the running simulated thread in `state`; once it allows, the call being evaluated
    /// (a blocked built-in or `Lock.with_lock`) is evaluated again under `env`.
    pub(super) fn block_on(&mut self, state: SimState, env: Env<'p>) -> R<Mode<'p>> {
        let e = self.cur_expr.expect("a call is being evaluated");
        self.block_with(state, Mode::Eval(e, env))
    }

    /// Blocks the running simulated thread in `state`; it goes on with `mode` once that allows.
    pub(super) fn block_with(&mut self, state: SimState, mode: Mode<'p>) -> R<Mode<'p>> {
        self.park_current(Some(mode), state);
        self.reschedule()
    }

    /// Saves the running simulated thread, which resumes with `mode` once `state` allows.
    fn park_current(&mut self, mode: Option<Mode<'p>>, state: SimState) {
        let cur = self.cur_sim;
        debug_assert!(self.owing.is_none(), "a thread parked owing frees");
        if !matches!(state, SimState::Ready) {
            self.sims.note_write(cur);
        }
        if state.sleeps() {
            self.sleepers[0] += 1;
        }
        let s = self.sims.raw_mut(cur);
        s.k = std::mem::take(&mut self.k);
        s.mode = mode;
        s.state = state;
        s.thread = self.thread;
        s.strand = self.hb.here();
        s.point = self.point;
    }

    fn load(&mut self, j: usize) -> Mode<'p> {
        let (slept, woke) = (self.log).unrecorded(|| match self.sims[j].state {
            state @ SimState::DeviceWait(t, ask) => {
                let ends =
                    (self.ends_at(ask)).filter(|_| !self.enabled_on(ask) && !self.cancelled(t));
                let woke = ends.filter(|&u| self.due(j, u));
                (state.sleeps(), woke.map(|until| (j, until)))
            }
            _ => (false, None),
        });
        if woke.is_some() {
            self.woke = woke;
        }
        if slept {
            self.sleepers[0] -= 1;
        }
        let s = self.sims.raw_mut(j);
        self.k = std::mem::take(&mut s.k);
        let mode = s.mode.take().expect("a parked simulated thread has a mode");
        s.state = SimState::Running;
        s.asks = true;
        let (t, strand) = (s.thread, s.strand);
        self.point = s.point;
        self.cur_sim = j;
        self.hb.load(strand);
        self.set_thread(t);
        mode
    }

    pub(super) fn runnable(&self, j: usize) -> bool {
        match self.sims[j].state {
            SimState::Ready => true,
            SimState::SlotNext(t) => {
                let table = self.tables[t].view();
                !table.ready.is_empty()
                    || table.running_count(self.sims.len()) == 0
                    || self.lands_any(t)
            }
            SimState::MutexWait(m) => self.mutexes[m].holder.is_none(),
            SimState::Join(g) => self.groups[g].left == 0,
            SimState::ReapWait(t) => {
                self.reaps_now(t) || self.reaps_timer(t) && !self.others_run(j)
            }
            SimState::DeviceWait(t, ask) => {
                self.cancelled(t)
                    || self.enabled_on(ask)
                    || self.ends_at(ask).is_some_and(|u| self.due(j, u))
            }
            SimState::Running | SimState::Done => false,
        }
    }

    /// Whether a call under `sys_run_in` on table `t` has a cancel request to end it.
    fn cancelled(&self, t: Option<Id>) -> bool {
        t.is_some_and(|t| self.tables[t].view().blocking.get().cancel)
    }

    /// Whether thread `j`'s sleep until `until` is over: no thread but sleepers can run, and no
    /// sleeper's deadline nor timer's in flight comes first (§4 *Device clock*). The scheduler's
    /// clock is virtual, so time passes only when nothing else can happen, and sleepers and
    /// timers fall due in deadline order.
    pub(super) fn due(&self, j: usize, until: i64) -> bool {
        !self.others_run(j)
            && self.next_wake().is_none_or(|w| until <= w)
            && self.next_timer().is_none_or(|d| until <= d)
    }

    /// Whether a thread waiting in `slot_reap` of table `t` can go on whatever the others do: an
    /// entry completes now, or a sibling completed the last one (`slot_reap` then answers 0 rather
    /// than waiting on a table nothing can complete, decision 3792). A timer only where the table
    /// is idle: its tasks go before time passes.
    fn reaps_now(&self, t: Id) -> bool {
        let p = self.tables[t].view();
        let inflight = p.inflight.get();
        if inflight.is_empty() {
            return true;
        }
        let wake = self.next_wake();
        let idle = p.ready.is_empty() && p.running_count(self.sims.len()) == 0;
        (inflight.iter())
            .any(|e| self.ready_at(t, e, wake).is_some() && (idle || !self.takes_time(t, e)))
    }

    /// Whether an entry of table `t` completes that `reaps_now` holds back.
    fn reaps_timer(&self, t: Id) -> bool {
        let wake = self.next_wake();
        let inflight = self.tables[t].view().inflight.get();
        inflight.iter().any(|e| self.ready_at(t, e, wake).is_some())
    }

    /// Whether the running thread's `slot_reap` of table `t` may complete a timer (§4 *device*):
    /// the table is idle, or no other thread can go on.
    pub(super) fn time_may_pass(&self, t: Id) -> bool {
        let p = self.tables[t].view();
        p.ready.is_empty() && p.running_count(self.sims.len()) == 0 || !self.others_run(self.cur_sim)
    }

    /// Whether a thread other than `j` can run that is not waiting for time to pass: a sleeper
    /// whose cancel was requested, or whose op was enabled, can.
    pub(super) fn others_run(&self, j: usize) -> bool {
        let mut idle = None;
        (0..self.sims.len()).any(|i| {
            i != j
                && match self.sims[i].state {
                    SimState::Running => true,
                    SimState::DeviceWait(t, ask) => self.cancelled(t) || self.enabled_on(ask),
                    SimState::ReapWait(t) => self.reaps_now(t),
                    _ => self.runnable_probe(i, &mut idle),
                }
        })
    }

    /// `runnable(j)`, reusing `idle`'s answer for a thread in `slot_next` on the same table:
    /// idle executor threads wait on one table, whose answer costs a pass over the threads.
    fn runnable_probe(&self, j: usize, idle: &mut Option<(Id, bool)>) -> bool {
        match (self.sims[j].state, *idle) {
            (SimState::SlotNext(t), Some((u, r))) if u == t => r,
            (SimState::SlotNext(t), _) => {
                let r = self.runnable(j);
                *idle = Some((t, r));
                r
            }
            _ => self.runnable(j),
        }
    }

    /// The earliest deadline of a sleeper that nothing else lets go on.
    pub(super) fn next_wake(&self) -> Option<i64> {
        if self.sleepers[0] == 0 {
            return None;
        }
        (0..self.sims.len())
            .filter_map(|i| match self.sims[i].state {
                SimState::DeviceWait(t, ask) if !self.cancelled(t) => {
                    self.ends_at(ask).filter(|_| !self.enabled_on(ask))
                }
                _ => None,
            })
            .min()
    }

    /// The simulated threads other than the running one that could run now, in order, each
    /// passed to `f` until it answers `false`. Which ones are runnable is the scheduler's
    /// question, not an access of the running transition (`Log::unrecorded`); choices and
    /// `end_transition` leave the answer unchanged.
    fn each_runnable_other(&self, mut f: impl FnMut(usize) -> bool) {
        let mut idle = None;
        (self.log).unrecorded(|| {
            for j in 0..self.sims.len() {
                if j != self.cur_sim && self.runnable_probe(j, &mut idle) && !f(j) {
                    break;
                }
            }
        })
    }

    /// How many threads `each_runnable_other` passes.
    fn runnable_count(&self) -> usize {
        let mut n = 0;
        self.each_runnable_other(|_| {
            n += 1;
            true
        });
        n
    }

    /// The `i`th thread `each_runnable_other` passes.
    fn runnable_nth(&self, i: usize) -> usize {
        let (mut k, mut found) = (0, None);
        self.each_runnable_other(|j| {
            if k == i {
                found = Some(j);
            }
            k += 1;
            found.is_none()
        });
        found.expect("a runnable thread")
    }

    /// Hands over to another runnable thread, the last unless a choice picks an earlier one;
    /// with none, the run ends `inconclusive deadlock`.
    fn reschedule(&mut self) -> R<Mode<'p>> {
        let me = self.cur_sim;
        // Only time would let one go on: a child of the host's gets that time for itself first.
        if self.is_hosted() && !(self.log).unrecorded(|| self.others_run(usize::MAX)) {
            let next = [self.next_wake(), self.next_timer()];
            self.host_first(None, next.into_iter().flatten().min());
        }
        let mut n = self.runnable_count();
        // A timer that readies the thread that just blocked is the last that falls due now.
        while n == 0 && !(self.log).unrecorded(|| self.runnable(me)) && self.fire_timer()? {
            n = self.runnable_count();
        }
        self.end_transition();
        if n == 0 {
            // A timer the device completed may have readied the thread that just blocked.
            if (self.log).unrecorded(|| self.runnable(me)) {
                self.check_awake(me)?;
                return Ok(self.load(me));
            }
            return Err(Stop::Limit(Limit::Deadlock));
        }
        let i = self.pick(Choice::Schedule, n);
        let pick = self.runnable_nth(i);
        self.check_awake(pick)?;
        Ok(self.load(pick))
    }

    /// A scheduling point inside a `par`: the scheduler may preempt the running thread for
    /// one of the runnable others, or (the chain's last option) keep it running. Frees the step
    /// owes run first, as the step did before it got here (`M::drain`).
    pub(super) fn yield_point(&mut self, mode: Mode<'p>) -> R<Mode<'p>> {
        if let Some(o) = self.owing.take() {
            return self.drain(o, Freed::Yield(mode));
        }
        if self.sims.len() < 2 || !self.can_choose(Choice::Preempt) {
            return Ok(mode);
        }
        let n = self.runnable_count();
        if n == 0 {
            return Ok(mode);
        }
        let at = self.made.len();
        self.end_transition();
        let i = self.pick(Choice::Preempt, n + 1);
        if i == n {
            if let Some(s) = &mut *self.sleep {
                s.start_continue(at);
            }
            return Ok(mode);
        }
        let j = self.runnable_nth(i);
        self.check_awake(j)?;
        let cur = self.cur_sim;
        if let Some(s) = &mut *self.sleep {
            s.switch_from(at, cur);
        }
        self.park_current(Some(mode), SimState::Ready);
        Ok(self.load(j))
    }

    /// The next thread that can run, in the order they were made and round, but for those that
    /// wait for a continuation of table `t`, as the running one could, and for a branch that has
    /// not begun and asks the scheduler for nothing first (`Sim::asks`): the one it gives way to
    /// (`before_next`, `before_reap`). Such a branch might never give the run back, and what it waits for,
    /// spinning, be a task of `t`.
    pub(super) fn next_beside(&self, t: Id) -> Option<usize> {
        let (cur, n) = (self.cur_sim, self.sims.len());
        (self.log).unrecorded(|| {
            (1..n).map(|i| (cur + i) % n).find(|&j| {
                let s = &self.sims[j];
                s.asks && !matches!(s.state, SimState::SlotNext(u) if u == t) && self.runnable(j)
            })
        })
    }

    /// The running thread, in a `slot_next` or `slot_reap`, hands over to thread `j` without a
    /// choice (`before_next`, `before_reap`). It finds what it asks for again and again, so it
    /// would never wait, and `j` never run. It goes on as any thread that waits in `state`.
    pub(super) fn give_way(&mut self, j: usize, state: SimState, env: Env<'p>) -> R<Mode<'p>> {
        self.end_transition();
        self.check_awake(j)?;
        let e = self.cur_expr.expect("a call is being evaluated");
        self.park_current(Some(Mode::Eval(e, env)), state);
        Ok(self.load(j))
    }

    /// Ends the running transition for the sleep sets: its footprint wakes or joins sleepers.
    pub(super) fn end_transition(&mut self) {
        let sleep = &mut *self.sleep;
        self.log.end(|fp| {
            if let Some(s) = sleep {
                s.end(fp);
            }
        });
    }

    /// Prunes the run when thread `j` is switched to while asleep: an equivalent schedule ran.
    fn check_awake(&self, j: usize) -> R<()> {
        match &*self.sleep {
            Some(s) if s.is_asleep(j) => Err(Stop::Pruned),
            _ => Ok(()),
        }
    }

    /// `par[th] i in 0..n { b }` once its width `n` is known: branch 0 runs on this stack above
    /// the join, the others on threads of their own, one per index; a width below 1 runs none,
    /// and one above `MAX_PAR_BRANCHES` ends the run (`Limit::Threads`). Every branch exists
    /// before any takes a step, so which one runs first is a scheduling point (core.md §4
    /// *preemption*): a branch's other transitions each end at a point, but without this one
    /// branch 0's first would run before every other branch's, as OS threads do not promise.
    pub(super) fn par(
        &mut self,
        th: Id,
        var: &'p str,
        width: Value<'p>,
        body: &'p Block,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        if !matches!(&self.insts[th].kind, InstKind::Root(r) if r.effect == RootEffect::Threads) {
            return viol(
                Monitor::Ambient,
                "`par` starts threads with no root `Threads` capability",
            );
        }
        if !self.insts[th].active {
            return viol(Monitor::Ambient, "`par` uses an inactive `Threads` handler");
        }
        // The branch index has the width's type.
        let (n, ty) = match width {
            Value::Int(n) => (n as i128, None),
            Value::Fixed(t, n) => (n, Some(t)),
            _ => return ill("a `par` width is not an integer"),
        };
        if n > MAX_PAR_BRANCHES as i128 {
            return Err(Stop::Limit(Limit::Threads));
        }
        if n < 1 {
            return Ok(Mode::Ret(Value::Unit));
        }
        let n = n as i64;
        let index = |b: i64| match ty {
            Some(t) => Value::Fixed(t, b as i128),
            None => Value::Int(b),
        };
        for _ in 1..n {
            step!(
                self,
                StepKind::Perform {
                    inst: th,
                    handler: "Threads",
                    effect: "Threads",
                    op: "start",
                    kind: Some(Kind::Tail),
                }
            );
        }
        let group = self.groups.len();
        let parent_strand = self.hb.here();
        let first = self.fork()?;
        let mut strands = vec![first];
        let cpus = self.sims[self.cur_sim].cpus;
        for b in 1..n {
            let strand = self.fork()?;
            strands.push(strand);
            let saved = std::mem::take(&mut self.k);
            let c = self.new_cell(var, index(b));
            let benv = bind(&env, var, Bind::Cell(c));
            self.k.push(K::ParBranch {
                group,
                cells: vec![c],
            });
            let mode = self.block(body, benv);
            let k = std::mem::replace(&mut self.k, saved);
            let thread = self.fresh_thread();
            self.sims.push(Sim {
                k,
                mode: Some(mode),
                thread,
                strand: Run::own(strand),
                state: SimState::Ready,
                asks: body.begins_at_next(),
                point: self.point,
                cpus,
            });
        }
        self.groups.push(ParGroup {
            left: n as usize,
            parent: self.cur_sim,
            parent_strand,
            strands,
        });
        self.k.push(K::ParJoin { group });
        let c = self.new_cell(var, index(0));
        let benv = bind(&env, var, Bind::Cell(c));
        self.k.push(K::ParBranch {
            group,
            cells: vec![c],
        });
        self.hb.par_start(first);
        let mode = self.block(body, benv);
        self.yield_point(mode)
    }

    /// An op of the root's `Threads` (W-Root clause 10). The machine has two CPUs, refuses no thread,
    /// and measures no stack; a name is checked and goes nowhere.
    pub(super) fn threads_op(&mut self, op: &str, args: &[Value<'p>]) -> R<Value<'p>> {
        const EINVAL: Value<'static> = Value::Int(22);
        let done = [Ty::Unit, Ty::Int];
        Ok(match op {
            "start" | "stack_size" => Value::Unit,
            "threads_refused" | "cpu_quota" => bytes::usize_val(0),
            "name_errno" => {
                let name = self.path_arg(&args[0])?;
                let fits = name.len() <= 15 && !name.contains(&0);
                self.result_val(done, if fits { Ok(Value::Unit) } else { Err(EINVAL) })
            }
            "pin_errno" => {
                let asked = self.path_arg(&args[0])?.first().map_or(0, |b| b & CPUS);
                if asked != 0 {
                    let now = self.cur_sim;
                    self.sims[now].cpus = asked;
                }
                self.result_val(
                    done,
                    if asked != 0 {
                        Ok(Value::Unit)
                    } else {
                        Err(EINVAL)
                    },
                )
            }
            "cpus_errno" => {
                let (o, off, cap) = self.span_mut_arg(&args[0])?;
                let res = if cap < 8 || cap % 8 != 0 {
                    Err(EINVAL)
                } else {
                    let mask = u64::from(self.sims[self.cur_sim].cpus).to_le_bytes();
                    self.write_span(o, off, &mask)?;
                    Ok(bytes::usize_val(mask.len()))
                };
                self.result_val([Ty::Fixed(IntTy::Usize), Ty::Int], res)
            }
            _ => return ill(format!("`Threads` has no op `{op}`")),
        })
    }

    pub(super) fn branch_done(&mut self, group: Id, cells: Vec<Id>) -> R<Mode<'p>> {
        // Only the branch index ends here, which releases nothing.
        self.end_cells(None, &cells)?;
        self.groups[group].left -= 1;
        let left = self.groups[group].left;
        if self.groups[group].parent == self.cur_sim {
            if left == 0 {
                return Ok(Mode::Ret(Value::Unit));
            }
            self.park_current(Some(Mode::Ret(Value::Unit)), SimState::Join(group));
        } else {
            self.park_current(None, SimState::Done);
        }
        self.reschedule()
    }

    /// The `Alloc` instance user handler instance `i` takes its frames from (R-FrameAlloc
    /// clauses 6, 8): its first Δ_inst `Alloc`.
    pub(super) fn frame_cap(&self, i: Id) -> Option<Id> {
        let InstKind::User { decl, env, .. } = &self.insts[i].kind else {
            return None;
        };
        let p = (decl.caps.iter()).find(|p| self.idx.role(&p.effect) == Role::Alloc)?;
        match lookup(env, &p.name) {
            Some(Bind::Cap(a)) => Some(a),
            _ => None,
        }
    }

    /// A new strand forked from the running one (`Hb::fork`). Its clock copies the parent's, an
    /// entry per strand so far (its id counts them), and stays for the rest of the path, so the
    /// fork pays that many fuel: a loop that forks would otherwise grow the clocks with the
    /// square of its iterations while paying only for the iterations, as continuation capture
    /// pays for the frames it copies.
    pub(super) fn fork(&mut self) -> R<usize> {
        let strand = self.hb.fork();
        self.pay(strand as u64)?;
        Ok(strand)
    }

    /// A task's strand, starting from clock `from` (what its task knows so far), owned by that
    /// task of table `t` and paid as a fork is (`Hb::task_strand`): `task(f)` makes one for a
    /// task of a `cross` handler's table, and `M::enter_cont` one for any other continuation of
    /// it at its first run as a task (its `with` body's).
    pub(super) fn task_strand(&mut self, from: Clock, t: Id) -> R<usize> {
        let s = self.hb.task_strand(from, t);
        self.pay(s as u64)?;
        Ok(s)
    }
}
