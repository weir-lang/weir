//! Continuation tables (`Slots`, R-FrameAlloc): wakers, ready and running continuations, and
//! the device ops in flight under them.

use super::*;

/// The state of one slot of a `Slots` table (`Waker` keys name them; a key is used once to park).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SlotState {
    Empty,
    /// Woken before anything parked: the next park readies at once.
    Notified,
    Parked(Id),
    /// A timed park (`op_park_timeout`) of continuation `.0` in flight under the key: the
    /// device completes it `false` unless a wake reaches the key first (R-Device clause 6).
    Timed(Id),
    /// A timed park of `.0` whose cancel was requested (R-Device clause 7): the device may
    /// cancel it until a wake makes it `Woken`.
    Stopping(Id),
    /// A timed park whose key a wake reached first, or that was submitted under a notified key:
    /// it completes `true`, and no cancel reaches it, since the wake completed it (clause 7's
    /// "completion wins").
    Woken,
    /// Parked and since readied or taken: the key wakes nothing.
    Used,
}

/// How a timed park's entry ended, as its key's slot says (`M::timer_ends`).
pub(super) enum TimerEnd {
    /// Its timer ran out: it answers `false`.
    Due,
    /// Its timer ran out, or did not, with a cancel requested, which wins.
    DueOrCancelled,
    /// A wake came first: it answers `true` and hands on what the wake released.
    Woken(Clock),
}

/// One slot: its state, and the clock its last wake or park released.
#[derive(Clone)]
pub(super) struct WakerSlot {
    pub(super) state: SlotState,
    clock: Clock,
}

/// One group of a table (R-Device clause 15): its tasks not yet ended, whether a cancel was
/// requested of them, the continuation its join parked until they end, what their ends
/// released, which that continuation and `slot_group_close` acquire, and whether it is closed.
#[derive(Clone, Default)]
pub(super) struct GroupSlot {
    live: usize,
    cancelled: bool,
    joiner: Option<Id>,
    clock: Clock,
    closed: bool,
}

#[derive(Clone)]
pub(super) struct SlotTable<'p> {
    parts: TableParts<'p>,
    dropped: bool,
    /// The `Alloc` instance its state, slot array and tasks' frames come from (`slots[c]()`,
    /// R-FrameAlloc clause 1).
    pub(super) backing: Id,
    /// Its storage through `backing`, accessed through `M::store_touch`.
    store: SlotStore<'p>,
}

/// A table's storage through its backing `Alloc` (R-FrameAlloc clause 1), taken and given back
/// where native code takes it: rt.c's `WeirSlotsRt` (`layout::SLOTS_STATE`) and the chunks of
/// its slot array (`layout::slot_chunk`). The interpreter's slots are never reused, so it counts
/// the ones native code has made and of them those in use, which decide where its array grows.
#[derive(Clone, Default)]
struct SlotStore<'p> {
    state: Option<Value<'p>>,
    /// The slot array's chunks, oldest first.
    chunks: Vec<Value<'p>>,
    /// The slots native code has made, rt.c's `rt->len`.
    len: usize,
    /// Of them, those in use: from `slot_new` to where rt.c's `slot_free` frees one (a park on
    /// a notified slot, a wake or `slot_kill` of a parked one, `slot_take_parked`, the
    /// `slot_take` of a continuation a device completion readied). A freed slot is reused before
    /// the array grows, as on one shard (a sequential program, `--sequential-par`).
    used: usize,
    /// The continuations device completions readied (`K::Complete`), whose slot rt.c frees at
    /// their `slot_take`.
    completed: Vec<Id>,
}

/// What a table's built-ins change, each part its own resources for the sleep sets, so two
/// threads' operations on different keys, hands or queue ends commute.
#[derive(Clone)]
pub(super) struct TableParts<'p> {
    pub(super) slots: Tracked<WakerSlot>,
    /// Ready continuations with the clock of the slot that readied them, oldest first.
    pub(super) ready: Queue<(Id, Clock)>,
    /// By simulated thread: the continuation `slot_next` handed it and it has not yet taken.
    hands: Total<Option<Id>>,
    /// By simulated thread: continuations it took with `slot_next` and has not marked done; the
    /// table's running count is their sum.
    running: Total<usize>,
    /// Its row since a `slot_next` last found it idle. Unrecorded, since the containers beside it
    /// order every step that changes it: a push and a hand-out change `ready`, a `slot_next` that
    /// ends the row finds `ready` empty, and two of those commute.
    row: Row,
    /// Unrecorded as `row` is: each step that changes it takes an entry out of `inflight`.
    pub(super) timers: Timers,
    /// Device ops in flight: each keeps its continuation until `slot_reap` completes it.
    pub(super) inflight: Res<Vec<InFlight<'p>>>,
    /// Of the waits with a deadline in `inflight`, the last one asked for by its number and its
    /// place there (`M::nth_timed`); `None` since `inflight` changed. Unrecorded: it says nothing
    /// that `inflight` does not.
    pub(super) timed: Option<(usize, usize)>,
    /// The table's blocking calls (`sys_run_in`), apart from `inflight`, which a cancel request
    /// writes too: a `slot_take` that asks whether there was one commutes with a submit.
    pub(super) blocking: Res<Blocking>,
    /// By simulated thread: what the tasks of its `cross` handler that ended on it released
    /// (`M::leave_cont`), which a `slot_next` that finds the table idle and `slot_drop` acquire.
    pub(super) done: Total<Clock>,
    /// By simulated thread: the label what it puts into the table takes (`slot_label`), set to
    /// the label of the continuation `slot_take` or `slot_take_parked` hands it (systems.md
    /// §21.12).
    labels: Total<i64>,
    /// The labels `slot_kill` ended, one resource with `blocking`.
    killed: Res<Vec<i64>>,
    /// Its task groups, indexed by `Value::Group` (R-Device clause 15).
    groups: Res<Vec<GroupSlot>>,
}

/// The blocking calls of a table (R-Sys clause 7): whether `slot_cancel_all` has asked to cancel
/// them, which is sticky until `slot_drop`, the clock that request released, and the simulated
/// threads waiting in a call.
#[derive(Clone, Default)]
pub(super) struct Blocking {
    pub(super) cancel: bool,
    pub(super) clock: Clock,
    pub(super) waiting: Vec<usize>,
}

/// What a table built-in leaves its caller to do (`M::table_op`): return its value after a
/// scheduling point, or at once, or block the thread until a continuation is ready
/// (`slot_next` with none ready and some running).
pub(super) enum Slotted<'p> {
    Yield(Value<'p>),
    Ret(Value<'p>),
    Next,
}

/// How many tasks put themselves back in a table before the device has a turn (rt.c `TURN_TAKES`).
const TURN_YIELDS: u32 = 61;

/// A table's continuations handed out one after another, `slot_next` finding one ready each time:
/// what the device's turns and the threads beside it go by (§4 *Device turn*). A `slot_next` that
/// finds the table idle ends it.
#[derive(Clone, Copy, Default)]
struct Row {
    /// Continuations put back (`slot_push_ready` of one that had run) since the device's last turn.
    yields: u32,
    way: Way,
}

/// The timers of a table that ended one after another, no other entry of its between them (§4
/// *Device turn*).
#[derive(Clone, Copy, Default)]
pub(super) struct Timers {
    ended: u32,
    /// A `slot_reap` gave way since the last one ended.
    gave: bool,
}

impl Timers {
    /// An entry completes, `ends` whether as a timer at its deadline.
    pub(super) fn completes(&mut self, ends: bool) {
        self.ended = if ends {
            self.ended.saturating_add(1)
        } else {
            0
        };
        self.gave = false;
    }
}

/// Whether a `slot_next` gives way to a thread beside it before it hands one out.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Way {
    /// No: the device had no turn in this row.
    #[default]
    Keep,
    Give,
    /// One did since the last hand-out, so the table's own tasks go on too.
    Gave,
}

impl<'p> Parts for SlotTable<'p> {
    type Parts = TableParts<'p>;
    fn parts(&mut self) -> &mut TableParts<'p> {
        &mut self.parts
    }
}

impl crate::por::Owns for WakerSlot {
    fn owned(&self) -> usize {
        crate::por::heap(&self.clock)
    }
}

impl crate::por::Owns for SlotTable<'_> {
    /// Its waker slots and their clocks, and its slot array's chunks.
    fn owned(&self) -> usize {
        self.parts.slots.held() + crate::por::heap(&self.store.chunks)
    }
}

impl<'p> SlotTable<'p> {
    /// `slots[c]()`: empty table `t`, whose storage comes from `backing`, its state block
    /// `state` taken.
    pub(super) fn new(t: Id, backing: Id, state: Value<'p>, log: &Rc<Log>) -> Self {
        SlotTable {
            parts: TableParts {
                slots: Tracked::new(Field::Wakers(t), log, Vec::new()),
                ready: Queue::new(Field::Ready(t), log),
                hands: Total::new(Field::Hands(t), log),
                running: Total::new(Field::Running(t), log),
                row: Row::default(),
                timers: Timers::default(),
                inflight: Res::new(Vec::new(), Key::At(Field::Inflight, t), log),
                timed: None,
                blocking: Res::new(Blocking::default(), Key::At(Field::Asked, t), log),
                done: Total::new(Field::Done(t), log),
                labels: Total::new(Field::Labels(t), log),
                killed: Res::new(Vec::new(), Key::At(Field::Asked, t), log),
                groups: Res::new(Vec::new(), Key::At(Field::TaskGroups, t), log),
            },
            dropped: false,
            backing,
            store: SlotStore {
                state: Some(state),
                ..SlotStore::default()
            },
        }
    }

    pub(super) fn view(&self) -> &TableParts<'p> {
        &self.parts
    }

    /// Whether it holds a continuation: ready, in a hand of one of the first `threads`
    /// simulated threads, in flight or parked (`M::owes`: what giving it up leaves owed).
    pub(super) fn holds_conts(&self, threads: usize) -> bool {
        self.parts.holds_conts(threads)
    }
}

impl TableParts<'_> {
    /// The first slot with a parked continuation, and the continuation; a timed park is in
    /// flight, not parked (R-Device clause 6).
    fn parked(&self) -> Option<(usize, Id)> {
        (self.slots.iter().enumerate()).find_map(|(i, s)| match s.state {
            SlotState::Parked(c) => Some((i, c)),
            SlotState::Empty
            | SlotState::Notified
            | SlotState::Timed(_)
            | SlotState::Stopping(_)
            | SlotState::Woken
            | SlotState::Used => None,
        })
    }

    /// Whether a continuation is ready, in a hand of one of the first `threads` simulated
    /// threads, in flight, parked, or parked by a group's join.
    fn holds_conts(&self, threads: usize) -> bool {
        !self.ready.is_empty()
            || self.hands.first(threads).any(|h| h.is_some())
            || !self.inflight.get().is_empty()
            || self.parked().is_some()
            || self.groups.get().iter().any(|g| g.joiner.is_some())
    }

    /// Continuations taken by `slot_next` and not yet `slot_done`, over the first `threads`
    /// simulated threads.
    pub(super) fn running_count(&self, threads: usize) -> usize {
        self.running.first(threads).sum()
    }

    /// A cancel request on each in-flight entry `which` picks: recorded on a `once` op, a no-op
    /// on any other (R-Device clause 7). `slot_cancel`, `slot_cancel_all` and `slot_kill` make it.
    /// A timed park's request is its key's (`SlotState::Stopping`), which a wake then drops.
    pub(super) fn request_cancel(&mut self, which: impl Fn(&InFlight<'_>) -> bool) {
        let picked = self.inflight.get_mut().iter_mut();
        for e in picked.filter(|e| which(e) && e.once) {
            match e.op.kind() {
                DeviceKind::Parked => {
                    let slot = &mut self.slots[e.slot];
                    if let SlotState::Timed(k) = slot.state {
                        slot.state = SlotState::Stopping(k);
                    }
                }
                DeviceKind::Socket
                | DeviceKind::Wait
                | DeviceKind::Timer
                | DeviceKind::FileAccess
                | DeviceKind::Prompt
                | DeviceKind::AtCall => e.cancel = true,
            }
        }
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `slots[c]()`: a fresh table whose storage comes through `Alloc` instance `c`, its state
    /// block taken here (R-FrameAlloc clause 1).
    pub(super) fn table_new(&mut self, c: Id) -> R<Mode<'p>> {
        let what = "a `Slots` table's state";
        self.block_take(c, crate::layout::SLOTS_STATE, what, Took::Table { c })
    }

    /// The table `slots[c]()` makes, on state block `state`.
    pub(super) fn table_made(&mut self, c: Id, state: Value<'p>) -> R<Mode<'p>> {
        let log = self.log.clone();
        let t = (self.tables).push_with(|t| SlotTable::new(t, c, state, &log));
        Ok(Mode::Ret(Value::Slots(t)))
    }

    /// Records an access to table `t`'s storage counts, which decide where a user backing's
    /// clause runs; the root's `alloc` is observed by nothing an order of two threads' slot
    /// built-ins could change, so a root-backed table's commute as before.
    fn store_touch(&self, t: Id) {
        let b = self.tables.peek(t).backing;
        if !matches!(self.insts[b].kind, InstKind::Root(_)) {
            self.log
                .touch(Key::At(Field::SlotStore, t), crate::por::Touch::Write);
        }
    }

    /// `slot_new` on table `t`, or `slot_group` with `group`: a slot comes into use, a free one
    /// reused, else the array grown by one, taking the chunk that slot opens through the backing
    /// (`layout::slot_chunk`, rt.c's `slot_grow`; a chunk another thread took meanwhile wins, and
    /// this one goes back). Natively a group is a slot of the array (rt.c `weir_rt_slot_group`),
    /// in use until its `slot_group_close`.
    pub(super) fn slot_new(&mut self, t: Id, group: bool) -> R<Mode<'p>> {
        self.store_touch(t);
        self.slot_room(t, group)
    }

    /// `slot_new` on table `t` once its array has room for the slot, else its next chunk taken.
    fn slot_room(&mut self, t: Id, group: bool) -> R<Mode<'p>> {
        let s = &self.tables.peek(t).store;
        if s.used >= s.len {
            let c = crate::layout::slot_chunk_of(s.len);
            if c >= s.chunks.len() {
                let b = self.tables.peek(t).backing;
                let l = crate::layout::slot_chunk(c);
                let what = "a `Slots` table's slot array";
                return self.block_take(b, l, what, Took::Slot { t, c, group });
            }
            self.tables.raw_mut(t).store.len += 1;
        }
        self.tables.raw_mut(t).store.used += 1;
        if group {
            let gs = self.tables.parts_mut(t).groups.get_mut();
            gs.push(GroupSlot::default());
            let g = Value::Group(t, (gs.len() - 1) as u32);
            return self.yield_point(Mode::Ret(g));
        }
        let slot = WakerSlot {
            state: SlotState::Empty,
            clock: Vec::new(),
        };
        let i = self.tables.parts_mut(t).slots.push(slot);
        self.slot_release(t, i, None);
        self.yield_point(Mode::Ret(Value::Waker(t, i)))
    }

    /// Chunk `c` of table `t`'s slot array came back as `mem` (`slot_room`).
    pub(super) fn slot_chunk_took(
        &mut self,
        t: Id,
        c: usize,
        group: bool,
        mem: Value<'p>,
    ) -> R<Mode<'p>> {
        let b = self.tables.peek(t).backing;
        let s = &mut self.tables.raw_mut(t).store;
        if s.chunks.len() == c {
            s.chunks.push(mem);
        } else {
            self.give(b, mem)?;
        }
        self.slot_room(t, group)
    }

    /// A slot of table `t` is freed where rt.c's `slot_free` frees it (`SlotStore::used`).
    fn slot_unuse(&mut self, t: Id) {
        self.store_touch(t);
        let s = &mut self.tables.raw_mut(t).store;
        s.used = s.used.saturating_sub(1);
    }

    /// Continuation `w`, which a device completion readied in table `t`, keeps its op's slot in
    /// use until its `slot_take`.
    pub(super) fn slot_completed(&mut self, t: Id, w: Id) {
        self.tables.raw_mut(t).store.completed.push(w);
    }

    /// The entry of the timed park in flight under slot `i` of table `t` ends, completed or
    /// cancelled, and its key is used up: how, as the slot says (R-Device clause 6).
    pub(super) fn timer_ends(&mut self, t: Id, i: usize) -> R<TimerEnd> {
        let slot = &mut self.tables.parts_mut(t).slots[i];
        let end = match slot.state {
            SlotState::Timed(_) => TimerEnd::Due,
            SlotState::Stopping(_) => TimerEnd::DueOrCancelled,
            SlotState::Woken => TimerEnd::Woken(slot.clock.clone()),
            SlotState::Empty | SlotState::Notified | SlotState::Parked(_) | SlotState::Used => {
                return ill("a timed park's key holds no timer");
            }
        };
        slot.state = SlotState::Used;
        Ok(end)
    }

    /// The release of table `t`'s storage at its `slot_drop`: the slot array's chunks, oldest
    /// first, then its state, given back through the backing (rt.c's `weir_rt_slot_drop`).
    fn store_release(&mut self, t: Id) -> R<()> {
        self.store_touch(t);
        let b = self.tables.peek(t).backing;
        let s = std::mem::take(&mut self.tables.raw_mut(t).store);
        for mem in s.chunks.into_iter().chain(s.state) {
            self.give(b, mem)?;
        }
        Ok(())
    }

    pub(super) fn table_at(&mut self, e: &'p Expr, env: &Env<'_>) -> R<Id> {
        let v = self.peek(&self.place(e, env)?)?;
        self.follow(v, "a continuation table", |m, v| match *v {
            Value::Slots(t) if !m.tables[t].dropped => Some(t),
            _ => None,
        })
    }

    pub(super) fn cont_of(&self, v: Value<'p>) -> R<Id> {
        match v {
            Value::Cont(c) => Ok(c),
            v => ill(format!("{} is not a continuation", self.show(&v))),
        }
    }

    /// The slot a waker names in table `t`, if it is that table's.
    pub(super) fn key(&self, t: Id, w: &Value<'p>) -> R<Option<usize>> {
        match w {
            Value::Waker(u, i) if *u == t => Ok(Some(*i)),
            Value::Waker(..) => Ok(None),
            v => ill(format!("{} is not a `Waker`", self.show(v))),
        }
    }

    /// A release into slot `i` of table `t`, for the continuation it readies, `c` when that is
    /// known: what the running code knows of `t`'s tasks reaches only `c`'s own
    /// (`Hb::release_to_task`). Returns the slot's clock after it.
    pub(super) fn slot_release(&mut self, t: Id, i: usize, c: Option<Id>) -> Clock {
        let task = c.and_then(|c| self.conts[c].strand);
        let slot = &mut self.tables.parts_mut(t).slots[i];
        self.hb.release_to_task(&mut slot.clock, t, task);
        slot.clock.clone()
    }

    /// The one continuation table among handler instance `inst`'s fields.
    pub(super) fn table_of(&self, inst: Id) -> Option<Id> {
        let mut tables = (self.insts[inst].fields.iter()).filter_map(|(_, v)| match v {
            Some(Value::Slots(t)) => Some(*t),
            _ => None,
        });
        match (tables.next(), tables.next()) {
            (Some(t), None) => Some(t),
            _ => None,
        }
    }

    /// Continuation `c` leaves table `t` for the thread that runs it, which acquires `l`, the
    /// clock its readying released. A task of `t`'s own `cross` handler (`M::task_table`) takes
    /// `l` along, to run on its own strand as a task of `t` (`M::enter_cont`), and the strand
    /// taking it runs as `t`'s worker (`Hb::release_to_task`).
    fn hand_out(&mut self, t: Id, c: Id, l: &Clock) {
        self.hb.acquire(l);
        if self.task_table(self.conts[c].inst) == Some(t) {
            let cont = &mut self.conts[c];
            race::clock_join(&mut cont.clock, l);
            cont.taken = Some(t);
            self.hb.works_for(t);
        }
    }

    /// Continuation `c` enters table `t` from the running simulated thread: it takes the label
    /// that thread puts in (`slot_label`, systems.md §21.12).
    pub(super) fn label_in(&mut self, t: Id, c: Id) {
        let l = self.tables[t].view().labels.get(self.cur_sim);
        self.conts[c].label = l;
    }

    /// Whether `slot_kill` ended the label the running simulated thread puts into table `t`:
    /// `slot_killed`'s answer.
    pub(super) fn killed_here(&self, t: Id) -> bool {
        let p = self.tables.peek(t).view();
        p.killed.get().contains(&p.labels.get(self.cur_sim))
    }

    /// Continuation `c`, parked in slot `i` of table `t`, is readied and the key used up:
    /// `slot_wake`'s, and `slot_kill`'s for each continuation parked under its label.
    fn ready_parked(&mut self, t: Id, i: usize, c: Id) {
        let l = self.slot_release(t, i, Some(c));
        let p = self.tables.parts_mut(t);
        p.slots[i].state = SlotState::Used;
        p.ready.push_back((c, l));
        self.slot_unuse(t);
    }

    /// Whether the capability a device built-in names (`caps[0]`, when it names one) is the
    /// root's `Loopback`: the simulated network, whose order is the program's (R-Device clause 11).
    pub(super) fn loopback_cap(&self, caps: &[Id]) -> bool {
        (caps.first()).is_some_and(|&i| self.insts[i].effect == RootEffect::Loopback.name())
    }

    /// The built-ins on continuation table `t` that touch only the table, once the other
    /// operands are `vals`; the device's own (`slot_reap`, the `Loopback` queries) are
    /// `M::slot_op`'s, which dispatches here.
    pub(super) fn table_op(
        &mut self,
        op: SlotOp,
        t: Id,
        mut vals: Vec<Value<'p>>,
    ) -> R<Slotted<'p>> {
        let v = match op {
            SlotOp::Park => {
                let c = self.cont_of(vals.pop().expect("k"))?;
                let w = vals.pop().expect("w");
                let Some(i) = self.key(t, &w)? else {
                    return Err(Stop::Halt("park with a stale waker".into()));
                };
                self.label_in(t, c);
                let l = self.slot_release(t, i, Some(c));
                let p = self.tables.parts_mut(t);
                p.slots[i].state = match p.slots[i].state {
                    SlotState::Empty => SlotState::Parked(c),
                    SlotState::Notified => {
                        p.ready.push_back((c, l));
                        SlotState::Used
                    }
                    SlotState::Parked(_)
                    | SlotState::Timed(_)
                    | SlotState::Stopping(_)
                    | SlotState::Woken
                    | SlotState::Used => {
                        return Err(Stop::Halt("park with a stale waker".into()));
                    }
                };
                if p.slots[i].state == SlotState::Used {
                    self.slot_unuse(t);
                } else if self.in_clause_of(t) && self.cancelled_task(t, c) && !self.shielded(c) {
                    // A task of a cancelled group parks in a clause: readied at once, as the
                    // cancel readies one parked before it (R-Device clause 15). A `finally`
                    // parks what it took from the table, after any cancel: parked plainly.
                    self.ready_parked(t, i, c);
                }
                Value::Unit
            }
            SlotOp::Wake => {
                let w = vals.pop().expect("w");
                let Some(i) = self.key(t, &w)? else {
                    return Ok(Slotted::Yield(Value::Bool(false)));
                };
                let (next, woke) = match self.tables.parts_mut(t).slots[i].state {
                    SlotState::Parked(c) => {
                        if self.notes.is_some() {
                            self.note_woke(c);
                        }
                        self.ready_parked(t, i, c);
                        (SlotState::Used, true)
                    }
                    SlotState::Empty => {
                        self.slot_release(t, i, None);
                        (SlotState::Notified, false)
                    }
                    // The timer stays in flight, now to complete `true` whatever cancel was
                    // requested: what the wake released goes with that completion
                    // (`M::timer_ends`).
                    SlotState::Timed(c) | SlotState::Stopping(c) => {
                        self.slot_release(t, i, Some(c));
                        (SlotState::Woken, true)
                    }
                    s @ (SlotState::Notified | SlotState::Woken | SlotState::Used) => (s, false),
                };
                self.tables.parts_mut(t).slots[i].state = next;
                Value::Bool(woke)
            }
            SlotOp::PushReady => {
                let c = self.cont_of(vals.pop().expect("k"))?;
                self.label_in(t, c);
                let mut l = Vec::new();
                self.hb.release_to_task(&mut l, t, self.conts[c].strand);
                let yields = u32::from(self.conts[c].has_run());
                let p = self.tables.parts_mut(t);
                p.row.yields += yields;
                p.ready.push_back((c, l));
                Value::Unit
            }
            SlotOp::Next => {
                let (me, threads) = (self.cur_sim, self.sims.len());
                let p = self.tables.parts_mut(t);
                if p.hands.get(me).is_some() {
                    return Err(Stop::Halt("`slot_next` with a continuation in hand".into()));
                }
                match p.ready.pop_front() {
                    Some((c, l)) => {
                        *p.hands.get_mut(me) = Some(c);
                        *p.running.get_mut(me) += 1;
                        if p.row.way == Way::Gave {
                            p.row.way = Way::Give;
                        }
                        self.hand_out(t, c, &l);
                        Value::Bool(true)
                    }
                    None if p.running_count(threads) > 0 => {
                        return Ok(Slotted::Next);
                    }
                    None => {
                        p.row = Row::default();
                        self.acquire_done(t);
                        Value::Bool(false)
                    }
                }
            }
            SlotOp::Take => {
                let me = self.cur_sim;
                let Some(c) = self.tables.parts_mut(t).hands.get_mut(me).take() else {
                    return Err(Stop::Halt("`slot_take` with nothing taken".into()));
                };
                let l = self.conts[c].label;
                *self.tables.parts_mut(t).labels.get_mut(me) = l;
                let done = &self.tables.peek(t).store.completed;
                if let Some(j) = done.iter().position(|&w| w == c) {
                    self.tables.raw_mut(t).store.completed.swap_remove(j);
                    self.slot_unuse(t);
                    if self.sleep_cancelled(t, c)
                        && let ContState::Fresh(fs) = &mut self.conts[c].state
                        && let [K::Complete { v, .. }] = &mut fs[..]
                    {
                        *v = None;
                    }
                }
                return Ok(Slotted::Ret(Value::Cont(c)));
            }
            SlotOp::Done => {
                let (me, threads) = (self.cur_sim, self.sims.len());
                let p = self.tables.parts_mut(t);
                // The thread's own count first: while it has one, the others' are not read.
                let j = if p.running.get(me) > 0 {
                    me
                } else {
                    match (0..threads).find(|&j| p.running.get(j) > 0) {
                        Some(j) => j,
                        None => return Err(Stop::Halt("`slot_done` with nothing running".into())),
                    }
                };
                *p.running.get_mut(j) -= 1;
                Value::Unit
            }
            SlotOp::Parked => {
                let any = self.tables[t].view().parked().is_some();
                return Ok(Slotted::Ret(Value::Bool(any)));
            }
            SlotOp::TakeParked => {
                let p = self.tables.parts_mut(t);
                let Some((i, c)) = p.parked() else {
                    return Err(Stop::Halt("`slot_take_parked` with nothing parked".into()));
                };
                p.slots[i].state = SlotState::Used;
                self.slot_unuse(t);
                let p = self.tables.parts_mut(t);
                let l = p.slots[i].clock.clone();
                if self.notes.is_some() {
                    self.note_waiting("park", c);
                }
                self.hand_out(t, c, &l);
                let label = self.conts[c].label;
                *self.tables.parts_mut(t).labels.get_mut(self.cur_sim) = label;
                Value::Cont(c)
            }
            SlotOp::Label => {
                let Some(Value::Int(l)) = vals.pop() else {
                    return ill("`slot_label` takes an integer operand");
                };
                let me = self.cur_sim;
                Value::Int(std::mem::replace(
                    self.tables.parts_mut(t).labels.get_mut(me),
                    l,
                ))
            }
            SlotOp::Killed => {
                let p = self.tables[t].view();
                let l = p.labels.get(self.cur_sim);
                Value::Bool(p.killed.get().contains(&l))
            }
            // `slot_kill`: what `slot_wake` does to each continuation parked under label `l`,
            // readied for its resumer to cancel, and what `slot_cancel` does to each op in flight
            // under it (R-Device clause 14).
            SlotOp::Kill => {
                let Some(Value::Int(l)) = vals.pop() else {
                    return ill("`slot_kill` takes an integer operand");
                };
                let parked: Vec<(usize, Id)> = (self.tables[t].view().slots.iter().enumerate())
                    .filter_map(|(i, s)| match s.state {
                        SlotState::Parked(c) if self.conts[c].label == l => Some((i, c)),
                        _ => None,
                    })
                    .collect();
                for (i, c) in parked {
                    self.ready_parked(t, i, c);
                }
                let conts = &self.conts;
                let p = self.tables.parts_mut(t);
                p.request_cancel(|e| conts[e.k].label == l);
                p.killed.get_mut().push(l);
                Value::Unit
            }
            // The join parks `k` until the group counts no task; it is readied with what their
            // ends released (R-Device clause 15).
            SlotOp::GroupJoin => {
                let c = self.cont_of(vals.pop().expect("k"))?;
                let g = self.group_in(t, &vals.pop().expect("g"))?;
                self.label_in(t, c);
                self.conts[c].joined = true;
                let p = self.tables.parts_mut(t);
                let gs = &mut p.groups.get_mut()[g];
                if gs.closed || gs.joiner.is_some() {
                    return Err(Stop::Halt("a join of a group closed or joined".into()));
                }
                match gs.live {
                    0 => {
                        let l = gs.clock.clone();
                        p.ready.push_back((c, l));
                    }
                    _ => gs.joiner = Some(c),
                }
                // A task of a cancelled group parks in this join: the group is cancelled too, as
                // a cancel coming after the join would cancel it (R-Device clause 15).
                let groups = self.tables[t].view().groups.get();
                let doomed = groups[g].joiner == Some(c)
                    && !groups[g].cancelled
                    && self.group_of(t, c).is_some_and(|h| groups[h].cancelled);
                if doomed {
                    self.group_cancel(t, g);
                }
                Value::Unit
            }
            SlotOp::GroupClose => {
                let g = self.group_in(t, &vals.pop().expect("g"))?;
                let gs = &mut self.tables.parts_mut(t).groups.get_mut()[g];
                if gs.closed || gs.live > 0 || gs.joiner.is_some() {
                    return Err(Stop::Halt(
                        "`slot_group_close` of a group with a task not ended".into(),
                    ));
                }
                gs.closed = true;
                let l = gs.clock.clone();
                self.hb.acquire(&l);
                // rt.c frees the group's slot (`weir_rt_slot_group_close`).
                self.slot_unuse(t);
                Value::Unit
            }
            // What `slot_kill` does to a label's tasks, to the group's and, transitively, to each
            // group whose parked join is a task of a group cancelled here (R-Device clause 15).
            SlotOp::GroupCancel => {
                let g = self.group_in(t, &vals.pop().expect("g"))?;
                self.group_cancel(t, g);
                Value::Unit
            }
            SlotOp::GroupCancelled => {
                let g = self.running_group(t);
                let p = self.tables[t].view();
                let cancelled = g.is_some_and(|g| p.groups.get()[g].cancelled);
                Value::Bool(cancelled && !self.clause_shielded(t))
            }
            SlotOp::JoinedParked => {
                let any = self.joined_parked(t).is_some();
                return Ok(Slotted::Ret(Value::Bool(any)));
            }
            SlotOp::TakeJoinedParked => {
                let Some((i, c)) = self.joined_parked(t) else {
                    return Err(Stop::Halt(
                        "`slot_take_joined_parked` with no task of a joined group parked".into(),
                    ));
                };
                let p = self.tables.parts_mut(t);
                p.slots[i].state = SlotState::Used;
                self.slot_unuse(t);
                let l = self.tables.parts_mut(t).slots[i].clock.clone();
                if self.notes.is_some() {
                    self.note_waiting("park", c);
                }
                self.hand_out(t, c, &l);
                let label = self.conts[c].label;
                *self.tables.parts_mut(t).labels.get_mut(self.cur_sim) = label;
                Value::Cont(c)
            }
            SlotOp::New
            | SlotOp::Group
            | SlotOp::Reap
            | SlotOp::Enabled
            | SlotOp::BytesAt
            | SlotOp::LabelAt
            | SlotOp::Timed
            | SlotOp::UntilAt
            | SlotOp::EndAt
            | SlotOp::ReapAt
            | SlotOp::FailAt
            | SlotOp::ShortAt => {
                unreachable!(
                    "`slot_new`, `slot_group` and the device's table built-ins are `M::slot_op`'s"
                )
            }
            SlotOp::Cancel => {
                let w = vals.pop().expect("a waker");
                if let Some(i) = self.key(t, &w)? {
                    self.tables.parts_mut(t).request_cancel(|e| e.slot == i);
                }
                Value::Unit
            }
            SlotOp::CancelAll => {
                if self.notes.is_some() {
                    let waits: Vec<_> = (self.tables[t].view().inflight.get().iter())
                        .filter(|e| e.once && !e.cancel)
                        .map(|e| (e.op, e.k))
                        .collect();
                    for (op, k) in waits {
                        self.note_waiting(super::explain::op_name(op), k);
                    }
                }
                let p = self.tables.parts_mut(t);
                p.request_cancel(|_| true);
                let b = p.blocking.get_mut();
                b.cancel = true;
                self.hb.release(&mut b.clock);
                Value::Unit
            }
            SlotOp::Inflight => Value::Int(self.tables[t].view().inflight.get().len() as i64),
            SlotOp::Drop => {
                self.acquire_done(t);
                let p = self.tables[t].view();
                if p.holds_conts(self.sims.len()) {
                    return Err(Stop::Halt(
                        "`slot_drop` of a table holding continuations".into(),
                    ));
                }
                if !p.blocking.get().waiting.is_empty() {
                    return Err(Stop::Halt(
                        "`slot_drop` of a table with a blocking call".into(),
                    ));
                }
                if p.groups.get().iter().any(|g| !g.closed) {
                    return Err(Stop::Halt(
                        "`slot_drop` of a table with a group not closed".into(),
                    ));
                }
                self.tables[t].dropped = true;
                self.store_release(t)?;
                return Ok(Slotted::Ret(Value::Unit));
            }
        };
        Ok(Slotted::Yield(v))
    }

    /// Base frame `WithBody { inst, .. }` of the code below completed: it returned or caught the
    /// unwind that ends it. When `inst` is a `cross` handler with a table, a task of it (or its
    /// `with` body) ended: the `resume` that ran it releases into the table as it returns, after
    /// any `raise` clause run at the delimiter (`M::leave_cont`). A body that ran in place ends
    /// on the strand its `finally` runs on. A `task_in` task leaves its group (`group`) first.
    pub(super) fn base_ended(&mut self, inst: Id, group: Option<u32>) {
        if let (Some(g), Some(t)) = (group, self.table_of(inst)) {
            self.group_leave(t, g as usize);
        }
        if let Some(t) = self.task_table(inst)
            && let Some(K::ResumeRet { end, .. }) = self.k.last_mut()
        {
            *end = Some(t);
        }
    }

    /// `task_in(g, f)` in a clause of instance `inst`: the group `g` borrows counts one more
    /// task, whose index it returns (R-Device clause 15).
    pub(super) fn group_enter(&mut self, inst: Id, g: Value<'p>) -> R<u32> {
        let Some(t) = self.table_of(inst) else {
            return ill("`task_in` in a clause of a handler with no one table");
        };
        let i = self.group_in(t, &g)?;
        let gs = &mut self.tables.parts_mut(t).groups.get_mut()[i];
        if gs.closed {
            return Err(Stop::Halt("`task_in` of a closed group".into()));
        }
        gs.live += 1;
        Ok(i as u32)
    }

    /// A task of group `g` of table `t` ended, on the running strand: its end is released into
    /// the group, and the join parked on it is readied once it counts no task.
    fn group_leave(&mut self, t: Id, g: usize) {
        let mut l = std::mem::take(&mut self.tables.parts_mut(t).groups.get_mut()[g].clock);
        self.hb.release(&mut l);
        let p = self.tables.parts_mut(t);
        let gs = &mut p.groups.get_mut()[g];
        gs.live -= 1;
        if gs.live == 0
            && let Some(k) = gs.joiner.take()
        {
            p.ready.push_back((k, l.clone()));
        }
        p.groups.get_mut()[g].clock = l;
    }

    /// The index in table `t` of the group `v` is, or borrows; one of another table halts.
    fn group_in(&self, t: Id, v: &Value<'p>) -> R<usize> {
        let v = match v {
            Value::Ref(p, _) => self.peek(p)?,
            v => v.clone(),
        };
        match v {
            Value::Group(u, i) if u == t => Ok(i as usize),
            Value::Group(..) => Err(Stop::Halt("a group of another table".into())),
            v => ill(format!("{} is not a `Group`", self.show(&v))),
        }
    }

    /// The group of table `t` whose task continuation `c` continues: the one its base frame,
    /// the first of its frames, names.
    fn group_of(&self, t: Id, c: Id) -> Option<usize> {
        let ContState::Fresh(frames) = &self.conts[c].state else {
            return None;
        };
        frames.iter().find_map(|f| match f {
            K::WithBody {
                inst,
                task: true,
                group,
                ..
            } if self.table_of(*inst) == Some(t) => Some(group.map(|g| g as usize)),
            _ => None,
        })?
    }

    /// `slot_group_cancel` of group `g` of table `t`: readies each parked task of the groups
    /// `cancelled_groups` answers, requests the cancel of each of their ops in flight, and marks
    /// them cancelled for `slot_group_cancelled`.
    fn group_cancel(&mut self, t: Id, g: usize) {
        let gs = self.cancelled_groups(t, g);
        let parked: Vec<(usize, Id)> = (self.tables[t].view().slots.iter().enumerate())
            .filter_map(|(i, s)| match s.state {
                SlotState::Parked(c)
                    if self.group_of(t, c).is_some_and(|h| gs.contains(&h))
                        && !self.shielded(c) =>
                {
                    Some((i, c))
                }
                _ => None,
            })
            .collect();
        for (i, c) in parked {
            self.ready_parked(t, i, c);
        }
        let ours: Vec<Id> = (self.tables[t].view().inflight.get().iter())
            .filter(|e| self.group_of(t, e.k).is_some_and(|h| gs.contains(&h)))
            .map(|e| e.k)
            .collect();
        let p = self.tables.parts_mut(t);
        p.request_cancel(|e| ours.contains(&e.k));
        let groups = p.groups.get_mut();
        for h in gs {
            groups[h].cancelled = true;
        }
    }

    /// Whether the running code is a clause of table `t`'s handler rather than its `finally`:
    /// the innermost of the two frames naming `t`.
    fn in_clause_of(&self, t: Id) -> bool {
        (self.k.iter().rev())
            .find_map(|f| match f {
                K::Clause { inst, .. } if self.table_of(*inst) == Some(t) => Some(true),
                K::Finally { inst, .. } if self.table_of(*inst) == Some(t) => Some(false),
                _ => None,
            })
            .unwrap_or(false)
    }

    /// Whether a `shield` covers the suspension `c` continues: no cancel may reach it.
    pub(super) fn shielded(&self, c: Id) -> bool {
        matches!(&self.conts[c].state, ContState::Fresh(fs) if self.in_shield(fs))
    }

    /// Whether what a suspension captures of `frames` runs inside a `shield`: one of its own, or
    /// one that covers a continuation a clause among them has yet to drive, which the clause's own
    /// suspension keeps waiting and whose cancel would cancel it (core.md `shield` clause 3).
    pub(super) fn in_shield(&self, frames: &[K<'p>]) -> bool {
        frames.iter().any(|f| match f {
            K::Shield => true,
            K::Clause {
                captured: Some(c), ..
            } => self.shielded(*c),
            _ => false,
        })
    }

    /// Whether `c`, a completion the thread takes from table `t`, is of a sleep or of a timed park
    /// nobody woke, whose task was asked to cancel by now: the table's request, its label's or its
    /// group's (R-Device clause 7).
    fn sleep_cancelled(&self, t: Id, c: Id) -> bool {
        let ContState::Fresh(fs) = &self.conts[c].state else {
            return false;
        };
        let [K::Complete { k, sleep: true, .. }] = fs[..] else {
            return false;
        };
        self.cancelled_task(t, k)
            || self.killed_here(t)
            || self.tables[t].view().blocking.get().cancel
    }

    /// Whether continuation `c` continues a task of a cancelled group of table `t`.
    pub(super) fn cancelled_task(&self, t: Id, c: Id) -> bool {
        (self.group_of(t, c)).is_some_and(|g| self.tables[t].view().groups.get()[g].cancelled)
    }

    /// What `slot_group_cancel` of group `g` of table `t` cancels: `g`, and each group not yet
    /// cancelled whose parked join is a task of one in the set, transitively. A join parks only
    /// once its task's body has left the scope, so the groups form a forest by join-parking and
    /// the walk visits each at most once (R-Device clause 15).
    fn cancelled_groups(&self, t: Id, g: usize) -> Vec<usize> {
        let groups = self.tables[t].view().groups.get();
        let mut out = vec![g];
        let mut i = 0;
        while let Some(&p) = out.get(i) {
            i += 1;
            for (h, gs) in groups.iter().enumerate() {
                let child = !gs.cancelled
                    && !out.contains(&h)
                    && gs.joiner.is_some_and(|c| self.group_of(t, c) == Some(p));
                if child {
                    out.push(h);
                }
            }
        }
        out
    }

    /// The group of table `t` of the innermost task of it the running code runs in: in a
    /// clause of the table's handler that captured the performer's continuation, the task that
    /// continuation continues (its frames are no longer on the stack).
    fn running_group(&self, t: Id) -> Option<usize> {
        self.k.iter().rev().find_map(|f| match f {
            K::WithBody {
                inst,
                task: true,
                group,
                ..
            } if self.table_of(*inst) == Some(t) => Some(group.map(|g| g as usize)),
            K::Clause {
                inst,
                captured: Some(c),
                ..
            } if self.table_of(*inst) == Some(t) => Some(self.group_of(t, *c)),
            _ => None,
        })?
    }

    /// Whether the running code is a clause of table `t`'s handler over a suspension a `shield`
    /// covers, which reads its group as not cancelled (R-Device clause 16).
    fn clause_shielded(&self, t: Id) -> bool {
        (self.k.iter().rev())
            .find_map(|f| match f {
                K::Clause { inst, captured, .. } if self.table_of(*inst) == Some(t) => {
                    Some(captured.is_some_and(|c| self.shielded(c)))
                }
                K::WithBody {
                    inst, task: true, ..
                } if self.table_of(*inst) == Some(t) => Some(false),
                _ => None,
            })
            .unwrap_or(false)
    }

    /// The first slot of table `t` with a parked task of a group whose join is parked, and the
    /// task's continuation: what `finally`'s sweep cancels (R-Device clause 15).
    fn joined_parked(&self, t: Id) -> Option<(usize, Id)> {
        let p = self.tables[t].view();
        let groups = p.groups.get();
        (p.slots.iter().enumerate()).find_map(|(i, s)| match s.state {
            SlotState::Parked(c) => (self.group_of(t, c))
                .filter(|&g| groups[g].joiner.is_some())
                .map(|_| (i, c)),
            SlotState::Empty
            | SlotState::Notified
            | SlotState::Timed(_)
            | SlotState::Stopping(_)
            | SlotState::Woken
            | SlotState::Used => None,
        })
    }

    /// What comes before a `slot_next` of table `t` looks for a continuation (§4 *device*,
    /// *Device turn*): the device's turn after `TURN_YIELDS` tasks put themselves back in a row;
    /// from the row's first turn on, the thread beside the running one that this one gives way
    /// to, once between two hand-outs; and, where none is ready beside a task that runs, what the
    /// device completes with no time passing, as a real thread polls it before it waits.
    pub(super) fn before_next(&mut self, t: Id) -> R<Option<usize>> {
        let row = &mut self.tables.parts_mut(t).row;
        if row.yields >= TURN_YIELDS {
            row.yields = 0;
            if row.way == Way::Keep {
                row.way = Way::Give;
            }
            self.device_turn()?;
        }
        let p = self.tables[t].view();
        if p.ready.is_empty() {
            if p.running_count(self.sims.len()) > 0 {
                self.complete_landed(t)?;
            }
            return Ok(None);
        }
        if p.row.way != Way::Give {
            return Ok(None);
        }
        let to = self.next_beside(t);
        if to.is_some() {
            self.tables.parts_mut(t).row.way = Way::Gave;
        }
        Ok(to)
    }

    /// The thread that a `slot_reap` of table `t` gives way to first (§4 *Device turn*): once
    /// between two timers, when `TURN_YIELDS` of them or more ended in a row. Tasks that poll with
    /// a timer leave the table idle each time and never a thread waiting, as time passes for them.
    pub(super) fn before_reap(&mut self, t: Id) -> Option<usize> {
        let p = self.tables[t].view();
        if p.timers.ended < TURN_YIELDS || p.timers.gave || p.inflight.get().is_empty() {
            return None;
        }
        let to = self.next_beside(t)?;
        self.tables.parts_mut(t).timers.gave = true;
        Some(to)
    }

    /// A `slot_next` that finds table `t` idle (nothing ready, nothing running) or its
    /// `slot_drop` acquires the ends of the tasks of `t` that ended, on every simulated thread:
    /// that the table holds no task is how its executor learns they ended.
    pub(super) fn acquire_done(&mut self, t: Id) {
        let p = self.tables.parts_mut(t);
        for j in 0..self.sims.len() {
            if let Some(d) = p.done.read(j) {
                self.hb.acquire(d);
            }
        }
    }

    /// The table whose tasks run on strands of their own: the one `Slots` field of instance
    /// `inst` of a handler whose bases are strand bases (`HandlerDecl::strand_bases`, a `cross`
    /// one).
    pub(super) fn task_table(&self, inst: Id) -> Option<Id> {
        match &self.insts.peek(inst).kind {
            InstKind::User { decl, .. } if decl.strand_bases() => self.table_of(inst),
            _ => None,
        }
    }
}
