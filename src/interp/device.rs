//! The simulated device (R-Device, R-Sys): descriptors, the ops `slot_submit` puts in flight,
//! their completion order, cancel race, faults and short counts.

use super::desc::{
    Ask, Conn, EADDRINUSE, EADDRNOTAVAIL, ECONNREFUSED, EINVAL, ENOTCONN, ENOTSOCK, EPIPE,
    ETIMEDOUT, Fate, Listener, Shut, Side, SockAddr, Udp, option_ok, poll_mask_ok, polled,
    resolved,
};
use super::explain::How;
use super::files::ERANGE;
use super::*;

/// What a turn of the device (`M::device_turn`) moves its clock on by, in nanoseconds: a
/// microsecond for each task that put itself back (`TURN_YIELDS`), more than one takes on a
/// machine, so that no deadline passes over work a real run finishes well within it, and a sleep
/// of 10 ms beside tasks that yield ends within `weir explore`'s fuel for a path (rt.c `TURN_NS`).
const TURN: i64 = 61_000;

/// Which system-call built-in runs a device op on the calling strand (R-Sys): `sys_run`,
/// `sys_try`, or `sys_run_in` with the table operand it runs in.
#[derive(Clone, Copy)]
pub(super) enum SysCall<'p> {
    Run,
    Try,
    In(&'p Expr),
}

/// A `sys_run` of `op` on `vals`, or a `sys_run_in` in `table`, written as `call`. One that blocks
/// waits as this: its operands are evaluated once, as a real call's are.
#[derive(Clone)]
pub(super) struct Blocked<'p> {
    pub(super) call: &'p Expr,
    op: DeviceOp,
    vals: Vec<Value<'p>>,
    table: Option<Id>,
}

impl<'p> Blocked<'p> {
    pub(super) fn new(
        call: &'p Expr,
        op: DeviceOp,
        vals: Vec<Value<'p>>,
        table: Option<Id>,
    ) -> Self {
        Blocked {
            call,
            op,
            vals,
            table,
        }
    }
}

/// How many of the bytes a byte op could move it moves.
#[derive(Clone, Copy)]
enum Count {
    /// All of them, or one on a `device-short` choice (at most `Rare::Short` per path).
    Explore,
    /// All of them, with no choice: `weir run`'s simulator and the loopback network.
    Whole,
    /// `1 + r mod (m - 1)` of `m > 1`, a count strictly short, drawn by the program
    /// (`slot_short_at`); all of `m <= 1`.
    Short(i64),
}

/// The count of the `full` bytes an op could move that `Count::Short(r)` moves.
fn short_of(full: usize, r: i64) -> usize {
    if full > 1 {
        let span = i64::try_from(full - 1).unwrap_or(i64::MAX);
        1 + usize::try_from(r.rem_euclid(span)).expect("a remainder is not negative")
    } else {
        full
    }
}

/// The offset operand of a file op: a `usize`, never negative.
pub(super) fn file_off(v: &Value<'_>) -> R<usize> {
    usize::try_from(bytes::int_arg(v)?).or_else(|_| ill("a device offset is negative"))
}

/// Whether a file access of `len` bytes at `off` ends past `i64::MAX`: `EINVAL` for
/// `pread`/`pwrite`, whatever the length.
fn past_i64(off: usize, len: usize) -> bool {
    off.checked_add(len)
        .is_none_or(|end| end > i64::MAX as usize)
}

/// The device op a `slot_submit` or `sys_run` operand `e` writes, and its operands.
pub(super) fn device_operand(e: &Expr) -> Option<(DeviceOp, &[Expr])> {
    DeviceOp::of_call(e).filter(|(op, args)| args.len() == op.params().len())
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `slot_submit` (R-Device): the op is in flight under the slot of `w`, and `k` waits there
    /// until `slot_reap` completes it. The device strand forks from the submitter's clock.
    pub(super) fn slot_submit(
        &mut self,
        t: Id,
        op: DeviceOp,
        mut held: Vec<Value<'p>>,
        vals: Vec<Value<'p>>,
        loopback: bool,
    ) -> R<Mode<'p>> {
        if !op.submits() {
            return ill(format!("`slot_submit` does not take `{}`", op.name()));
        }
        let k = self.cont_of(held.pop().expect("a continuation"))?;
        let w = held.pop().expect("a waker");
        let Some(i) = self.key(t, &w)? else {
            return Err(Stop::Halt("submit with a stale waker".into()));
        };
        let was = self.tables.parts_mut(t).slots[i].state;
        // A timed park keeps a wake that came before it, as `slot_park` does; any other op's
        // completion readies `k`, so a pending notification is spent (R-Device clause 6).
        let now = match (was, op.kind()) {
            (
                SlotState::Parked(_)
                | SlotState::Timed(_)
                | SlotState::Stopping(_)
                | SlotState::Woken
                | SlotState::Used,
                _,
            ) => {
                return Err(Stop::Halt("submit with a stale waker".into()));
            }
            (SlotState::Empty, DeviceKind::Parked) => SlotState::Timed(k),
            (SlotState::Notified, DeviceKind::Parked) => SlotState::Woken,
            (
                SlotState::Empty | SlotState::Notified,
                DeviceKind::Socket
                | DeviceKind::Wait
                | DeviceKind::Timer
                | DeviceKind::FileAccess
                | DeviceKind::Prompt
                | DeviceKind::AtCall,
            ) => SlotState::Used,
        };
        self.slot_release(t, i, Some(k));
        self.tables.parts_mut(t).slots[i].state = now;
        let strand = self.fork()?;
        // No request reaches a wait a `shield` covers: it takes no A edge.
        let once = self.conts[k].once && !self.shielded(k);
        self.label_in(t, k);
        let ask = self.ask(op, &vals)?;
        let due = match (op.kind(), vals.first()) {
            (DeviceKind::Timer | DeviceKind::Parked, Some(&Value::Int(d))) => {
                Some(self.deadline(d))
            }
            _ => None,
        };
        self.tables.parts_mut(t).timed = None;
        self.tables.parts_mut(t).inflight.get_mut().push(InFlight {
            slot: i,
            k,
            op,
            ask,
            args: vals,
            strand,
            once,
            cancel: false,
            loopback,
            due,
        });
        // A task of a cancelled group submits: its op is asked to cancel, as the cancel asks
        // of one in flight before it (R-Device clause 15).
        if self.cancelled_task(t, k) {
            self.tables.parts_mut(t).request_cancel(|e| e.k == k);
            // Which wins over a sleep, and over a timed park no wake reached, whenever the device
            // would complete them: they end here, and no `slot_reap` is needed for it.
            let idle = op == DeviceOp::Timeout || matches!(now, SlotState::Timed(_));
            if idle && once && !loopback {
                let j = self.tables[t].view().inflight.get().len() - 1;
                self.complete_inflight(t, j, Finish::Device)?;
            }
        }
        self.yield_point(Mode::Ret(Value::Unit))
    }

    /// The in-flight entries of table `t` the device can complete now (`ready_at`), each with the
    /// deadline that orders it and its index into the in-flight list, in the device's order (§4
    /// *Device clock*): what is due now first, then timers by deadline, submission order among
    /// equals, no timer that a sleeper due at `wake` comes before. What `slot_reap` chooses among.
    fn enabled_inflight(&self, t: Id, wake: Option<i64>) -> Vec<(Option<i64>, usize)> {
        let inflight = self.tables[t].view().inflight.get();
        let mut ready: Vec<(Option<i64>, usize)> = (inflight.iter().enumerate())
            .filter_map(|(j, e)| Some((self.ready_at(t, e, wake)?, j)))
            .collect();
        ready.sort_by_key(|&(due, _)| due);
        ready
    }

    /// The `Loopback` entries of table `t` the device can complete now (`ready_at`), in
    /// submission order: what `slot_enabled` counts and `slot_reap_at`, `slot_fail_at` and
    /// `slot_short_at` index. A `Reactor` entry completes in the device's order, so the program
    /// names none (R-Device clause 11).
    pub(super) fn enabled_loopback(&self, t: Id) -> Vec<usize> {
        let inflight = self.tables[t].view().inflight.get();
        let wake = self.next_wake();
        (inflight.iter().enumerate())
            .filter(|&(_, e)| e.loopback && self.ready_at(t, e, wake).is_some())
            .map(|(j, _)| j)
            .collect()
    }

    /// Whether in-flight entry `e` of table `t` completes now, with the deadline that orders it
    /// (`deadline_of`): an enabled op, or a `once` op whose cancel was requested, which completes
    /// at once with no value (its continuation is cancelled), so a reaper parked on it is woken
    /// by the cancel. A timer, and a wait at its deadline, completes only once no sleeper's
    /// deadline, the earliest `wake`, comes before its own, so sleepers and timers fall due in one
    /// order (decision 11797).
    pub(super) fn ready_at(
        &self,
        t: Id,
        e: &InFlight<'p>,
        wake: Option<i64>,
    ) -> Option<Option<i64>> {
        let due = self.deadline_of(t, e);
        let ends = match due {
            Some(d) => wake.is_none_or(|w| d <= w),
            None => self.enabled_on(e.ask),
        };
        (self.asked(t, e) || ends).then_some(due)
    }

    /// Whether a cancel of in-flight entry `e` of table `t` was requested, and no wake of a timed
    /// park took it away (R-Device clause 6): a timed park's request is its key's state.
    fn asked(&self, t: Id, e: &InFlight<'p>) -> bool {
        e.once
            && match e.op.kind() {
                DeviceKind::Parked => {
                    matches!(
                        self.tables[t].view().slots[e.slot].state,
                        SlotState::Stopping(_)
                    )
                }
                DeviceKind::Socket
                | DeviceKind::Wait
                | DeviceKind::Timer
                | DeviceKind::FileAccess
                | DeviceKind::Prompt
                | DeviceKind::AtCall => e.cancel,
            }
    }

    /// The deadline that orders in-flight entry `e` of table `t` (§4 *Device clock*): its timer's,
    /// or that of a wait for what is not there yet; `None` for an entry due now (no timer, or a
    /// timed park a wake completed, which leaves the clock unmoved, R-Device clause 6; a wait whose
    /// op is enabled or its cancel requested) and for one that no time completes (a wait with no
    /// deadline, or on the simulated network, whose time is the program's, clause 11). A simulated
    /// child does what it does next at an instant of its own, whichever device its wait is on.
    /// A timer whose cancel was requested ends by it, now, so no later timer goes before it and
    /// moves the clock.
    fn deadline_of(&self, t: Id, e: &InFlight<'p>) -> Option<i64> {
        let due = match e.due {
            Some(d) if self.asked(t, e) => Some(d.min(self.device_clock[0])),
            due => due,
        };
        match e.op.kind() {
            DeviceKind::Parked => {
                let slot = &self.tables[t].view().slots[e.slot];
                due.filter(|_| !matches!(slot.state, SlotState::Woken))
            }
            DeviceKind::Socket | DeviceKind::Wait => {
                if (e.once && e.cancel) || self.enabled_on(e.ask) {
                    None
                } else if e.loopback {
                    self.comes(e.ask)
                } else {
                    self.ends_at(e.ask)
                }
            }
            DeviceKind::Timer
            | DeviceKind::FileAccess
            | DeviceKind::Prompt
            | DeviceKind::AtCall => due,
        }
    }

    /// The `Loopback` waits in flight of table `t` that have a deadline, enabled or not, in
    /// submission order: what `slot_timed` counts and `slot_until_at` and `slot_end_at` index.
    pub(super) fn timed_loopback(&self, t: Id) -> Vec<usize> {
        let inflight = self.tables[t].view().inflight.get();
        (inflight.iter().enumerate())
            .filter(|(_, e)| e.loopback && e.ask.until.is_some())
            .map(|(j, _)| j)
            .collect()
    }

    /// `slot_until_at[lb](self.s, i)` of in-flight entry `j`: its deadline as its op was given it.
    pub(super) fn loopback_until(&self, t: Id, j: usize) -> Value<'p> {
        let e = &self.tables[t].view().inflight.get()[j];
        e.args.last().expect("a wait has a deadline").clone()
    }

    /// The `n`th of `timed_loopback`. A world asks for each in turn, so the place of the last is
    /// kept (`TableParts::timed`), and all of them cost one walk.
    pub(super) fn nth_timed(&mut self, t: Id, n: usize) -> Option<usize> {
        let view = self.tables[t].view();
        let (mut i, from) = view.timed.filter(|&(i, _)| i <= n).unwrap_or((0, 0));
        let j = (view.inflight.get().iter().enumerate().skip(from))
            .filter(|(_, e)| e.loopback && e.ask.until.is_some())
            .find_map(|(j, _)| {
                i += 1;
                (i > n).then_some(j)
            })?;
        self.tables.parts_mut(t).timed = Some((n, j));
        Some(j)
    }

    /// The timer in flight, or wait with a deadline, in any table with the earliest deadline
    /// (`deadline_of`): the deadline, the table and the entry's index, the oldest table and entry
    /// among equals. A `Loopback` timer is not one: it completes only when the program reaps it
    /// (R-Device clause 11).
    fn first_timer(&self) -> Option<(i64, Id, usize)> {
        let mut first: Option<(i64, Id, usize)> = None;
        for t in 0..self.tables.len() {
            for (j, e) in self.tables[t].view().inflight.get().iter().enumerate() {
                if let Some(d) = self.deadline_of(t, e).filter(|_| !e.loopback)
                    && first.is_none_or(|(f, ..)| d < f)
                {
                    first = Some((d, t, j));
                }
            }
        }
        first
    }

    /// The earliest deadline of a timer in flight in any table (`first_timer`).
    pub(super) fn next_timer(&self) -> Option<i64> {
        self.first_timer().map(|(d, ..)| d)
    }

    /// With no thread able to run (`reschedule`): the device completes the timer in flight with
    /// the earliest deadline, which comes before every sleeper's, or a sleeper would be due
    /// (`due`), as a real backend's worker completes an op with no reap, so a thread waiting in
    /// `slot_next` takes its task before the sleeper wakes, and while its siblings wait in
    /// blocking calls (§4 *Device clock*, decisions 11797, 16214). Whether it completed one.
    pub(super) fn fire_timer(&mut self) -> R<bool> {
        let Some((_, t, j)) = (self.log).unrecorded(|| self.first_timer()) else {
            return Ok(false);
        };
        self.complete_inflight(t, j, Finish::Device)?;
        Ok(true)
    }

    /// `slot_bytes_at[lb](self.s, i)` (R-Device clause 12) of in-flight entry `j`: -1 when its op
    /// is no socket op or wait (R-Device clause 9; a file op's faults are a disk's, clause 13);
    /// -2 for an `op_send_to`, whose datagram goes whole; -3 for an `op_recv_from` or a poll that only
    /// a datagram held back (`Fate::Held`) answers; else the bytes a `recv` or `send` would
    /// move whole now, 0 for any other op or one that would fail first.
    pub(super) fn loopback_bytes(&self, t: Id, j: usize) -> R<i64> {
        let e = &self.tables[t].view().inflight.get()[j];
        match e.op {
            // A datagram goes whole, and a world misplaces it instead (`Fate`).
            DeviceOp::SendTo => return Ok(-2),
            DeviceOp::RecvFrom | DeviceOp::Poll if self.only_held(e.ask) => return Ok(-3),
            DeviceOp::RecvFrom => return Ok(-1),
            _ if !matches!(e.op.kind(), DeviceKind::Socket | DeviceKind::Wait) => return Ok(-1),
            _ => {}
        }
        let conn = |v: &Value<'p>| self.fd_of(v).ok().and_then(|c| self.conn(c));
        let full = match (e.op, e.args.as_slice()) {
            (DeviceOp::Recv, [fd, buf, _]) => match conn(fd) {
                Some(cn) => cn.unread().min(self.span_arg(buf)?.3),
                None => 0,
            },
            (DeviceOp::Send, [fd, buf, _]) => match conn(fd) {
                Some(cn) if cn.sends() => self.span_arg(buf)?.3,
                _ => 0,
            },
            _ => 0,
        };
        Ok(i64::try_from(full).unwrap_or(i64::MAX))
    }

    /// `slot_label_at[lb](self.s, i, peer)` (R-Device clause 14) of in-flight entry `j`: its own
    /// label, or with `peer` the label of the descriptor its op reaches: a connected socket's
    /// peer for a `recv`, `send` or `poll`, the socket a `connect`'s or `send_to`'s address names; -1 for any
    /// other op, a socket whose peer closed, or a `connect` no listener serves.
    pub(super) fn loopback_label(&mut self, t: Id, j: usize, peer: bool) -> R<i64> {
        let e = &self.tables[t].view().inflight.get()[j];
        if !peer {
            return Ok(self.conts[e.k].label);
        }
        let to = match (
            e.op,
            e.args.get(if e.op == DeviceOp::SendTo { 2 } else { 0 }),
        ) {
            (DeviceOp::Connect | DeviceOp::SendTo, Some(addr)) => {
                let addr = addr.clone();
                SockAddr::of(&self.path_arg(&addr)?).ok()
            }
            _ => None,
        };
        let e = &self.tables[t].view().inflight.get()[j];
        // A peer that closed is a closed descriptor (`close_fd`, which set `peer_closed`): -1.
        let at = |f: usize| match &self.fds[f] {
            Desc::Listener(l) => l.label,
            Desc::Conn(cn) => cn.label,
            Desc::Udp(u) => u.label,
            _ => -1,
        };
        Ok(match (e.op, e.args.as_slice()) {
            (DeviceOp::Recv | DeviceOp::Send | DeviceOp::Poll, [fd, _, _]) => {
                match self.fd_of(fd).ok().and_then(|c| self.conn(c)) {
                    Some(cn) => at(cn.peer),
                    None => -1,
                }
            }
            (DeviceOp::SendTo, _) => {
                (to.and_then(|to| self.udp_serving(to.reached()))).map_or(-1, at)
            }
            (DeviceOp::Connect, _) => {
                (to.and_then(|to| self.listener_serving(to.reached()))).map_or(-1, |(l, _)| at(l))
            }
            _ => -1,
        })
    }

    /// `slot_reap` (R-Device): the device completes one in-flight op that `enabled_on` admits,
    /// the first in its order (`enabled_inflight`, or the oldest first on a path whose device
    /// keeps submission order, `oldest_first`), unless `device` chooses another; with the root's
    /// `Loopback` there is no choice, the first completes (R-Device clause 11). `None` when no
    /// in-flight op is enabled: the caller blocks until one is.
    pub(super) fn slot_reap(&mut self, t: Id, loopback: bool) -> R<Option<Value<'p>>> {
        if self.tables[t].view().inflight.get().is_empty() {
            return Ok(Some(Value::Int(0)));
        }
        let mut ready = self.enabled_inflight(t, self.next_wake());
        // Only time would complete one: a child of the host's gets that time for itself first.
        if self.is_hosted()
            && let Some(&(due @ Some(_), _)) = ready.first()
            && self.host_first(None, due)
        {
            ready = self.enabled_inflight(t, self.next_wake());
        }
        let timed = |m: &Self, j: usize| m.takes_time(t, &m.tables[t].view().inflight.get()[j]);
        if ready.iter().any(|&(_, j)| timed(self, j)) && !self.time_may_pass(t) {
            ready.retain(|&(_, j)| !timed(self, j));
        }
        if ready.is_empty() {
            return Ok(None);
        }
        if loopback {
            self.complete_inflight(t, ready[0].1, Finish::Device)?;
        } else {
            self.complete_first(t, ready)?;
        }
        Ok(Some(Value::Int(1)))
    }

    /// The device's turn (§4 *Device turn*): a table that hands out continuation after
    /// continuation never lets its executor reap, and time passes only when no thread can run, so
    /// tasks that yield in a loop would hold back what they wait for for ever. The clock moves on
    /// by `TURN`, and the device completes what it can now of each table, the oldest first, a
    /// timer once the clock is at its deadline, as a real worker's poll does. A `Loopback` entry
    /// waits for the program.
    pub(super) fn device_turn(&mut self) -> R<()> {
        let now = self.device_clock[0].saturating_add(TURN);
        self.device_clock[0] = now;
        for t in 0..self.tables.len() {
            loop {
                // No sleeper holds a timer back here: its thread may be late, as on a real device.
                let mut ready = self.enabled_inflight(t, None);
                ready.retain(|&(due, j)| {
                    let e = &self.tables[t].view().inflight.get()[j];
                    !e.loopback && (e.once && e.cancel || due.is_none_or(|d| d <= now))
                });
                if ready.is_empty() {
                    break;
                }
                self.complete_first(t, ready)?;
            }
        }
        Ok(())
    }

    /// Whether in-flight entry `e` of table `t` completes with no time passing, as the device and
    /// not the program has it: no timer, unless its cancel was requested.
    fn lands(&self, t: Id, e: &InFlight<'p>) -> bool {
        !e.loopback && (self.asked(t, e) || self.ready_at(t, e, None) == Some(None))
    }

    /// Whether the clock moves as in-flight entry `e` of table `t` completes: a timer's, or a
    /// wait's at its deadline, whose cancel was not requested. A `Loopback` one's is the program's.
    pub(super) fn takes_time(&self, t: Id, e: &InFlight<'p>) -> bool {
        !e.loopback && !self.asked(t, e) && self.deadline_of(t, e).is_some()
    }

    /// Whether an entry of table `t` `lands`, so that a thread waiting in its `slot_next` can go
    /// on.
    pub(super) fn lands_any(&self, t: Id) -> bool {
        let inflight = self.tables[t].view().inflight.get();
        inflight.iter().any(|e| self.lands(t, e))
    }

    /// A `slot_next` of table `t` that finds none ready beside a task that runs (§4 *device*):
    /// the device completes every entry that `lands`, one after another. Timers stay, as their
    /// deadlines pass only when no thread can run.
    pub(super) fn complete_landed(&mut self, t: Id) -> R<()> {
        loop {
            let mut ready = self.enabled_inflight(t, None);
            ready.retain(|&(_, j)| self.lands(t, &self.tables[t].view().inflight.get()[j]));
            if ready.is_empty() {
                return Ok(());
            }
            self.complete_first(t, ready)?;
        }
    }

    /// Completes one of `ready`, entries of table `t` in the device's order (`enabled_inflight`).
    fn complete_first(&mut self, t: Id, mut ready: Vec<(Option<i64>, usize)>) -> R<()> {
        // Below its timer resolution a real device completes in submission order: the first
        // reap whose oldest entry is not the first by deadline chooses, once per path, which
        // order this device keeps (`device-oldest`, free), so explore meets both ends of the
        // order for a factor of two (decision 11798).
        let oldest = (ready.iter().enumerate())
            .min_by_key(|&(_, &(_, j))| j)
            .map_or(0, |(i, _)| i);
        if oldest > 0 && self.oldest_first() {
            ready[..=oldest].rotate_right(1);
        }
        // The first completes unless a choice picks a later one; reorderings are bounded per
        // path like preemptions (delay bounding), so long-lived servers stay explorable. The
        // first is the chain's last option.
        let n = ready.len();
        let j = (self.pick(Choice::Device, n) + 1) % n;
        self.complete_inflight(t, ready[j].1, Finish::Device)
    }

    /// Whether this path's device completes the oldest entry first rather than the earliest
    /// deadline: a free `device-oldest` choice the first time the two differ, kept after.
    fn oldest_first(&mut self) -> bool {
        if let Some(by_age) = self.device_order[0] {
            return by_age;
        }
        let by_age = self.choose(Choice::DeviceOldest);
        self.device_order[0] = Some(by_age);
        by_age
    }

    /// Completes the `j`th in-flight entry of table `t`, which `ready_at` or `timed_loopback`
    /// admits: a cancel request on a `once` op may win (`device-cancel`), and on the loopback
    /// network wins only when the op is not enabled, the completion first with no choice (R-Device
    /// clause 12); a wait whose op is not enabled ends `ETIMEDOUT`, its deadline reached; then
    /// `finish` fails a faultable op with its errno or takes a byte op short, neither with a
    /// `device-fault` choice (R-Device clause 12), or, as the device completes it, an injected
    /// fault may fail it (`device-fault`). The completion waits in a wrapper that the scheduler
    /// readies.
    pub(super) fn complete_inflight(&mut self, t: Id, j: usize, finish: Finish) -> R<()> {
        // What a path's explanation says the completion did (`Note::Done`).
        let full = match self.notes {
            Some(_) => Some(self.loopback_bytes(t, j)?),
            None => None,
        };
        self.tables.parts_mut(t).timed = None;
        let ends = {
            self.takes_time(t, &self.tables[t].view().inflight.get()[j])
        };
        let e = (self.tables.parts_mut(t).inflight.get_mut()).remove(j);
        if !e.loopback {
            self.tables.parts_mut(t).timers.completes(ends);
        }
        // A timed park's key is used up however its entry ends (R-Device clause 6).
        let timer = match e.op.kind() {
            DeviceKind::Parked => Some(self.timer_ends(t, e.slot)?),
            DeviceKind::Socket
            | DeviceKind::Wait
            | DeviceKind::Timer
            | DeviceKind::FileAccess
            | DeviceKind::Prompt
            | DeviceKind::AtCall => None,
        };
        let mut enabled = self.enabled_on(e.ask);
        // The child it waits for does something before its deadline: that is now.
        if !enabled
            && !(e.once && e.cancel)
            && !matches!(finish, Finish::End(_))
            && let Some(at) = self.comes(e.ask)
            && (e.loopback || e.ask.until.is_none_or(|u| at <= u))
        {
            self.clock_to(at);
            enabled = true;
        }
        // A timed park's request is its key's: a wake took it away (`SlotState::Woken`).
        let requested = match &timer {
            Some(TimerEnd::DueOrCancelled) => true,
            Some(TimerEnd::Due | TimerEnd::Woken(_)) => false,
            None => e.once && e.cancel,
        };
        // The end of a sleep, or of a timed park nobody woke, carries nothing a cancel would lose,
        // so the request wins.
        let idle = e.op == DeviceOp::Timeout
            || matches!(timer, Some(TimerEnd::Due | TimerEnd::DueOrCancelled));
        let cancelled =
            requested && (!enabled || idle || (!e.loopback && self.choose(Choice::DeviceCancel)));
        let fault = match finish {
            _ if cancelled => None,
            Finish::End(errno) => Some(errno),
            // Nothing came by its deadline.
            Finish::Device if !enabled => Some(ETIMEDOUT),
            Finish::Fail(errno) => e.op.fault().and(Some(errno)),
            Finish::Short(_) => None,
            Finish::Device => self.inject_fault(e.op, e.ask.fd),
        };
        let count = match finish {
            Finish::Short(r) => Count::Short(r),
            _ if e.loopback => Count::Whole,
            _ => Count::Explore,
        };
        let saved = self.hb.op_enter(e.strand);
        // A descriptor a `Loopback` completion makes carries its label (R-Device clause 14).
        let label = e.loopback.then(|| self.conts[e.k].label);
        let done = if cancelled {
            // The descriptor an op consumed is closed even when the op is cancelled.
            if e.op.closes() {
                self.device_io(e.op, e.args, None, Count::Whole, label)?;
            }
            None
        } else {
            // What the op leaves unsynced is in its process's cache (R-Device clause 13).
            self.op_by = self.conts[e.k].label;
            let r = match &timer {
                Some(end) => Ok(Value::Bool(matches!(end, TimerEnd::Woken(_)))),
                None => self.device_io(e.op, e.args, fault, count, label),
            };
            self.op_by = 0;
            // A timer that ran out moves the clock to its deadline, as a wait does; a woken park
            // does not.
            let due = if enabled {
                e.due
            } else {
                e.ask.until.filter(|_| !e.loopback)
            };
            if let Some(due) = due
                && !matches!(timer, Some(TimerEnd::Woken(_)))
            {
                self.clock_to(due);
            }
            Some(r?)
        };
        if let Some(full) = full.filter(|_| e.loopback && !cancelled) {
            let full = usize::try_from(full).unwrap_or(0);
            let how = match (fault, finish) {
                (Some(errno), _) => How::Failed(errno),
                (None, Finish::Short(r)) if full > 1 => How::Short {
                    moved: short_of(full, r),
                    full,
                },
                _ => How::Whole,
            };
            self.note_done(e.op, how, e.k);
        }
        let mut l = self.hb.op_leave(saved);
        if let Some(TimerEnd::Woken(woke)) = &timer {
            race::clock_join(&mut l, woke);
        }
        let inst = self.conts[e.k].inst;
        let w = self.conts.push(Cont {
            state: ContState::Fresh(vec![K::Complete {
                k: e.k,
                v: done,
                sleep: e.once && idle,
            }]),
            inst,
            clock: Vec::new(),
            // The completion goes on the task its op's continuation runs as.
            strand: self.conts[e.k].strand,
            taken: None,
            once: false,
            site: None,
            label: self.conts[e.k].label,
            joined: false,
            moves: false,
            thread: self.thread,
            home: self.thread,
        });
        self.tables.parts_mut(t).ready.push_back((w, l));
        self.slot_completed(t, w);
        Ok(())
    }

    /// A `sys_run` or `sys_run_in`, called or, once it blocked, tried again.
    pub(super) fn sys_wait(&mut self, b: Blocked<'p>) -> R<Mode<'p>> {
        match b.table {
            None => self.sys_run(b),
            Some(t) => self.sys_run_in(t, b),
        }
    }

    /// `sys_run` (R-Sys): the device runs the op to completion on the calling strand. Nothing is
    /// in flight, so no strand forks. An op that waits (`waits`) blocks the caller in `DeviceWait`,
    /// and is tried again when it goes on. A fault may fail a faultable op as in `slot_reap`
    /// (`device-fault`).
    fn sys_run(&mut self, b: Blocked<'p>) -> R<Mode<'p>> {
        if !b.op.runs() {
            return ill(format!("`sys_run` does not take `{}`", b.op.name()));
        }
        let wait = self.waits(b.op, &b.vals, false)?;
        if let Some(ask) = self.blocks(wait) {
            return self.block_with(SimState::DeviceWait(None, ask), Mode::Again(Box::new(b)));
        }
        let v = self.run_waited(b.op, b.vals, wait)?;
        self.after_sleep(wait, Mode::Ret(v))
    }

    /// What a call that `wait`s blocks for: until another thread enables its op, or until its
    /// deadline, which the `device` choice may bring forward, at most `Rare::Reorder` times per
    /// path.
    fn blocks(&mut self, wait: Wait) -> Option<Ask> {
        match wait {
            Wait::Until(ask) if self.ends_at(ask).is_none() || !self.choose(Choice::Device) => {
                Some(ask)
            }
            Wait::Ready | Wait::Until(_) | Wait::Fires(_) | Wait::Slept(_) => None,
        }
    }

    /// The completion of `op`, run on the calling thread, once `wait` lets it: a wait that ended
    /// at its deadline moves the clock there and answers `ETIMEDOUT`, a sleep `()`.
    fn run_waited(&mut self, op: DeviceOp, vals: Vec<Value<'p>>, wait: Wait) -> R<Value<'p>> {
        let due = match wait {
            Wait::Ready => None,
            Wait::Until(ask) => self.ends_at(ask),
            Wait::Fires(d) | Wait::Slept(d) => Some(d),
        };
        if let Some(d) = due {
            self.clock_to(d);
        }
        let late = due.is_some() && op != DeviceOp::Timeout;
        let fault = if late && !self.enabled_on(self.ask(op, &vals)?) {
            Some(ETIMEDOUT)
        } else {
            self.inject_fault(op, self.fd_arg(&vals))
        };
        self.device_io(op, vals, fault, Count::Explore, None)
    }

    /// A sleep that waited ends at a scheduling point, as a real thread woken at its deadline
    /// may run after its siblings did (decision 11797): what a sibling completes after the
    /// sleeper's deadline it may complete before the sleeper's next step.
    fn after_sleep(&mut self, wait: Wait, mode: Mode<'p>) -> R<Mode<'p>> {
        match wait {
            Wait::Slept(_) => self.yield_point(mode),
            Wait::Ready | Wait::Until(_) | Wait::Fires(_) => Ok(mode),
        }
    }

    /// Whether `op` run on the calling thread (`sys_run`, `sys_run_in`) can complete, or how it
    /// waits: a positive `op_timeout`, and an op that is not enabled (`enabled_on`), wait `Until`
    /// their deadline on the device clock while another thread can run or another sleeper's or
    /// timer's deadline comes first (`due`), as a real sleep frees its CPU. Else the deadline
    /// `Fires` now, or ends a wait `load` resumed at it (`Slept`). A deadline that had passed when
    /// the op was tried fires at once. Where a cancel was requested (`cancel`) no deadline comes any
    /// more: the request is there first.
    fn waits(&mut self, op: DeviceOp, vals: &[Value<'p>], cancel: bool) -> R<Wait> {
        let ask = match (op, vals) {
            (DeviceOp::Timeout, [Value::Int(d)]) if *d > 0 => Ask::sleep(self.deadline(*d)),
            _ => self.ask(op, vals)?,
        };
        if self.enabled_on(ask) {
            return Ok(Wait::Ready);
        }
        let me = self.cur_sim;
        if let Some((_, until)) = self.woke.take_if(|w| w.0 == me) {
            return Ok(Wait::Slept(until));
        }
        // With nothing else to run, the call waits as a real one does.
        if self.is_hosted()
            && !cancel
            && ask.fd.is_some_and(|f| self.is_child(f))
            && !self.others_run(me)
        {
            let next = [ask.until, self.next_wake(), self.next_timer()];
            if self.host_first(Some(ask), next.into_iter().flatten().min()) && self.enabled_on(ask)
            {
                return Ok(Wait::Ready);
            }
        }
        Ok(match self.ends_at(ask) {
            _ if cancel => Wait::Until(ask),
            Some(u) if op != DeviceOp::Timeout && u <= self.device_clock[0] => Wait::Fires(u),
            Some(u) if (self.log).unrecorded(|| self.due(me, u)) => Wait::Fires(u),
            _ => Wait::Until(ask),
        })
    }

    /// `sys_try` (R-Sys clause 5): the device runs an enabled op on the calling strand and the
    /// call answers `Some` of its completion; an op `enabled_on` refuses answers `None` and
    /// changes nothing, whatever its deadline, since nothing waits. A `would-block` choice may
    /// answer `None` for an enabled op too, as a full kernel send buffer does, at most
    /// `Rare::WouldBlock` times per path.
    pub(super) fn sys_try(&mut self, op: DeviceOp, vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        if !op.tries() {
            return ill(format!("`sys_try` does not take `{}`", op.name()));
        }
        let ask = self.ask(op, &vals)?;
        let done = self.enabled_on(Ask { until: None, ..ask }) && !self.choose(Choice::WouldBlock);
        if !done {
            return Ok(Mode::Ret(self.option_val(op.result(), None)));
        }
        let fault = self.inject_fault(op, self.fd_arg(&vals));
        let v = self.device_io(op, vals, fault, Count::Explore, None)?;
        Ok(Mode::Ret(self.option_val(op.result(), Some(v))))
    }

    /// `sys_run_in` (R-Sys clause 7): `sys_run` as an entry of table `t` for the call's duration.
    /// On a table `slot_cancel_all` has asked to cancel it answers `None` and runs nothing. An op
    /// that waits (`waits`) blocks the caller in `DeviceWait`, registered in `t`, until it goes on
    /// or a cancel is requested; woken by a request while the op is enabled, the `device-cancel`
    /// choice decides between them, as for an entry in flight (R-Device clause 7). A `None` acquires
    /// what the request released.
    fn sys_run_in(&mut self, t: Id, b: Blocked<'p>) -> R<Mode<'p>> {
        let op = b.op;
        if !op.waits() {
            return ill(format!("`sys_run_in` does not take `{}`", op.name()));
        }
        let me = self.cur_sim;
        let woken = self.tables[t].view().blocking.get().waiting.contains(&me);
        if woken {
            let b = self.tables.parts_mut(t).blocking.get_mut();
            b.waiting.retain(|&s| s != me);
        }
        let cancel = self.tables[t].view().blocking.get().cancel;
        // A request before the call answers at once, so a wait it ends never passes time.
        let wait = if cancel && !woken {
            None
        } else {
            Some(self.waits(op, &b.vals, cancel)?)
        };
        let Some(wait) = wait.filter(|w| {
            !cancel || (!matches!(w, Wait::Until(_)) && !self.choose(Choice::DeviceCancel))
        }) else {
            let l = self.tables[t].view().blocking.get().clock.clone();
            self.hb.acquire(&l);
            return Ok(Mode::Ret(self.option_val(op.result(), None)));
        };
        if let Some(ask) = self.blocks(wait) {
            self.tables.parts_mut(t).blocking.get_mut().waiting.push(me);
            return self.block_with(SimState::DeviceWait(Some(t), ask), Mode::Again(Box::new(b)));
        }
        let v = self.run_waited(op, b.vals, wait)?;
        let v = self.option_val(op.result(), Some(v));
        self.after_sleep(wait, Mode::Ret(v))
    }

    /// The errno a `device-fault` choice fails `op` on descriptor `fd` with, where its kind has one
    /// (R-Device clause 9) and it is no child's, at most `Rare::IoFaults` times per path
    /// (`--io-faults`).
    fn inject_fault(&mut self, op: DeviceOp, fd: Option<usize>) -> Option<i64> {
        op.fault()
            .filter(|_| !fd.is_some_and(|f| self.is_child(f)) && self.choose(Choice::DeviceFault))
    }

    /// The device's effect on one op (contract: Simulated device), on an op that `enabled_on`
    /// admits. A `fault` fails the op with that errno; `count` says how many bytes a byte op
    /// moves. `label` is a `Loopback` completion's (`None` off the loopback network): a socket it
    /// makes carries it, and its `op_cwd` is the simulated tree's whatever the run's world.
    fn device_io(
        &mut self,
        op: DeviceOp,
        args: Vec<Value<'p>>,
        fault: Option<i64>,
        count: Count,
        label: Option<i64>,
    ) -> R<Value<'p>> {
        let loopback = label.is_some();
        if let Some(errno) = fault {
            return Ok(self.result_val(result_targs(op), Err(Value::Int(errno))));
        }
        let res: Result<Value<'p>, i64> = match op {
            _ if self.refuses(op, &args) => Err(super::files::EBADF),
            DeviceOp::Resolve => self.resolve_host(&args[0], &args[1])?,
            DeviceOp::Bind => self.bind(&args, label)?,
            DeviceOp::SendTo => self.send_to(&args, count)?,
            DeviceOp::RecvFrom => self.recv_from(&args)?,
            DeviceOp::Spawn => self.spawn(&args)?,
            DeviceOp::ChildPipe => self.child_pipe(&args)?,
            DeviceOp::SearchPath => self.search_path(loopback),
            DeviceOp::Signals => self.signals(&args, loopback)?,
            DeviceOp::FindProgram => self.find_program(&args)?,
            DeviceOp::Kill => self.kill(&args)?,
            DeviceOp::Close => {
                let f = self.fd_of(&args[0])?;
                self.close_fd(f).map(|()| Value::Unit)
            }
            DeviceOp::Cwd => self.fs_cwd(loopback),
            DeviceOp::Preopen => self.fs_preopen(&args[0], loopback)?,
            DeviceOp::Openat => self.fs_open(&args)?,
            DeviceOp::Mkdirat | DeviceOp::Removeat => self.fs_entry_op(op, &args)?,
            DeviceOp::Renameat | DeviceOp::Linkat => self.fs_rename(&args)?,
            DeviceOp::SetSize => self.fs_set_size(&args)?,
            DeviceOp::Lock => self.fs_lock(&args)?,
            DeviceOp::Size => self.fs_size(&args[0])?,
            DeviceOp::Sync => self.fs_sync(&args[0])?,
            DeviceOp::List => self.fs_list(&args)?,
            DeviceOp::Statat => self.fs_statat(&args)?,
            DeviceOp::Fstat => self.fs_fstat(&args)?,
            DeviceOp::Readlinkat => self.fs_readlinkat(&args)?,
            DeviceOp::Symlinkat => self.fs_symlinkat(&args)?,
            // Its caller moves the clock to its deadline (`clock_to`).
            DeviceOp::Timeout => return Ok(Value::Unit),
            DeviceOp::ParkTimeout => return ill("`op_park_timeout` completes only in flight"),
            DeviceOp::Now => return Ok(Value::Int(self.device_clock[0])),
            DeviceOp::Realtime => return Ok(Value::Int(self.wall_clock())),
            DeviceOp::Getrandom => {
                self.getrandom(&args[0])?;
                return Ok(Value::Unit);
            }
            DeviceOp::Listen => {
                let addr = match SockAddr::bound(&self.path_arg(&args[0])?) {
                    Ok(a) => a,
                    Err(e) => return Ok(self.result_val(result_targs(op), Err(Value::Int(e)))),
                };
                let (Value::Int(backlog), Value::Int(flags)) = (&args[1], &args[2]) else {
                    return ill("a listen backlog and flags are integers");
                };
                let (backlog, flags) = (*backlog, *flags);
                // Port 0 binds the lowest free port, which `op_sockname` reads back (§27.7).
                let picked = match addr.port {
                    0 => self.free_port(false),
                    p => Some(p),
                }
                .map(|port| addr.at(port));
                // A listening socket, or a connect's own end, which binds without
                // `SO_REUSEADDR`, holds its address; an accepted end does not (Linux's bind).
                let shares = flags == 1;
                let taken = |addr: SockAddr| {
                    (self.fds.iter()).any(|d| match d {
                        Desc::Listener(l) => l.overlaps(addr, shares),
                        Desc::Conn(cn) => cn.holds(addr),
                        _ => false,
                    })
                };
                match picked {
                    _ if backlog < 1 || !(0..=1).contains(&flags) => Err(EINVAL),
                    None => Err(EADDRINUSE),
                    Some(addr) if taken(addr) => Err(EADDRINUSE),
                    Some(addr) => {
                        let l = Listener::new(addr, shares, backlog, label.unwrap_or(-1));
                        Ok(Value::Fd(self.fds.push(Desc::Listener(l))))
                    }
                }
            }
            DeviceOp::Connect => {
                // The host's own address answers a destination of `0.0.0.0` or `::`.
                let to = match SockAddr::of(&self.path_arg(&args[0])?) {
                    Ok(a) => a.reached(),
                    Err(e) => return Ok(self.result_val(result_targs(op), Err(Value::Int(e)))),
                };
                match (self.listener_serving(to), self.free_port(false)) {
                    _ if to.port == 0 => Err(EINVAL),
                    (None | Some((_, true)), _) => Err(ECONNREFUSED),
                    (Some(_), None) => Err(EADDRNOTAVAIL),
                    (Some((l, false)), Some(port)) => {
                        let c = self.fds.len();
                        let Desc::Listener(lst) = &mut self.fds[l] else {
                            return ill("the descriptor serving a connect is no listener");
                        };
                        lst.queue(c + 1);
                        let (server, options) = (lst.label, lst.options);
                        let here = to.own(port);
                        self.fds.push(Desc::Conn(Conn::new(
                            c + 1,
                            label.unwrap_or(-1),
                            here,
                            to,
                            Side::Connected,
                        )));
                        let mut accepted = Conn::new(c, server, to, here, Side::Accepted);
                        accepted.options = options;
                        self.fds.push(Desc::Conn(accepted));
                        Ok(Value::Fd(c))
                    }
                }
            }
            DeviceOp::SetOption | DeviceOp::GetOption => {
                let s = self.fd_of(&args[0])?;
                match (&args[1], args.get(2)) {
                    (&Value::Int(opt), Some(&Value::Int(v))) => match self.fds[s].option(opt) {
                        _ if !option_ok(opt, v) => Err(EINVAL),
                        Ok(at) => {
                            *at = v;
                            Ok(Value::Unit)
                        }
                        Err(e) => Err(e),
                    },
                    (&Value::Int(opt), None) => self.fds[s].option(opt).map(|v| Value::Int(*v)),
                    _ => return ill("an option and its value are integers"),
                }
            }
            DeviceOp::Shutdown => self.shutdown(&args[0], &args[1])?,
            DeviceOp::Sockname => self.sockname(&args[0], &args[1], &args[2])?,
            DeviceOp::Accept => {
                let l = self.fd_of(&args[0])?;
                let s = match &mut self.fds[l] {
                    Desc::Listener(lst) => match lst.accept() {
                        Ok(Some(s)) => s,
                        Ok(None) => return ill("`op_accept` completed with no pending connection"),
                        Err(e) => return Ok(self.result_val(result_targs(op), Err(Value::Int(e)))),
                    },
                    _ => return Ok(self.result_val(result_targs(op), Err(Value::Int(EINVAL)))),
                };
                if let Desc::Conn(cn) = &mut self.fds[s] {
                    cn.handed_out(label);
                }
                Ok(Value::Fd(s))
            }
            DeviceOp::Recv => self.recv(&args[0], &args[1], count)?,
            DeviceOp::Send => self.send(&args[0], &args[1], count)?,
            DeviceOp::ReadAt => self.read_at(&args[0], &args[1], &args[2], count)?,
            DeviceOp::WriteAt => self.write_at(&args[0], &args[1], &args[2], count)?,
            DeviceOp::Poll => {
                let fd = self.fd_of(&args[0])?;
                let Value::Int(mask) = args[1] else {
                    return ill("a poll mask is an integer");
                };
                if poll_mask_ok(mask) {
                    let has = self.child_polled(fd, mask);
                    Ok(Value::Int(
                        has.unwrap_or_else(|| polled(&self.fds[fd], mask)),
                    ))
                } else {
                    Err(EINVAL)
                }
            }
        };
        Ok(self.result_val(result_targs(op), res.map_err(Value::Int)))
    }

    /// The deadline of a timer of delay `d` started now: the device clock plus `d`, none for a
    /// non-positive one, saturating (§4 *Device clock*).
    fn deadline(&self, d: i64) -> i64 {
        self.device_clock[0].saturating_add(d.max(0))
    }

    /// A timer that completes moves the device clock to its deadline `due` unless it is past
    /// it already, so the clock never goes back and two such moves commute.
    pub(super) fn clock_to(&mut self, due: i64) {
        let now = self.device_clock.commuting_mut(0);
        *now = (*now).max(due);
    }

    /// The bytes a byte op moves of the `full` it could move, as `count` says.
    fn byte_count(&mut self, full: usize, count: Count) -> usize {
        match count {
            Count::Whole => return full,
            Count::Short(r) => return short_of(full, r),
            Count::Explore => {}
        }
        if full > 1 && self.choose(Choice::Short) {
            1
        } else {
            full
        }
    }

    /// Closes descriptor `f` (`op_close`, decision 4155): the peer of a connection sees end of
    /// file, and a listener's pending connections close with it. What it held (a file, unread
    /// bytes) is freed. A file answers the error its data met on its way to the device
    /// (`close_file`); every other close answers `Ok`.
    fn close_fd(&mut self, f: usize) -> Result<(), i64> {
        match std::mem::replace(&mut self.fds[f], Desc::Closed) {
            Desc::Conn(cn) => {
                let (peer, unread) = cn.close();
                self.mem -= unread;
                if let Desc::Conn(p) = &mut self.fds[peer] {
                    p.peer_gone();
                }
            }
            Desc::Listener(l) => {
                for s in l.close() {
                    // A pending half is a connection, whose close answers `Ok`.
                    let _ = self.close_fd(s);
                }
            }
            Desc::Udp(u) => self.mem -= u.unread(),
            Desc::File(of) => return self.close_file(of),
            Desc::Child(p, of) => self.child_closed(p, of),
            // One of the host's ends as it is dropped.
            Desc::Dir { .. }
            | Desc::HostDir(_)
            | Desc::Proc(_)
            | Desc::HostChild(_)
            | Desc::HostPipe(_)
            | Desc::Search(_)
            | Desc::Signals(_)
            | Desc::Closed => {}
        }
        Ok(())
    }

    /// `op_recv`: up to the buffer's length of the bytes the peer sent; `Ok(0)` once the peer
    /// closed and the inbox is drained, and once `ECONNRESET` for the end that reset it, a
    /// zero-length receive included (Linux's `tcp_recvmsg` reports the error before its length).
    fn recv(&mut self, fd: &Value<'p>, buf: &Value<'p>, count: Count) -> R<Result<Value<'p>, i64>> {
        let c = self.fd_of(fd)?;
        let Some(avail) = self.conn(c).map(Conn::unread) else {
            return self.recv_child(c, buf, count);
        };
        if let Desc::Conn(cn) = &mut self.fds[c]
            && let Some(e) = cn.report()
        {
            return Ok(Err(e));
        }
        let (_, _, _, want) = self.span_arg(buf)?;
        let n = self.byte_count(want.min(avail), count);
        let to = self.span_mut_arg(buf)?;
        self.pay_bytes(n)?;
        self.mem -= n;
        let Desc::Conn(cn) = &mut self.fds[c] else {
            return ill("a receive on a non-connection");
        };
        let got = cn.take(n);
        self.device_write(to, &got)?;
        Ok(Ok(bytes::usize_val(n)))
    }

    /// `recv` from a descriptor that is no connection, a child's: its next record, or a pipe's
    /// bytes, which may come short.
    fn recv_child(&mut self, f: usize, buf: &Value<'p>, count: Count) -> R<Result<Value<'p>, i64>> {
        let (_, _, _, mut want) = self.span_arg(buf)?;
        let held = self.pipe_unread(f).min(want);
        if held > 1 {
            want = self.byte_count(held, count);
        }
        let b = match self.child_recv(f, want) {
            None => return Ok(Err(EINVAL)),
            Some(Err(e)) => return Ok(Err(e)),
            Some(Ok(b)) => b,
        };
        let to = self.span_mut_arg(buf)?;
        self.pay_bytes(b.len())?;
        self.device_write(to, &b)?;
        Ok(Ok(bytes::usize_val(b.len())))
    }

    /// `op_getrandom`: every byte of the buffer from the device's entropy. Under the host's
    /// device (`weir run`, whose file ops write the host) the host's, `/dev/urandom`'s; in the
    /// simulated world and under the host's overlay (`weir explore`, `weir test`, the playground,
    /// the test harnesses) the simulated stream from the bytes this path drew so far
    /// (`sim_entropy`), so a run, each explored path and its replay draw the same bytes.
    fn getrandom(&mut self, buf: &Value<'p>) -> R<()> {
        let (o, off, n) = self.span_mut_arg(buf)?;
        self.pay_bytes(n)?;
        let host = self.left.world.is_some_and(|h| h.overlay.is_none());
        let mut dst = vec![0; n];
        if host {
            host_entropy(&mut dst)
                .map_err(|e| Stop::Halt(format!("the host's entropy could not be read: {e}")))?;
        } else {
            let at = &mut self.device_entropy[0];
            sim_entropy(*at, &mut dst);
            *at = at.wrapping_add(n as u64);
        }
        self.write_span(o, off, &dst)?;
        Ok(())
    }

    /// The wall clock `op_realtime` reads and the simulated tree stamps its times with
    /// (systems.md §27.5): the host's under `weir run`'s host device, as its entropy is; else the
    /// simulated epoch plus the device clock, so it moves only by completed timeouts.
    pub(super) fn wall_clock(&self) -> i64 {
        if self.left.world.is_some_and(|h| h.overlay.is_none()) {
            host_wall_clock()
        } else {
            SIM_WALL_EPOCH_NS.saturating_add(self.device_clock[0])
        }
    }

    /// `op_send`: all the buffer's bytes join the peer's inbox; `EPIPE` once the peer closed,
    /// this end shut its writing down or the connection was reset. Bytes reaching a peer that
    /// shut both its directions down reset the connection (`Conn::push`).
    fn send(&mut self, fd: &Value<'p>, buf: &Value<'p>, count: Count) -> R<Result<Value<'p>, i64>> {
        let c = self.fd_of(fd)?;
        let Some((peer, sends)) = self.conn(c).map(|cn| (cn.peer, cn.sends())) else {
            if !self.is_child(c) {
                return Ok(Err(EINVAL));
            }
            let (_, src, off, len) = self.span_arg(buf)?;
            let n = self.byte_count(len, count);
            let b = self.read_span(src, off, n)?;
            self.pay_bytes(n)?;
            let r = self.child_send(c, &b).unwrap_or(Err(EINVAL));
            return Ok(r.map(bytes::usize_val));
        };
        if !sends {
            return Ok(Err(EPIPE));
        }
        let (_, src, off, len) = self.span_arg(buf)?;
        let n = self.byte_count(len, count);
        let bytes = self.read_span(src, off, n)?;
        self.pay_bytes(n)?;
        let Desc::Conn(p) = &mut self.fds[peer] else {
            return ill("an open connection's peer is not a connection");
        };
        if p.push(&bytes) {
            self.mem += n;
        } else if let Desc::Conn(me) = &mut self.fds[c] {
            me.reset();
        }
        Ok(Ok(bytes::usize_val(n)))
    }

    /// `op_bind(addr, flags)`: a UDP socket; port 0 binds the lowest free one.
    fn bind(&mut self, args: &[Value<'p>], label: Option<i64>) -> R<Result<Value<'p>, i64>> {
        let addr = match SockAddr::bound(&self.path_arg(&args[0])?) {
            Ok(a) => a,
            Err(e) => return Ok(Err(e)),
        };
        let shares = match args[1] {
            Value::Int(f @ (0 | 1)) => f == 1,
            _ => return Ok(Err(EINVAL)),
        };
        let port = match addr.port {
            0 => self.free_port(true),
            p => Some(p),
        };
        let taken = |a: SockAddr| {
            (self.fds.iter()).any(|d| matches!(d, Desc::Udp(u) if u.overlaps(a, shares)))
        };
        let Some(addr) = port.map(|p| addr.at(p)).filter(|a| !taken(*a)) else {
            return Ok(Err(EADDRINUSE));
        };
        let u = Udp::new(addr, shares, label.unwrap_or(-1));
        Ok(Ok(Value::Fd(self.fds.push(Desc::Udp(u)))))
    }

    /// The UDP socket `fd` names, or why it sends and receives no datagram.
    fn udp(&mut self, fd: &Value<'p>) -> R<Result<usize, i64>> {
        let s = self.fd_of(fd)?;
        Ok(match &self.fds[s] {
            Desc::Udp(_) => Ok(s),
            Desc::Listener(_) | Desc::Conn(_) => Err(EINVAL),
            other => Err(other.no_socket()),
        })
    }

    /// `op_send_to(s, b, addr, until)`: the datagram joins the queue of the UDP socket its address
    /// reaches, or nobody's: it is sent all the same. `Count::Short` misplaces it (`Fate`).
    fn send_to(&mut self, args: &[Value<'p>], count: Count) -> R<Result<Value<'p>, i64>> {
        let to = match SockAddr::of(&self.path_arg(&args[2])?) {
            Ok(a) if a.port != 0 => a,
            _ => return Ok(Err(EINVAL)),
        };
        let s = match self.udp(&args[0])? {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let (_, src, off, len) = self.span_arg(&args[1])?;
        let Desc::Udp(u) = &self.fds[s] else {
            return ill("a datagram from no UDP socket");
        };
        let from = match u.sends(to, len) {
            Ok(a) => a,
            Err(e) => return Ok(Err(e)),
        };
        let bytes = self.read_span(src, off, len)?;
        self.pay_bytes(len)?;
        let fate = match count {
            Count::Short(r) => Fate::drawn(r),
            Count::Explore | Count::Whole => Fate::Last,
        };
        if let Some(at) = self.udp_serving(to.reached())
            && let Desc::Udp(u) = &mut self.fds[at]
        {
            self.mem += u.push(from, bytes, fate);
        }
        Ok(Ok(bytes::usize_val(len)))
    }

    /// `op_recv_from(s, b, from, until)`: the oldest datagram, what `b` takes of it, and its
    /// sender's record; its own length.
    fn recv_from(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let (to, by) = (self.span_mut_arg(&args[1])?, self.span_mut_arg(&args[2])?);
        if by.2 < AddrField::LEN_V6 {
            return Ok(Err(ERANGE));
        }
        let s = match self.udp(&args[0])? {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let Desc::Udp(u) = &mut self.fds[s] else {
            return ill("a datagram to no UDP socket");
        };
        let Some((from, bytes)) = u.take() else {
            return ill("`op_recv_from` completed with no datagram");
        };
        self.mem -= bytes.len();
        let n = bytes.len().min(to.2);
        self.pay_bytes(n)?;
        self.device_write(to, &bytes[..n])?;
        let (rec, len) = from.record();
        self.device_write(by, &rec[..len])?;
        Ok(Ok(bytes::usize_val(bytes.len())))
    }

    /// `op_shutdown(s, how)` (systems.md §27.7): shuts a connection's reading, writing or both
    /// down; a write shutdown makes its peer read end of file once its inbox is drained.
    /// `ENOTCONN` once the connection is over. On a listener a write shutdown changes nothing
    /// and a read one stops it, closing the connections still waiting as its close does;
    /// `ENOTCONN` once stopped. `EINVAL` for another `how` first, `ENOTSOCK` on any other
    /// descriptor.
    fn shutdown(&mut self, fd: &Value<'p>, how: &Value<'p>) -> R<Result<Value<'p>, i64>> {
        let c = self.fd_of(fd)?;
        let how = match Shut::of(bytes::int_arg(how)?) {
            Ok(h) => h,
            Err(e) => return Ok(Err(e)),
        };
        let peer = match &mut self.fds[c] {
            Desc::Conn(cn) => match cn.shut(how) {
                Ok(write) => write.then_some(cn.peer),
                Err(e) => return Ok(Err(e)),
            },
            Desc::Listener(l) => match l.shut(how) {
                Ok(waiting) => {
                    for s in waiting {
                        // A pending half is a connection, whose close answers `Ok`.
                        let _ = self.close_fd(s);
                    }
                    return Ok(Ok(Value::Unit));
                }
                Err(e) => return Ok(Err(e)),
            },
            Desc::Udp(_) => return Ok(Err(ENOTCONN)),
            Desc::Closed => return ill("a shutdown of a closed descriptor"),
            _ => return Ok(Err(ENOTSOCK)),
        };
        // A peer that closed is no connection any more.
        if let Some(p) = peer
            && let Desc::Conn(pc) = &mut self.fds[p]
        {
            pc.peer_shut();
        }
        Ok(Ok(Value::Unit))
    }

    /// `op_sockname(s, peer, b)` (systems.md §27.2): the socket's own address (`peer` 0) or its
    /// peer's (1) as an address record (`AddrField`); `EINVAL` for another `peer`,
    /// `ENOTCONN` for a listener's peer or a connection's once it is over, `ENOTSOCK` on any
    /// other descriptor, `ERANGE` when `b` is shorter.
    fn sockname(
        &mut self,
        fd: &Value<'p>,
        peer: &Value<'p>,
        b: &Value<'p>,
    ) -> R<Result<Value<'p>, i64>> {
        let c = self.fd_of(fd)?;
        let peer = match bytes::int_arg(peer)? {
            0 => false,
            1 => true,
            _ => return Ok(Err(EINVAL)),
        };
        let addr = match &self.fds[c] {
            Desc::Conn(cn) if peer => match cn.remote() {
                Ok(a) => a,
                Err(e) => return Ok(Err(e)),
            },
            Desc::Conn(cn) => cn.local,
            Desc::Listener(_) | Desc::Udp(_) if peer => return Ok(Err(ENOTCONN)),
            Desc::Listener(l) => l.addr,
            Desc::Udp(u) => u.addr,
            Desc::Closed => return ill("an address of a closed descriptor"),
            _ => return Ok(Err(ENOTSOCK)),
        };
        let to = self.span_mut_arg(b)?;
        let (rec, len) = addr.record();
        if to.2 < len {
            return Ok(Err(ERANGE));
        }
        self.device_write(to, &rec[..len])?;
        Ok(Ok(bytes::usize_val(len)))
    }

    /// `op_resolve` on the simulated network, whose one host is the program's: `localhost` and an
    /// address as text have addresses, any other name `ENOENT`.
    fn resolve_host(&mut self, name: &Value<'p>, b: &Value<'p>) -> R<Result<Value<'p>, i64>> {
        let name = self.path_arg(name)?;
        let ips = match resolved(&name) {
            Ok(ips) => ips,
            Err(e) => return Ok(Err(e)),
        };
        let to = self.span_mut_arg(b)?;
        if to.2 / AddrField::LEN_V6 < ips.len() {
            return Ok(Err(ERANGE));
        }
        let all: Vec<u8> = (ips.iter())
            .flat_map(|&ip| SockAddr::host(ip).record().0)
            .collect();
        self.device_write(to, &all)?;
        Ok(Ok(bytes::usize_val(ips.len())))
    }

    /// `op_read_at`: up to the buffer's length of the file's bytes from `off`; short at and past
    /// its end. The errors `pread` gives come first (`positional_err`), then an end past
    /// `i64::MAX` is `EINVAL`.
    fn read_at(
        &mut self,
        fd: &Value<'p>,
        buf: &Value<'p>,
        off: &Value<'p>,
        count: Count,
    ) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(fd)?;
        let off = file_off(off)?;
        if let Some(e) = self.positional_err(&self.fds[f], off, false) {
            return Ok(Err(e));
        }
        let (_, _, _, want) = self.span_arg(buf)?;
        if past_i64(off, want) {
            return Ok(Err(EINVAL));
        }
        let got = match self.file_read(f, off, want) {
            Ok(b) => b,
            Err(e) => return Ok(Err(e)),
        };
        let n = self.byte_count(got.len(), count);
        let to = self.span_mut_arg(buf)?;
        self.pay_bytes(n)?;
        self.device_write(to, &got[..n])?;
        Ok(Ok(bytes::usize_val(n)))
    }

    /// `op_write_at`: the buffer's bytes land in the file at `off`, a simulated one growing with
    /// zeros. A zero-length write changes nothing. The errors `pwrite` gives come first
    /// (`positional_err`), then an end past `i64::MAX` is `EINVAL`; a simulated file grown past
    /// `MAX_FILE_BYTES` ends the run (`Limit::Memory`).
    fn write_at(
        &mut self,
        fd: &Value<'p>,
        buf: &Value<'p>,
        off: &Value<'p>,
        count: Count,
    ) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(fd)?;
        let off = file_off(off)?;
        if let Some(e) = self.positional_err(&self.fds[f], off, true) {
            return Ok(Err(e));
        }
        let (_, src, boff, len) = self.span_arg(buf)?;
        if past_i64(off, len) {
            return Ok(Err(EINVAL));
        }
        let n = self.byte_count(len, count);
        let data = self.read_span(src, boff, n)?;
        Ok(self.file_write(f, off, &data)?.map(bytes::usize_val))
    }
}

/// The simulated device's entropy stream (`op_getrandom`; rt_dev.h `weir_dev_sim_entropy`, the
/// native simulator's, byte for byte): byte `j` of a run's stream is byte `j mod 8`, least
/// significant first, of SplitMix64's output for counter `j / 8` [from Steele, Lea and Flood,
/// OOPSLA 2014], so a draw of `dst.len()` bytes after `at` drawn so far is the same whatever the
/// earlier draws' lengths. Deterministic and not secret: a test's stream, never a key.
pub(super) fn sim_entropy(at: u64, dst: &mut [u8]) {
    for (j, d) in (at..).zip(dst) {
        let mut z = (j / 8).wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        *d = z.to_le_bytes()[(j % 8) as usize];
    }
}

/// Fills `dst` from the host's entropy, `/dev/urandom` (Rust's std has no `getrandom`, and the
/// crate adds no dependency for one read).
fn host_entropy(dst: &mut [u8]) -> std::io::Result<()> {
    use std::io::Read;
    std::fs::File::open("/dev/urandom")?.read_exact(dst)
}

/// The host's `CLOCK_REALTIME` in nanoseconds since 1970, saturating outside `i64`'s span.
#[expect(
    clippy::disallowed_methods,
    reason = "only under `weir run`'s host device, which the playground never has"
)]
fn host_wall_clock() -> i64 {
    let ns = |d: std::time::Duration| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX);
    match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        Ok(after) => ns(after),
        Err(before) => ns(before.duration()).saturating_neg(),
    }
}

/// The type arguments of the `Result` a device op answers (`DeviceOp::result`).
fn result_targs(op: DeviceOp) -> [Ty; 2] {
    match op.result() {
        Ty::Named(_, _, targs) => match <[Ty; 2]>::try_from(targs) {
            Ok(t) => t,
            Err(_) => unreachable!("`{}` answers a two-argument `Result`", op.name()),
        },
        _ => unreachable!("`{}` answers a `Result`", op.name()),
    }
}

/// How a device op run on the calling thread stands (`M::waits`).
#[derive(Clone, Copy)]
enum Wait {
    /// The device can complete it.
    Ready,
    /// It waits (`SimState::DeviceWait`), for good or until its deadline, unless the `device`
    /// choice fires that.
    Until(Ask),
    /// Its deadline is there now.
    Fires(i64),
    /// It waited and its deadline fell due (`M::woke`).
    Slept(i64),
}
