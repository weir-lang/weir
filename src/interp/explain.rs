//! What a path's rare answers did, in the program's terms (systems.md §21.4, decision 4311):
//! each `true` answer that deviates from the default (not one that continues a `choice(n)`
//! chain), the draw that asked for it, and the operation it failed, cut short, reordered or
//! delayed, with the program's own frames it ran in. `weir explore --stop-on-failure` prints it
//! for the failing path, `weir run --coins <path> --explain-path` for any path.

use std::fmt;

use super::*;

/// `std::rand::Draw`'s Core W name: a choice made inside one of its clauses is a draw of the
/// world or of a fault point.
pub(super) const DRAW: &str = "Draw__std__rand";

/// `std::sim::crash_point`'s Core W name: a fault point performed through it is a node's crash.
const CRASH_POINT: &str = "crash_point__std__sim";

/// `std::sim`'s handlers whose draws decide the op being performed, not a later completion: the
/// simulated disk's (`disk_world`'s, `disk_faults`'s) and a node's crash (`node`'s). A draw in
/// one of their clauses is explained at the program's perform of that op.
const AT_THE_OP: [&str; 4] = [
    "Crashing__std__sim",
    "DiskWorld__std__sim",
    "DiskFaults__std__sim",
    "Reboot__std__sim",
];

/// The worlds' executors, whose `preempt` clause, like `AT_THE_OP`'s, decides the op being
/// performed: whether the task performing it is preempted (systems.md §21.17), and whose tasks
/// pause (`pause.rs`).
pub(super) const PREEMPTING: [&str; 2] = ["World__std__sim", "NetWorld__std__sim"];

/// `net_world`'s executor, whose `sync_errno` clause, like `AT_THE_OP`'s, decides the op being
/// performed: whether the sync fails (decision 5381), drawn before it is submitted.
const SYNC_AT_THE_OP: &str = "NetWorld__std__sim";

/// What a draw made through `std::sim` function `via` does to the op `op` it decides (a disk op,
/// systems.md §21.14, or a preemption point, §21.17), answer `answer`: `None` for a function that
/// decides none. What a crash or a failed sync did to each unsynced change follows as the
/// deviation's `disk` lines.
fn disk_did(via: &str, draw: &str, op: &str, answer: usize) -> Option<String> {
    Some(match (via.strip_suffix("__std__sim")?, draw) {
        ("crashes", "fault") => format!("the machine crashed before {op}"),
        ("lose_unsynced", "pick") if answer == 1 => "the crash keeps the next unsynced item".into(),
        ("lose_unsynced", "pick") => "the crash tears the next unsynced item".into(),
        ("sync_fails", "fault") => format!("{op} failed (EIO)"),
        ("sync_fails", "pick") => format!("the failed {op}'s writes are evicted from the cache"),
        ("eio", "fault") => format!("{op} failed (EIO)"),
        ("enospc", "fault") => format!("{op} failed (ENOSPC)"),
        ("cut", "fault") => format!("{op} cut short"),
        ("byte_fault", "part") if answer == 1 => {
            format!("the short {op} moves all but the last byte, not 1")
        }
        ("byte_fault", "part") => format!("the short {op} moves half its bytes, not 1"),
        ("preempts", "pause") => "the other ready tasks ran first".into(),
        _ => return None,
    })
}

/// The prefix of the message `world` and `net_world` panic with on a deadlock: a run that ends
/// on it lists the tasks the world found waiting (`Explained::waiting`).
const DEADLOCK: [&str; 2] = [
    "std::sim::world: deadlock:",
    "std::sim::net_world: deadlock:",
];

/// The `std::sim` functions whose draws settle the disk: what follows such a deviation's
/// draw, `disk_settle` and `disk_lose` (`Note::Disk`), is listed under it.
const SETTLES: [&str; 3] = [
    "crashes__std__sim",
    "lose_unsynced__std__sim",
    "sync_fails__std__sim",
];

/// Whether Core W name `name` is std's: std's items are renamed `<item>__std__<module>`.
fn is_std(name: &str) -> bool {
    name.contains("__std__")
}

/// A function activation an explanation names: its Core W name, and the point it is at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Act {
    pub name: String,
    pub at: Option<Span>,
}

/// The program's frames of the code a deviation touched, innermost first, std's left out.
/// `task`: they are a `held` task's, whose bottom is the task's closure.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Frames {
    pub acts: Vec<Act>,
    pub task: bool,
}

/// What a run that explains itself records, in order (`M::notes`).
#[derive(Clone)]
pub(super) enum Note<'p> {
    /// Answer `index` of choice point `what` was `true`. `draw`: the `Draw` op whose clause made
    /// the choice; `world`: a std handler performed that op (a world's executor), so what it did
    /// is the next completion or wake-up; else `frames` is where the program performed it,
    /// through the std functions `via` if it called some (`crash_point`), innermost first, and
    /// `at` the op of the `AT_THE_OP` clause that called them, if one did. `back`: for a
    /// weak-memory choice, how many stores back from the latest its load read or how many
    /// later stores its store went before (`M::note_back`), which its chain's answer is not
    /// once options skip stores; else 0.
    Choice {
        index: usize,
        what: Choice,
        draw: Option<&'p str>,
        world: bool,
        via: Vec<&'p str>,
        at: Option<&'p str>,
        frames: Frames,
        back: usize,
    },
    /// The program completed a `Loopback` op (`slot_reap_at`, `slot_fail_at`, `slot_short_at`).
    Done {
        op: DeviceOp,
        how: How,
        frames: Frames,
    },
    /// `slot_wake` readied a parked task.
    Woke { frames: Frames },
    /// A world's executor took a waiting task out of its table to cancel it: one parked under a
    /// key (`slot_take_parked`, `op` "park") or with op `op` in flight (`slot_cancel_all`).
    Waiting(Waiting),
    /// `disk_settle` or `disk_lose` changed the simulated disk: a line for each unsynced write
    /// or name change, what it did to it (`lost: 2 bytes written at 0 to disk0/log`).
    Disk { lines: Vec<String> },
    /// Answer `index` paused the task after operation `after` (`pause.rs`), at `frames`.
    Pause {
        index: usize,
        after: &'static str,
        frames: Frames,
    },
}

/// A task a world cancelled where it waited: the op it waited in, the innermost std function it
/// waited in (`Notify::notified`), if any, and the program's frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub op: &'static str,
    pub within: Option<String>,
    pub frames: Frames,
}

/// How a completion went.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum How {
    Failed(i64),
    Short { moved: usize, full: usize },
    Whole,
}

/// One deviation of a path: the answer's index in its `space` (`CoinPath`), what asked for it
/// (`fault`, `delay`, `pick`, `part` for a draw; else the choice point, `coin`, `choice`,
/// `preempt`, …), what it did, and where; for a crash or a failed sync, then, what it did to
/// each unsynced change (`disk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deviation {
    pub index: usize,
    pub space: Space,
    pub kind: String,
    pub did: String,
    pub frames: Frames,
    pub disk: Vec<String>,
}

/// A path's deviations, in order, and the tasks it ended with waiting if it ended in a world's
/// deadlock: what `--explain-path` and a failing `explore` print.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Explained {
    pub arms: Vec<Deviation>,
    pub waiting: Vec<Waiting>,
}

/// The errno names the simulated device fails ops with.
fn errno_name(e: i64) -> String {
    match e {
        2 => "ENOENT".into(),
        5 => "EIO".into(),
        22 => "EINVAL".into(),
        28 => "ENOSPC".into(),
        32 => "EPIPE".into(),
        104 => "ECONNRESET".into(),
        111 => "ECONNREFUSED".into(),
        125 => "ECANCELED".into(),
        e => format!("errno {e}"),
    }
}

/// Device op `op` as the program performs it (`std::net::Net`'s and `std::fs`'s op names).
pub(super) fn op_name(op: DeviceOp) -> &'static str {
    let n = op.name();
    let n = n.strip_prefix("op_").unwrap_or(n);
    match n {
        "openat" => "open",
        "mkdirat" => "mkdir",
        "removeat" => "remove",
        "renameat" => "rename",
        "statat" => "stat",
        "readlinkat" => "read_link",
        "symlinkat" => "symlink",
        "linkat" => "link",
        n => n,
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Records `true` answer `index` of choice point `what`, with the `Draw` op whose clause
    /// asked for it and who performed that op.
    pub(super) fn note_choice(&mut self, index: usize, what: Choice) {
        let mut draw = None;
        let mut world = false;
        let mut via = Vec::new();
        let mut at = None;
        let mut suspended = None;
        let mut top = self.cur_expr;
        let mut below = self.k.len();
        if let Some((i, inst, op, site)) =
            self.k.iter().enumerate().rev().find_map(|(i, f)| match f {
                K::Clause { inst, op, site, .. } => Some((i, *inst, *op, *site)),
                _ => None,
            })
            && self.insts[inst].effect == DRAW
        {
            draw = Some(op);
            top = site;
            below = i;
            // Who performed it: std's functions are passed through (a crash point is one the
            // program calls); a std handler's clause or `finally` is a world's executor, unless
            // it decides the op it serves (`AT_THE_OP`, a world's `preempt`).
            for f in self.k[..i].iter().rev() {
                match f {
                    K::Call { name, .. } if is_std(name) => via.push(*name),
                    K::Call { .. } => break,
                    K::Clause {
                        inst, op, captured, ..
                    } if AT_THE_OP.contains(&self.inst_name(*inst))
                        || (*op == "preempt" && PREEMPTING.contains(&self.inst_name(*inst)))
                        || (*op == "sync_errno" && self.inst_name(*inst) == SYNC_AT_THE_OP) =>
                    {
                        // A `cont k` clause's performer waits in `k`; the program calls the op
                        // through std's function of its name without `_errno` (decision 5051).
                        at = Some((*op).strip_suffix("_errno").unwrap_or(*op));
                        suspended = *captured;
                        break;
                    }
                    K::Clause { inst, .. } | K::Finally { inst, .. } => {
                        world = is_std(self.inst_name(*inst));
                        break;
                    }
                    _ => {}
                }
            }
        }
        let frames = match (world, suspended) {
            (true, _) => Frames::default(),
            (false, Some(k)) => self.cont_frames(k),
            (false, None) => self.frames_of(&self.k[..below], top),
        };
        if let Some(n) = &mut self.notes {
            n.push(Note::Choice {
                index,
                what,
                draw,
                world,
                via: if world { Vec::new() } else { via },
                at,
                frames,
                back: 0,
            });
        }
    }

    /// The weak-memory choice just made (its chain's first answer, the latest `stale-read` or
    /// `store-order` note) read the store `back` before the latest, or put its store before
    /// `back` later ones.
    pub(super) fn note_back(&mut self, back: usize) {
        let Some(notes) = &mut self.notes else { return };
        let last = notes.iter_mut().rev().find_map(|n| match n {
            Note::Choice {
                what: Choice::StaleRead | Choice::StoreOrder,
                back,
                ..
            } => Some(back),
            _ => None,
        });
        if let Some(b) = last {
            *b = back;
        }
    }

    /// The class of the choice point being made, for `explore`'s sampling (`Steer::Sample`):
    /// the `Draw` op it answers and the innermost function of the program's own (not std's)
    /// that performed it, so a crash point, a failed send and a delivery order are three
    /// classes; a choice no `Draw` clause makes is classed by its kind.
    pub(super) fn choice_class(&self, what: Choice) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::hash::DefaultHasher::new();
        let draw = self.k.iter().enumerate().rev().find_map(|(i, f)| match f {
            K::Clause { inst, op, .. } if self.insts[*inst].effect == DRAW => Some((i, *op)),
            _ => None,
        });
        match draw {
            Some((i, op)) => {
                let by = self.k[..i].iter().rev().find_map(|f| match f {
                    K::Call { name, .. } if !is_std(name) => Some(*name),
                    _ => None,
                });
                (op, by).hash(&mut h);
            }
            None => std::mem::discriminant(&what).hash(&mut h),
        }
        h.finish()
    }

    /// Records that the program completed `op`, whose task waits in continuation `k`.
    pub(super) fn note_done(&mut self, op: DeviceOp, how: How, k: Id) {
        let frames = self.cont_frames(k);
        if let Some(n) = &mut self.notes {
            n.push(Note::Done { op, how, frames });
        }
    }

    /// Records that `slot_wake` readied the task parked in continuation `k`.
    pub(super) fn note_woke(&mut self, k: Id) {
        let frames = self.cont_frames(k);
        if let Some(n) = &mut self.notes {
            n.push(Note::Woke { frames });
        }
    }

    /// Records that a world took the task waiting in continuation `k`, in op `op`, out of its
    /// table to cancel it.
    pub(super) fn note_waiting(&mut self, op: &'static str, k: Id) {
        let frames = self.cont_frames(k);
        // The innermost activation, when it is std's: the std function the program waits in.
        let within = match &self.conts[k].state {
            ContState::Fresh(fs) => (fs.iter().rev())
                .find_map(|f| match f {
                    K::Call { name, .. } => Some(is_std(name).then(|| name.to_string())),
                    K::Clause { inst, op, .. } => {
                        let h = self.inst_name(*inst);
                        Some(is_std(h).then(|| format!("{h}.{op}")))
                    }
                    _ => None,
                })
                .flatten(),
            ContState::Resumed | ContState::Cancelled => None,
        };
        if let Some(n) = &mut self.notes {
            n.push(Note::Waiting(Waiting { op, within, frames }));
        }
    }

    /// Records what `disk_settle` or `disk_lose` did to each unsynced change, a line each.
    pub(super) fn note_disk(&mut self, lines: Vec<String>) {
        if let Some(n) = &mut self.notes {
            n.push(Note::Disk { lines });
        }
    }

    /// Records that answer `index` paused the running task after operation `after`, at `top`.
    pub(super) fn note_pause(&mut self, index: usize, after: &'static str, top: Option<&'p Expr>) {
        let frames = self.frames_of(&self.k, top);
        if let Some(n) = &mut self.notes {
            n.push(Note::Pause {
                index,
                after,
                frames,
            });
        }
    }

    fn cont_frames(&self, k: Id) -> Frames {
        let c = &self.conts[k];
        match &c.state {
            ContState::Fresh(fs) => self.frames_of(fs, c.site),
            ContState::Resumed | ContState::Cancelled => Frames::default(),
        }
    }

    /// The program's frames among `frames`, from the top down to where the code they run as
    /// began (a task's start, or the resumer under a resumed continuation), `top` the innermost
    /// one's point: each activation's point is where it called the one above it, and std's are
    /// left out, so the innermost of the program's is at its call of std. Under a `cont k`
    /// clause is its `with`'s code, so the performer's frames, waiting in `k`, come first.
    fn frames_of(&self, frames: &[K<'p>], top: Option<&'p Expr>) -> Frames {
        let mut out = Frames::default();
        let mut point = top.map(|e| e.span);
        self.walk_frames(frames, &mut point, &mut out);
        out
    }

    /// `frames_of` over `frames` from `point`, leaving `point` at the bottom one's caller;
    /// whether the walk reached where its code began.
    fn walk_frames(&self, frames: &[K<'p>], point: &mut Option<Span>, out: &mut Frames) -> bool {
        for f in frames.iter().rev() {
            match f {
                K::Call { name, site, .. } => {
                    if !is_std(name) {
                        out.acts.push(Act {
                            name: name.to_string(),
                            at: *point,
                        });
                    }
                    *point = site.map(|e| e.span);
                }
                K::Clause {
                    inst,
                    op,
                    site,
                    captured,
                    ..
                } => {
                    let h = self.inst_name(*inst);
                    if !is_std(h) {
                        out.acts.push(Act {
                            name: format!("{h}.{op}"),
                            at: *point,
                        });
                    }
                    *point = site.map(|e| e.span);
                    if let Some(k) = captured
                        && let ContState::Fresh(fs) = &self.conts[*k].state
                        && self.walk_frames(fs, point, out)
                    {
                        return true;
                    }
                }
                K::DropBody { site, .. } => *point = site.map(|e| e.span),
                K::TaskStart { f } => {
                    out.acts.push(Act {
                        name: "<closure>".into(),
                        at: Some(f.body.span),
                    });
                    out.task = true;
                    return true;
                }
                K::WithBody { task: true, .. } => {
                    out.task = true;
                    return true;
                }
                K::ResumeRet { .. } => return true,
                _ => {}
            }
        }
        false
    }
}

impl Explained {
    /// The deviations of a path whose run recorded `notes`, with the chain continuations
    /// `chained` (`M::chained`), the pause points' answers `paused` (`M::paused`) and the
    /// weak-memory choices' `weakly` (`M::weakly`) among its answers: each named by its index in
    /// its own space (`CoinPath`).
    pub(super) fn of(
        notes: Vec<Note<'_>>,
        chained: &[usize],
        paused: &[usize],
        weakly: &[usize],
    ) -> Explained {
        let continues = |i: usize| chained.binary_search(&i).is_ok();
        let mut out: Vec<Deviation> = Vec::new();
        // Whether the last deviation was a crash's or a failed sync's, whose `disk_settle`s and
        // `disk_lose` follow it before anything completes.
        let mut settling = false;
        for (n, note) in notes.iter().enumerate() {
            let (index, what, draw, world, via, at, frames, back) = match note {
                Note::Choice {
                    index,
                    what,
                    draw,
                    world,
                    via,
                    at,
                    frames,
                    back,
                } => (index, what, draw, world, via, at, frames, back),
                Note::Disk { lines } => {
                    if settling && let Some(d) = out.last_mut() {
                        d.disk.extend(lines.iter().cloned());
                    }
                    continue;
                }
                Note::Done { .. } | Note::Woke { .. } => {
                    settling = false;
                    continue;
                }
                Note::Waiting(_) => continue,
                Note::Pause {
                    index,
                    after,
                    frames,
                } => {
                    settling = false;
                    out.push(Deviation {
                        index: paused.partition_point(|&p| p < *index),
                        space: Space::Pauses,
                        kind: "preempt".into(),
                        did: format!("the other ready tasks ran after this {after}"),
                        frames: frames.clone(),
                        disk: Vec::new(),
                    });
                    continue;
                }
            };
            if continues(*index) {
                continue;
            }
            // A chain's answer: one past 0 for its first `true`, one more for each that
            // continues it.
            let answer = 1
                + (notes[n + 1..].iter())
                    .map_while(|m| match m {
                        Note::Choice { index: j, .. } if continues(*j) => Some(()),
                        _ => None,
                    })
                    .count();
            let crash = via.contains(&CRASH_POINT);
            // A draw of the disk's, decided by the innermost std function that names it.
            let disk = (at.zip(*draw))
                .and_then(|(op, d)| (via.iter()).find_map(|v| disk_did(v, d, op, answer)));
            let machine = via.first().is_some_and(|v| v.starts_with("crashes__"));
            let preempt = via.first().is_some_and(|v| v.starts_with("preempts__"));
            let kind = match draw {
                _ if crash || machine => "crash".to_string(),
                _ if preempt => "preempt".to_string(),
                Some(d) => d.to_string(),
                None => what.to_string(),
            };
            let later = &notes[n + 1..];
            let subject = later.iter().find(|m| match m {
                Note::Done { .. } => true,
                // A delay holds back the next completion, whichever task runs meanwhile.
                Note::Woke { .. } => *draw != Some("delay"),
                Note::Choice { .. } | Note::Waiting(_) | Note::Disk { .. } | Note::Pause { .. } => {
                    false
                }
            });
            let (did, frames) = if let Some(d) = disk {
                (d, frames.clone())
            } else {
                match (*world, *draw, subject) {
                    // A world's fault on an op between two nodes either fails it at once or,
                    // under `Network::cut`, cuts the link: the op stalls and what completes next
                    // is another's.
                    (true, Some("fault"), s)
                        if !matches!(
                            s,
                            Some(Note::Done {
                                how: How::Failed(_) | How::Short { .. },
                                ..
                            })
                        ) =>
                    {
                        (
                            "the link was cut: the op stalls, its process cut off from the other nodes' until the cut heals".into(),
                            Frames::default(),
                        )
                    }
                    (true, Some(d), Some(Note::Done { op, how, frames })) => {
                        let op = op_name(*op);
                        let did = match (d, how) {
                            ("fault", How::Failed(e)) => {
                                format!("{op} failed ({})", errno_name(*e))
                            }
                            ("fault", How::Short { moved, full }) => {
                                format!("{op} short: {moved} of {full} bytes")
                            }
                            ("part", How::Short { moved, full }) => {
                                format!("the short {op} moves {moved} of {full} bytes, not 1")
                            }
                            ("pick", _) => {
                                format!("{op} completed ahead of {answer} older op(s)")
                            }
                            ("delay", _) => format!("{op} completed only after the full latency"),
                            (d, _) => format!("{d} answered {answer} before {op} completed"),
                        };
                        (did, frames.clone())
                    }
                    (true, Some("pick"), Some(Note::Woke { frames })) => (
                        format!("ran ahead of {answer} task(s) due at the same time"),
                        frames.clone(),
                    ),
                    (true, Some(d), _) => (format!("{d} answered {answer}"), Frames::default()),
                    (false, Some("fault"), _) if crash => {
                        ("the node crashed and restarts".into(), frames.clone())
                    }
                    (false, Some("fault"), _) => ("the fault point fired".into(), frames.clone()),
                    (false, Some("delay"), _) => ("the full delay".into(), frames.clone()),
                    (false, Some(d), _) => (format!("{d} answered {answer}"), frames.clone()),
                    (_, None, _) => match what {
                        Choice::Coin => ("coin() answered true".into(), frames.clone()),
                        Choice::Arm => (format!("choice answered {answer}"), frames.clone()),
                        Choice::StaleRead => (
                            format!("the load read the store {back} before the latest"),
                            frames.clone(),
                        ),
                        Choice::StoreOrder => (
                            format!("the store went before {back} later store(s) its thread did not know"),
                            frames.clone(),
                        ),
                        w => (format!("{w} answered true"), frames.clone()),
                    },
                }
            };
            settling = crash || via.iter().any(|v| SETTLES.contains(v));
            let before = |s: &[usize]| s.partition_point(|&p| p < *index);
            let (index, space) = match what.space() {
                Space::Weak => (before(weakly), Space::Weak),
                _ => (*index - before(paused) - before(weakly), Space::Coins),
            };
            out.push(Deviation {
                index,
                space,
                kind,
                did,
                frames,
                disk: Vec::new(),
            });
        }
        let waiting = (notes.into_iter())
            .filter_map(|n| match n {
                Note::Waiting(w) => Some(w),
                _ => None,
            })
            .collect();
        Explained { arms: out, waiting }
    }

    /// Keeps the tasks a world cancelled where they waited only when the run `r` ended in a
    /// world's deadlock: a stopping world cancels its waiting tasks too.
    pub(super) fn settle(&mut self, r: &RunResult) {
        let deadlock = matches!(r, RunResult::Outcome {
            outcome: Outcome::Halt(m) | Outcome::Unwind(m),
            ..
        } if DEADLOCK.iter().any(|p| m.starts_with(p)));
        if !deadlock {
            self.waiting.clear();
        }
    }
}

/// `replica.weir:17:24 in send_all ← answer (replica.weir:79:56) ← task (replica.weir:175:60)`:
/// the innermost frame's point and function, then each caller with its point; a task's bottom
/// closure is `task`, another closure `closure`.
impl Render for Frames {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let last = self.acts.len().saturating_sub(1);
        for (i, a) in self.acts.iter().enumerate() {
            let at = a.at.unwrap_or_default();
            let name = match a.name.as_str() {
                "<closure>" if self.task && i == last => "task".into(),
                "<closure>" => "closure".into(),
                n => rename(sm, at, n).into_owned(),
            };
            let place = a.at.map(|s| sm.at(s));
            match (i, place) {
                (0, Some(p)) => write!(f, "{p} in {name}")?,
                (0, None) => write!(f, "in {name}")?,
                (_, Some(p)) => write!(f, " ← {name} ({p})")?,
                (_, None) => write!(f, " ← {name}")?,
            }
        }
        Ok(())
    }
}

/// The number of rare arms, then a line for each: `#14 fault: send failed (ECONNRESET) at
/// replica.weir:17:15 in send_all ← …` (a pause's index after a `p`: `#p0 preempt: …`), and
/// under a crash or a failed sync a line for each unsynced change it settled: `    lost: 2
/// bytes written at 4 to disk0/log`; after a deadlock, the tasks that waited, each with the op
/// and the std function it waited in: `park in std::sync::Notify::notified at …`.
impl Render for Explained {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "rare arms: {}", self.arms.len())?;
        for d in &self.arms {
            let p = d.space.prefix();
            write!(f, "\n  #{p}{} {}: {}", d.index, d.kind, d.did)?;
            if !d.frames.acts.is_empty() {
                write!(f, " at {}", sm.show(&d.frames))?;
            }
            for l in &d.disk {
                write!(f, "\n    {l}")?;
            }
        }
        if !self.waiting.is_empty() {
            write!(f, "\nwaiting at the deadlock: {}", self.waiting.len())?;
            for w in &self.waiting {
                write!(f, "\n  {}", w.op)?;
                if let Some(s) = &w.within {
                    write!(f, " in {}", rename(sm, Span::default(), s))?;
                }
                if !w.frames.acts.is_empty() {
                    write!(f, " at {}", sm.show(&w.frames))?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A world's `fault` whose next completion neither failed nor fell short cut a link
    /// (decision 8605): it is named as the cut, with no frames, not by the op another task
    /// completed next; one followed by a failed completion failed that op.
    #[test]
    fn a_worlds_fault_before_a_whole_completion_is_a_cut() {
        let fault = |index| Note::Choice {
            index,
            what: Choice::Coin,
            draw: Some("fault"),
            world: true,
            via: Vec::new(),
            at: None,
            frames: Frames::default(),
            back: 0,
        };
        let done = |how| Note::Done {
            op: DeviceOp::WriteAt,
            how,
            frames: Frames::default(),
        };
        let notes = vec![fault(3), done(How::Whole), fault(5), done(How::Failed(5))];
        let arms = Explained::of(notes, &[], &[], &[]).arms;
        let did: Vec<(usize, &str)> = (arms.iter()).map(|d| (d.index, d.did.as_str())).collect();
        let cut = "the link was cut: the op stalls, its process cut off from the other nodes' until the cut heals";
        assert_eq!(did, [(3, cut), (5, "write_at failed (EIO)")]);
    }
}
