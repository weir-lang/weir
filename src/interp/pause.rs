//! Pauses of a searched world's task (systems.md §21.17, decisions 4590–4593): after an atomic
//! operation, after a critical section it leaves holding no lock, and after a call of std's
//! that did either, a task of `world` or `net_world` under `Search` may stop while the other
//! tasks ready at its time run, as an operating system deschedules a thread, and go on where it
//! stopped. No handler of the task's sees it: the executor runs its own `preempt` clause on the
//! task's frames, its draw answered by the pause, so the task waits behind the others exactly as
//! a `preempt()` that took its rare arm. The answers are an index space of their own
//! (`CoinPath::pauses`), so a path that pauses no task replays natively.

use super::explain::{DRAW, PREEMPTING};
use super::*;

/// The op of the executors' (`PREEMPTING`) whose clause a pause runs.
const PREEMPT: &str = "preempt";
/// An executor's field counting the other tasks, and in `net_world` completions, that could run
/// at the running task's time: what its `preempt` clause draws by.
const OTHERS: &str = "others";
/// `std::sim::Searched`: the world's draws under `Search`, its field holding the rare arms left,
/// which a pause spends, and its field adding up the kinds of rare arm it may take, of which a
/// pause is `std::sim::PAUSE`'s.
const SEARCHED: &str = "Searched__std__sim";
const BUDGET: &str = "faults";
const KINDS: &str = "kinds";
const PAUSE_KIND: i64 = 16;

/// What a pause comes after.
#[derive(Clone, Copy)]
pub(super) enum After {
    Atomic(AtomicOp),
    /// A critical section, left holding no lock.
    Lock,
    /// A call of std's in which one of the others was.
    Call,
}

impl After {
    /// The operation as an explanation names it: the atomic method, the critical section, the
    /// call.
    pub(super) fn name(self) -> &'static str {
        match self {
            After::Atomic(op) => op.name().strip_prefix("atomic_").unwrap_or(op.name()),
            After::Lock => "critical section",
            After::Call => "call",
        }
    }
}

/// Where a pause point after an operation is: here, in the running task whose base is `k[.0]`,
/// of executor `.1`; or, the operation being std's, at the return of the std activation the
/// program called, `k[.0]`.
enum Point {
    Here(usize, Id),
    AtReturn(usize),
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Whether instance `i` is an executor whose tasks pause.
    pub(super) fn executor(&self, i: Id) -> bool {
        matches!(&self.insts.peek(i).kind,
            InstKind::User { decl, .. } if PREEMPTING.contains(&decl.name.as_str()))
    }

    /// A pause point after an operation, at `site`, whose result is `v`: where a pause may
    /// come (`pausable`), a choice, and its `true` pauses the task; inside std, the point moves
    /// to the return of the call the program made. The answer goes on as `v`; a `false` one is
    /// remembered (`unpaused`) for `task_ended`.
    pub(super) fn pause_point(
        &mut self,
        v: Value<'p>,
        site: Option<&'p Expr>,
        after: After,
    ) -> R<Mode<'p>> {
        if self.executors == 0 {
            return Ok(Mode::Ret(v));
        }
        // Frees the step owes run first, as the step did before it got here (`M::drain`).
        if let Some(o) = self.owing.take() {
            return self.drain(o, Freed::Pause { v, site, after });
        }
        // Whether a pause may come is the search's question, no access of the running task's.
        let (base, w) = match (self.log).unrecorded(|| self.pausable()) {
            Some(Point::Here(base, w)) => (base, w),
            Some(Point::AtReturn(i)) => {
                if let Some(K::Call { pause, .. }) = self.k.get_mut(i) {
                    *pause = true;
                }
                return Ok(Mode::Ret(v));
            }
            None => return Ok(Mode::Ret(v)),
        };
        let index = self.made.len();
        if !self.choose(Choice::Pause) {
            self.unpaused = Some((index, self.effects));
            return Ok(Mode::Ret(v));
        }
        if self.notes.is_some() {
            self.note_pause(index, after.name(), site);
        }
        self.pause(base, w, v, site)
    }

    /// A task of an executor's returned. If nothing it did since its last pause point, answered
    /// `false`, was a perform, a built-in call or a choice, nothing it did after that point is
    /// observable to another task: pausing there would run the others first and then nothing
    /// they could see, the history of the path that does not pause, for one rare arm more
    /// (systems.md §21.17). The point takes no child (`fixed`).
    pub(super) fn task_ended(&mut self) {
        if let Some((i, at)) = self.unpaused.take()
            && at == self.effects
        {
            self.fixed.push(i);
        }
    }

    /// Where the running task may pause after an operation: no conformance walk; between the
    /// task's base (its executor's delimiter, `K::WithBody`) and the top only the task's own code
    /// (no lock held, no clause of a handler installed outside it, no `finally`, drop glue,
    /// cleanup, `par` or extern frame, no `K::Nested` of an
    /// allocator clause the interpreter runs, whose capture would leave it); the task not being
    /// cancelled; and its executor letting it (`may_pause`). Another thread's allocator clause
    /// is no bar: the pause takes only this thread's frames. An operation std's code made
    /// pauses at the return of the outermost std activation of those it ran in, the call the
    /// program made: std's synchronisation is linearizable (its own explorations check it on
    /// `Pool`'s threads), so a pause inside one of its calls is one before or after it.
    fn pausable(&self) -> Option<Point> {
        if self.walk.is_some() {
            return None;
        }
        // The handlers installed above the base, and those whose clauses run there.
        let mut inside: Vec<Id> = Vec::new();
        let mut entered: Vec<Id> = Vec::new();
        // Down from the top: in a run of std's activations, the outermost so far if a call;
        // `None` before the first activation. Then, once the program's is met (or the base),
        // the activation whose return the point is, if std's.
        let mut std_run: Option<Option<usize>> = None;
        let mut ran: Option<Option<Option<usize>>> = None;
        for (at, f) in self.k.iter().enumerate().rev() {
            if ran.is_none()
                && let Some(lib) = self.library_activation(f)
            {
                match lib {
                    true => std_run = Some(matches!(f, K::Call { .. }).then_some(at)),
                    false => ran = Some(std_run),
                }
            }
            match f {
                K::WithBody { inst, .. } if self.executor(*inst) => {
                    let cancelled = at
                        .checked_sub(1)
                        .is_some_and(|b| matches!(self.k[b], K::ResumeRet { cancel: true, .. }));
                    let own = entered.iter().all(|e| inside.contains(e));
                    if !own || cancelled || !self.may_pause(*inst) {
                        return None;
                    }
                    return match ran.unwrap_or(std_run) {
                        None => Some(Point::Here(at, *inst)),
                        Some(call) => call.map(Point::AtReturn),
                    };
                }
                K::WithBody { inst, .. } | K::WithOuter { inst, .. } => inside.push(*inst),
                K::Clause { inst, .. } => entered.push(*inst),
                K::Call { foreign, .. } => {
                    if foreign.is_some() {
                        return None;
                    }
                }
                K::Stmts { .. }
                | K::Tail { .. }
                | K::Args { .. }
                | K::BinR { .. }
                | K::BinL { .. }
                | K::If { .. }
                | K::Event
                | K::Shield
                | K::Within(_)
                | K::Loop { .. }
                | K::ForBounds { .. }
                | K::ParWidth { .. }
                | K::For { .. }
                | K::FieldLoop { .. }
                | K::ReflectLit { .. }
                | K::Assign { .. }
                | K::Abort { .. }
                | K::Resume { .. }
                | K::TailDrive { .. }
                | K::Terminal { .. }
                | K::ResumeRet { .. }
                | K::Guard { .. }
                | K::Alloced { .. }
                | K::RcAlloced { .. }
                | K::RawAlloced { .. }
                | K::Resized { .. }
                | K::Realloced { .. }
                | K::Project { .. }
                | K::TaskStart { .. }
                | K::Match { .. }
                | K::ExitVal(..) => {}
                K::LockRelease { .. }
                | K::Finally { .. }
                | K::Cleanup { .. }
                | K::DropBody { .. }
                | K::DestroyList(_)
                | K::Nested(_)
                | K::Trapped { .. }
                | K::ParBranch { .. }
                | K::ParJoin { .. }
                | K::StartGuard { .. }
                | K::StartEnd { .. }
                | K::CancelHalt
                | K::ExitResume { .. }
                | K::Pause { .. }
                | K::Complete { .. } => return None,
            }
        }
        None
    }

    /// For a function or clause activation, whether its code is std's or the prelude's.
    fn library_activation(&self, f: &K<'p>) -> Option<bool> {
        let prog = self.idx.program();
        match f {
            K::Call { body, .. } => Some(prog.library(body.span.file)),
            K::Clause { inst, .. } => Some(match &self.insts.peek(*inst).kind {
                InstKind::User { decl, .. } => prog.library(decl.span.file),
                InstKind::Root(_) | InstKind::Region(_) => true,
            }),
            _ => None,
        }
    }

    /// Whether executor `w` would preempt its running task at a `preempt()` taking its rare arm:
    /// another task, or completion, could run at its time (`OTHERS`), its draws are searched
    /// with a rare arm left (`BUDGET`) of a kind that may be a pause (`KINDS`), and the task's
    /// process has not ended (`slot_killed`).
    fn may_pause(&self, w: Id) -> bool {
        let InstKind::User { env, .. } = &self.insts.peek(w).kind else {
            return false;
        };
        let draws = env_caps(env).find(|&c| self.insts.peek(c).effect == DRAW);
        let searched = draws.is_some_and(|d| {
            matches!(&self.insts.peek(d).kind,
                InstKind::User { decl, .. } if decl.name == SEARCHED)
                && self.atomic_field(d, BUDGET) > 0
                && self.atomic_field(d, KINDS) & PAUSE_KIND != 0
        });
        let killed = self.table_of(w).is_some_and(|t| self.killed_here(t));
        searched && !killed && self.atomic_field(w, OTHERS) > 0
    }

    /// The integer instance `i`'s field `name` holds, read through an `Atomic` or a plain `Int`
    /// (`Searched.kinds`, which stays plain so a scope adds no atomic op to a draw); 0 if neither.
    fn atomic_field(&self, i: Id, name: &str) -> i64 {
        let field = (self.insts.peek(i).fields.iter()).find(|(n, _)| *n == name);
        match field {
            Some((_, Some(Value::Atomic(a)))) => match self.atomics.peek(*a).latest().val {
                AtomicVal::Int(n) => n,
                _ => 0,
            },
            Some((_, Some(Value::Int(n)))) => *n,
            _ => 0,
        }
    }

    /// Pauses the running task, whose base is `k[base]`, after the operation at `site` that
    /// answered `v`: its frames become a continuation whose top frame goes on with `v`, and
    /// executor `w`'s `preempt` clause runs on it as on a `preempt()` performed there, its draw
    /// answered `true` by the pause (`pause_draw`).
    fn pause(&mut self, base: usize, w: Id, v: Value<'p>, site: Option<&'p Expr>) -> R<Mode<'p>> {
        let InstKind::User { decl, .. } = &self.insts[w].kind else {
            return ill("a pause's executor is no handler");
        };
        let decl: &'p HandlerDecl = decl;
        let Some(cl) = decl.clauses.iter().find(|c| c.op == PREEMPT) else {
            return ill(format!(
                "executor `{}` has no `{PREEMPT}` clause",
                decl.name
            ));
        };
        step!(
            self,
            StepKind::Perform {
                inst: w,
                handler: &decl.name,
                effect: &decl.effect,
                op: &cl.op,
                kind: Some(cl.kind),
            }
        );
        self.k.push(K::Pause { v });
        let frames = self.k.split_off(base);
        self.pay(frames.len() as u64)?;
        let n = frames.len();
        let (clock, strand) = self.hb.capture();
        let c = self.conts.push(Cont {
            state: ContState::Fresh(frames),
            inst: w,
            clock,
            strand,
            taken: None,
            once: true,
            site,
            label: 0,
            joined: false,
            moves: false,
            thread: self.thread,
            home: self.thread,
        });
        step!(
            self,
            StepKind::Capture {
                cont: c,
                inst: w,
                frames: n,
            }
        );
        self.pausing = Some(c);
        self.call_clause(w, cl, Vec::new(), Some(c), None)
    }

    /// Whether this `coin()` is the draw of the `preempt` clause a pause runs (`pausing`), which
    /// the pause answered `true`: it makes no choice of its own.
    pub(super) fn pause_draw(&mut self) -> bool {
        let Some(c) = self.pausing else {
            return false;
        };
        let inside = (self.k.iter().rev())
            .any(|f| matches!(f, K::Clause { captured: Some(k), .. } if *k == c));
        if inside {
            self.pausing = None;
        }
        inside
    }

    /// Whether continuation `c` is a paused task's.
    pub(super) fn paused_cont(&self, c: Id) -> bool {
        matches!(&self.conts[c].state,
            ContState::Fresh(frames) if matches!(frames.last(), Some(K::Pause { .. })))
    }
}
