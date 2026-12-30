//! What a unit enters beside a task (R-Spawn clause 28). Code that starts a task on another
//! thread takes its capabilities for storage apart from what it writes: whether an instance
//! supplied for one views that storage only the code supplying it knows. So a unit publishes the
//! capabilities it enters while what it runs beside them writes, each with what writes
//! (`BesideTasks`), and a call, a `with` or a destruction compares the state of what it supplies
//! for each with what those write.

use super::apart::Reached;
use super::*;

/// What writes region storage beside code that enters a capability, one of the two in a task that
/// may run on another thread.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum PutBy {
    /// The unit's code, or a task of it, writes this storage.
    Own(Storage),
    /// It enters this capability, whose clauses may: by uid in the check, in a summary by index.
    Cap(usize),
    /// It calls the callback parameter of this name, whose closure may.
    Callback(String),
    /// It runs the backing of an owner it was handed.
    Backing,
}

/// The capabilities a unit enters beside writers, by uid in the check, in a summary by index.
pub(super) type BesideTasks = BTreeMap<usize, BTreeSet<PutBy>>;

/// `beside` with the storage its writers write read by `at`, as the code a summary's unit runs
/// in names it.
pub(super) fn beside_at(
    beside: &BesideTasks,
    at: impl Fn(&Storage) -> BTreeSet<Storage>,
) -> BesideTasks {
    let here = |w: &PutBy| match w {
        PutBy::Own(s) => at(s).into_iter().map(PutBy::Own).collect(),
        w => vec![w.clone()],
    };
    (beside.iter())
        .map(|(i, by)| (*i, by.iter().flat_map(here).collect()))
        .collect()
}

/// `beside` as a summary states it: the capabilities and writers by `index`, the storage by
/// `exported`; what neither names is gone where the unit returns. A callback is one of `params`,
/// and a `portable` one writes nothing (R-Spawn clause 7).
pub(super) fn export_beside(
    beside: BesideTasks,
    index: impl Fn(&usize) -> Option<usize>,
    exported: impl Fn(&Storage) -> Option<Storage>,
    params: &[Param],
) -> BesideTasks {
    let writes = |p: &Param, g: &String| p.name == *g && matches!(&p.ty, Ty::Fn(f) if !f.portable);
    let mut out = BesideTasks::new();
    for (u, by) in beside {
        let Some(i) = index(&u) else { continue };
        let by: BTreeSet<PutBy> = (by.into_iter())
            .filter_map(|w| match w {
                PutBy::Own(s) => exported(&s).map(PutBy::Own),
                PutBy::Cap(v) => index(&v).map(PutBy::Cap),
                PutBy::Callback(g) => {
                    (params.iter().any(|p| writes(p, &g))).then_some(PutBy::Callback(g))
                }
                PutBy::Backing => Some(PutBy::Backing),
            })
            .collect();
        if !by.is_empty() {
            out.insert(i, by);
        }
    }
    out
}

/// The parameters of a function called, with the closure and the argument for each.
#[derive(Clone, Copy, Default)]
pub(super) struct CodeArgs<'a> {
    pub(super) params: &'a [Param],
    pub(super) closures: &'a [Option<Rc<ClosureSig>>],
    pub(super) args: &'a [Expr],
}

/// The code a point runs, for `Checker::entered_beside`: its name in a message, the capabilities
/// it is supplied, the types and origins of the values it is handed, and, where a summary may
/// name a callback of its own, what it is handed for each parameter.
#[derive(Clone, Copy)]
pub(super) struct Ran<'a> {
    pub(super) who: &'a str,
    pub(super) got: &'a [CapInfo],
    pub(super) tys: &'a [Ty],
    pub(super) origins: &'a [BTreeSet<usize>],
    pub(super) code: CodeArgs<'a>,
}

/// What writes beside code that enters a capability, at a point that runs it: the storage, and
/// what may write out of view of this code.
#[derive(Clone, Default)]
pub(super) struct Written {
    pub(super) puts: BTreeSet<Storage>,
    pub(super) unseen: BTreeSet<PutBy>,
}

/// Whether `s` is storage a value reaches: all but an owner's allocator state.
fn reached(s: &Storage) -> bool {
    !matches!(s, Storage::Allocator(_))
}

/// Whether the clauses of `c`, a capability this code received, may write storage it does not
/// see: not where its token is portable (R-SharedState).
fn writes_unseen(c: &CapInfo) -> bool {
    c.handler.is_none() && (c.sig.writes_behind || !c.sig.portable_token())
}

impl<'p> Checker<'p> {
    /// Records what this code enters beside a task (`Checker::beside_tasks`), by the cross-thread
    /// children running here: what such a child enters, beside the writers `by` here; and
    /// `entered`, what a point here enters, beside what such a child writes.
    pub(super) fn note_beside_tasks(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        by: &[PutBy],
        entered: &VecSet<usize>,
    ) {
        if !ctx.has_children {
            return;
        }
        for t in ctx.in_scope() {
            let l = &ctx.locals[t];
            if !(l.kind.deferred() && l.elsewhere && flow.get(t)) {
                continue;
            }
            if !by.is_empty() {
                // One a callee left holds what its bounds name, and shows no body.
                let runs: Vec<usize> = match l.closure.as_deref() {
                    Some(c) => (c.eff.enters.iter().chain(&c.eff.backs).copied()).collect(),
                    None => {
                        let reach = flow.reach(flow.origins(t));
                        (ctx.scope_caps())
                            .filter(|(_, c)| c.node.is_some_and(|n| reach.contains(&n)))
                            .map(|(_, c)| c.uid)
                            .collect()
                    }
                };
                for u in runs {
                    let others = by.iter().filter(|w| **w != PutBy::Cap(u)).cloned();
                    self.beside_tasks.entry(u).or_default().extend(others);
                }
            }
            let Some(c) = l.closure.as_deref().filter(|_| !entered.is_empty()) else {
                continue;
            };
            let writes: Vec<PutBy> = (c.puts.iter().filter(|s| reached(s)).cloned())
                .chain(c.destroys.iter().cloned().map(Storage::Param))
                .map(PutBy::Own)
                .collect();
            if !writes.is_empty() {
                for u in entered {
                    (self.beside_tasks.entry(*u).or_default()).extend(writes.iter().cloned());
                }
            }
        }
    }

    /// `note_beside_tasks` at a point that enters the instances `entered`, calls the callbacks
    /// `calls` and, where `unseen`, runs the backings of owners this code cannot see.
    pub(super) fn entered_beside_tasks(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        entered: &VecSet<usize>,
        (calls, unseen): (&VecSet<String>, bool),
    ) {
        if !ctx.has_children {
            return;
        }
        let by: Vec<PutBy> = (ctx.scope_caps())
            .filter(|(_, c)| entered.contains(&c.uid) && writes_unseen(c))
            .map(|(_, c)| PutBy::Cap(c.uid))
            .chain(calls.iter().cloned().map(PutBy::Callback))
            .chain(unseen.then_some(PutBy::Backing))
            .collect();
        self.note_beside_tasks(ctx, flow, &by, entered);
    }

    /// The code at the exits of a `with`, which enters `entry` and writes `puts`, runs while the
    /// tasks `pending` its body handed over may still (R-Spawn clause 28).
    pub(super) fn exits_beside(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (entry, puts): (&Eff, &BTreeSet<Storage>),
        pending: &[usize],
        span: Span,
    ) {
        if pending.is_empty() {
            return;
        }
        let was: Vec<bool> = pending.iter().map(|&id| flow.get(id)).collect();
        for &id in pending {
            flow.set(id, true);
        }
        // The scope that had them is closed by now.
        let held = |&id: &usize| ("<held task>".to_string(), Binding::Local(id));
        ctx.scopes.push(pending.iter().map(held).collect());
        let entered: VecSet<usize> = (entry.enters.iter().chain(&entry.backs).copied())
            .filter(|&u| !ctx.is_stand_in(u))
            .collect();
        let unseen = self.stand_ins(ctx, &entry.backs, false);
        let handed = (unseen.iter().flatten()).any(|&n| self.owner_handed(ctx, n));
        self.entered_beside_tasks(ctx, flow, &entered, (&entry.calls, handed));
        for r in puts {
            self.region_write(ctx, flow, r.clone(), span);
        }
        ctx.scopes.pop();
        for (&id, was) in pending.iter().zip(was) {
            flow.set(id, was);
        }
    }

    /// R-Spawn clause 28 at a point that runs the code `ran`, which enters capabilities beside a
    /// task as `beside` says, in this code's terms but for its indices (`beside_at`).
    pub(super) fn entered_beside(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        ran: Ran<'_>,
        beside: BesideTasks,
        span: Span,
    ) {
        for (i, by) in beside {
            let Some(c) = ran.got.get(i) else { continue };
            let mut out = Written::default();
            for w in by {
                match w {
                    PutBy::Own(s) => _ = out.puts.insert(s),
                    PutBy::Cap(k) => {
                        if let Some(d) = ran.got.get(k) {
                            self.clauses_write(ctx, d, &mut out);
                        }
                    }
                    PutBy::Callback(g) => self.closure_writes(ctx, ran, &g, &mut out),
                    PutBy::Backing => {
                        for o in ran.origins {
                            self.backings_put(ctx, flow, o, &mut out);
                        }
                    }
                }
            }
            self.enters_beside((ctx, flow), ran, c, out, span);
        }
    }

    /// Adds to `out` what the clauses of `c`, supplied here, write.
    pub(super) fn clauses_write(&self, ctx: &Ctx, c: &CapInfo, out: &mut Written) {
        out.puts.extend(c.reached_puts().cloned());
        let entered: VecSet<usize> = c.entered().collect();
        self.entered_write(ctx, &entered, out);
    }

    /// Adds to `out` that the capabilities this code received among `entered` may write.
    fn entered_write(&self, ctx: &Ctx, entered: &VecSet<usize>, out: &mut Written) {
        let runs = ctx.scope_caps().map(|(_, d)| d);
        let runs = runs.filter(|d| entered.contains(&d.uid) && writes_unseen(d));
        out.unseen.extend(runs.map(|d| PutBy::Cap(d.uid)));
    }

    /// Adds to `out` what the closure supplied to `ran` for its callback parameter `g` writes: by
    /// what it captured, by the capabilities and callbacks of this code it uses, or, where it is
    /// a callback of this code passed on, as that is.
    fn closure_writes(&self, ctx: &Ctx, ran: Ran<'_>, g: &str, out: &mut Written) {
        let CodeArgs {
            params,
            closures,
            args,
        } = ran.code;
        let Some(i) = params.iter().position(|p| p.name == g) else {
            return;
        };
        let passed = args
            .get(i)
            .map(|x| ctx.callback_args(std::slice::from_ref(x)));
        let passed = passed.unwrap_or_default();
        out.unseen.extend(passed.into_iter().map(PutBy::Callback));
        let Some(c) = closures.get(i).and_then(Option::as_deref) else {
            return;
        };
        out.puts.extend(c.captured_puts.iter().cloned());
        out.puts
            .extend(c.destroys.iter().cloned().map(Storage::Param));
        out.unseen
            .extend(c.eff.calls.iter().cloned().map(PutBy::Callback));
        self.entered_write(ctx, &c.eff.enters, out);
        if c.eff.backs.iter().any(|&u| ctx.is_stand_in(u)) {
            out.unseen.insert(PutBy::Backing);
        }
    }

    /// Adds to `out` what the backings of the owners a value holding `origins` brings write.
    fn backings_put(&self, ctx: &Ctx, flow: &Flow, origins: &BTreeSet<usize>, out: &mut Written) {
        let carried = self.carried(ctx, flow, origins);
        for b in &carried.known {
            self.clauses_write(ctx, b, out);
        }
        let handed = |n| self.owner_handed(ctx, n);
        if carried.unseen.is_some() && flow.reach(origins).into_iter().any(handed) {
            out.unseen.insert(PutBy::Backing);
        }
    }

    /// The code `ran` enters `c` beside a task while `by` writes: the state of `c` may reach
    /// nothing of that. This code enters what `c` does beside those writers.
    pub(super) fn enters_beside(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        ran: Ran<'_>,
        c: &CapInfo,
        by: Written,
        span: Span,
    ) {
        let Written { mut puts, unseen } = by;
        puts.retain(reached);
        for u in c.entered() {
            let by = (puts.iter().cloned().map(PutBy::Own))
                .chain(unseen.iter().filter(|w| **w != PutBy::Cap(u)).cloned());
            self.beside_tasks.entry(u).or_default().extend(by);
        }
        if puts.is_empty() {
            return;
        }
        let views = self.cap_reach(ctx, flow, c, &NO_NODES);
        let met = (views.intersection(&puts)).find(|r| self.writers_meet(ctx, flow, ran, c, r));
        let Some(r) = met else { return };
        let name = c.node.map_or_else(
            || format!("the `{}` it is given", c.sig.key()),
            |n| format!("`{}`", ctx.locals[n].label()),
        );
        let what = match r {
            Storage::Param(t) => format!("the storage behind `{t}`'s values"),
            Storage::Region(g) | Storage::Allocator(g) => format!("storage of region `{g}`"),
        };
        let msg = format!(
            "`{}` enters {name} while it writes {what}, one of the two in a task that may run on another thread, and {name} reads that storage through its state: a data race (share it through `Atomic` or `Mutex`)",
            ran.who
        );
        self.err(Rule::Spawn, span, msg);
    }

    /// Whether a value or capability `ran` is handed, through which it may write region storage
    /// `r`, may meet there what the state of `c`, one of its capabilities, reaches (`apart_in`).
    fn writers_meet(&self, ctx: &Ctx, flow: &Flow, ran: Ran<'_>, c: &CapInfo, r: &Storage) -> bool {
        let Some(views) = c.node.map(Reached::instance) else {
            return true;
        };
        let mut writers: Vec<Reached<'_>> = Vec::new();
        for (ty, o) in ran.tys.iter().zip(ran.origins) {
            if self.reached_regions(ctx, flow, ty, o).contains(r) {
                writers.push(Reached {
                    ty,
                    origins: o.clone(),
                    enters: ctx.backings(flow, o).iter().map(|b| b.uid).collect(),
                    past: BTreeSet::new(),
                });
            }
        }
        for d in ran.got {
            let reaches = match d.uid == c.uid {
                // What its ops hand the receiving code, that code may write.
                true => self.instance_hands(ctx, flow, d, None, &NO_NODES),
                false => self.cap_reach(ctx, flow, d, &NO_NODES),
            };
            if reaches.contains(r) || d.puts.contains(r) {
                writers.extend(d.node.map(Reached::instance));
            }
        }
        writers.is_empty() || (writers.iter()).any(|w| !self.apart_in(ctx, flow, r, (w, &views)))
    }
}
