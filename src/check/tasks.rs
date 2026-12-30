//! What a unit enters beside a task (R-Spawn clause 28). Code that starts a task on another
//! thread takes its capabilities for storage apart from what it writes: whether an instance
//! supplied for one views that storage only the code supplying it knows. What a callback's closure
//! enters or captured is out of its view the same way. So a unit publishes the capabilities it
//! enters and the callbacks it calls while what it runs beside them writes, each with what writes
//! (`BesideTasks`), and a call, a `with` or a destruction compares what it supplies for each with
//! what those write.

use super::apart::Reached;
use super::calls::forwarded_edges;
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

/// What a unit runs beside a writer that only the code supplying it sees.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Entered {
    /// The clauses of this capability, by uid in the check, in a summary by index.
    Cap(usize),
    /// The closure for the callback parameter of this name, or a task that one left.
    Callback(String),
}

/// What a unit enters beside writers.
pub(super) type BesideTasks = BTreeMap<Entered, BTreeSet<PutBy>>;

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
        .map(|(e, by)| (e.clone(), by.iter().flat_map(here).collect()))
        .collect()
}

/// `beside` as a summary states it: the capabilities and writers by `index`, the storage by
/// `exported`; what neither names is gone where the unit returns. A callback is one of `params`,
/// and as a writer no `portable` one (R-Spawn clause 7).
pub(super) fn export_beside(
    beside: BesideTasks,
    index: impl Fn(&usize) -> Option<usize>,
    exported: impl Fn(&Storage) -> Option<Storage>,
    params: &[Param],
) -> BesideTasks {
    let writes = |p: &Param, g: &String| p.name == *g && matches!(&p.ty, Ty::Fn(f) if !f.portable);
    let mut out = BesideTasks::new();
    for (e, by) in beside {
        let e = match e {
            Entered::Cap(u) => index(&u).map(Entered::Cap),
            Entered::Callback(g) => {
                (params.iter().any(|p| p.name == g)).then_some(Entered::Callback(g))
            }
        };
        let Some(e) = e else { continue };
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
            out.insert(e, by);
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

/// What writes beside code that enters something, at a point that runs it: the storage, and
/// what may write out of view of this code.
#[derive(Clone, Default)]
pub(super) struct Written {
    pub(super) puts: BTreeSet<Storage>,
    pub(super) unseen: BTreeSet<PutBy>,
    /// Which parameters' closures write some of it, and whether the backings of the owners
    /// handed there do: writers that need not reach it by their own types (`writers_meet`).
    pub(super) closures: BTreeSet<usize>,
    pub(super) backings: bool,
}

/// What a point enters, for `note_beside_tasks`: instances by uid, and callback parameters.
#[derive(Clone, Copy)]
pub(super) struct Enters<'a> {
    pub(super) caps: &'a VecSet<usize>,
    pub(super) calls: &'a VecSet<String>,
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
    /// Adds that this code enters `e` beside `by`, but for a capability beside itself, whose
    /// clauses are its handler's to judge.
    fn note_entered(&mut self, e: Entered, by: impl IntoIterator<Item = PutBy>) {
        let own = match &e {
            Entered::Cap(u) => Some(PutBy::Cap(*u)),
            Entered::Callback(_) => None,
        };
        let mut by = by
            .into_iter()
            .filter(|w| Some(w) != own.as_ref())
            .peekable();
        if by.peek().is_some() {
            self.beside_tasks.entry(e).or_default().extend(by);
        }
    }

    /// Records what this code enters beside a task (`Checker::beside_tasks`), by the cross-thread
    /// children running here: what such a child enters, beside the writers `by` here; and
    /// `entered`, what a point here enters, beside what such a child writes. A child that code
    /// out of view left enters and writes what the capabilities and callbacks it holds may.
    pub(super) fn note_beside_tasks(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        by: &[PutBy],
        entered: Option<Enters<'_>>,
    ) {
        // An instance that runs beside its body enters what it holds (clause 21).
        for &(node, ..) in &ctx.beside.withs {
            if by.is_empty() || !flow.get(node) {
                continue;
            }
            for u in self.held_code(ctx, flow, &BTreeSet::from([node])).0 {
                self.note_entered(Entered::Cap(u), by.iter().cloned());
            }
        }
        if !ctx.has_children {
            return;
        }
        for t in ctx.in_scope() {
            let l = &ctx.locals[t];
            if !(l.kind.deferred() && l.elsewhere && flow.get(t)) {
                continue;
            }
            // One a callee or a callback left holds what its bounds name, and shows no body.
            let c = l.closure.as_deref();
            let (caps, calls): (Vec<usize>, Vec<String>) = match c {
                Some(c) => (
                    (c.eff.enters.iter().chain(&c.eff.backs).copied()).collect(),
                    c.eff.calls.iter().cloned().collect(),
                ),
                None => {
                    let (caps, mut calls) = self.held_code(ctx, flow, flow.origins(t));
                    calls.extend(l.callback.clone());
                    (caps, calls)
                }
            };
            if !by.is_empty() {
                let runs = (caps.into_iter().map(Entered::Cap))
                    .chain(calls.iter().cloned().map(Entered::Callback));
                for e in runs {
                    self.note_entered(e, by.iter().cloned());
                }
            }
            let Some(entered) = entered else { continue };
            let writes: Vec<PutBy> = (c.into_iter())
                .flat_map(|c| {
                    let destroyed = c.destroys.iter().cloned().map(Storage::Param);
                    c.puts
                        .iter()
                        .filter(|s| reached(s))
                        .cloned()
                        .chain(destroyed)
                })
                .map(PutBy::Own)
                .chain(calls.into_iter().map(PutBy::Callback))
                .collect();
            let runs = (entered.caps.iter().copied().map(Entered::Cap))
                .chain(entered.calls.iter().cloned().map(Entered::Callback));
            for e in runs {
                self.note_entered(e, writes.iter().cloned());
            }
        }
    }

    /// The instances of this code and its callback parameters among what `origins` reach: what
    /// code out of view that holds those may run.
    fn held_code(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> (Vec<usize>, Vec<String>) {
        let reach = flow.reach(origins);
        let caps = (ctx.scope_caps())
            .filter(|(_, c)| c.node.is_some_and(|n| reach.contains(&n)))
            .map(|(_, c)| c.uid)
            .collect();
        let callback = |&n: &usize| {
            let l = &ctx.locals[n];
            let name = l.callback.as_ref().or(match l.kind {
                LocalKind::Referent => Some(&l.name),
                _ => None,
            });
            name.filter(|g| ctx.callbacks.contains_key(*g)).cloned()
        };
        let calls: BTreeSet<String> = reach.iter().filter_map(callback).collect();
        (caps, calls.into_iter().collect())
    }

    /// `callee`, a callback parameter or a `dyn` box, whose closure this code does not see, is
    /// called with `got`: it may leave with each executor a task that holds what the executor's
    /// bound names (R-Held clause 10): what the closure captured, or another of `got`, which the
    /// task enters. What a forwarder is handed is held until its own `with` ends (clause 8).
    pub(super) fn left_by_callback(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (callee, caps, bounds, got): (&str, &[CapParam], &[CapBound], &[CapInfo]),
        span: Span,
    ) {
        let callback = ctx.callback_of(callee).map(str::to_string);
        for (i, (c, b)) in got.iter().zip(bounds).enumerate() {
            for x in b.inside() {
                let task = |uid, deps, enters, of| Task {
                    uid,
                    deps,
                    copies: Vec::new(),
                    values: Vec::new(),
                    enters,
                    backs: VecSet::new(),
                    body: None,
                    of,
                    span,
                };
                match x {
                    Inside::Captures => {
                        // One that a box captured is R-Dyn's.
                        let task = task(c.uid, BTreeSet::new(), VecSet::new(), callback.clone());
                        self.hold_task(ctx, flow, &task);
                    }
                    Inside::Name(n) => {
                        let j = caps.iter().position(|p| p.name == *n);
                        let Some(d) = j.and_then(|j| got.get(j)) else {
                            continue;
                        };
                        // Where it is not so, R-Bound has reported the call.
                        if !self.is_inside(ctx, flow, (caps, got), i, x) {
                            continue;
                        }
                        for (on, deps) in forwarded_edges(ctx, c, d) {
                            let task = task(on, deps, VecSet::new(), None);
                            self.hold_task(ctx, flow, &task);
                        }
                        let deps = d.node.into_iter().collect();
                        let task = task(c.uid, deps, VecSet::from([d.uid]), None);
                        self.hold_task(ctx, flow, &task);
                    }
                }
            }
        }
    }

    /// R-Spawn clause 28 for the callbacks that clause `cl` is handed: no perform of its op is
    /// told what runs beside one, so the clause itself may run none beside what writes storage
    /// it does not bind.
    pub(super) fn clause_callbacks_beside(&mut self, ctx: &Ctx, cl: &Clause) {
        let writes = |w: &PutBy| match w {
            PutBy::Own(s) => s.region().is_none_or(|r| ctx.region_binder(r).is_none()),
            PutBy::Callback(g) => (cl.params.iter())
                .any(|p| p.name == *g && matches!(&p.ty, Ty::Fn(f) if !f.portable)),
            PutBy::Cap(_) | PutBy::Backing => true,
        };
        let mut met = Vec::new();
        self.beside_tasks.retain(|e, by| match e {
            Entered::Callback(g) => {
                if by.iter().any(writes) {
                    met.push(g.clone());
                }
                false
            }
            Entered::Cap(_) => true,
        });
        for g in met {
            let msg = format!(
                "clause `{}` calls op argument `{g}` beside a write of region storage, one of the two in a task that may run on another thread; the perform site cannot check that `{g}` reaches none of that storage (write it before the task's hand-over, or once its executor's `with` ended)",
                cl.op
            );
            self.err(Rule::Spawn, cl.span, msg);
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
        if !ctx.has_children && ctx.beside.withs.is_empty() {
            return;
        }
        let by: Vec<PutBy> = (ctx.scope_caps())
            .filter(|(_, c)| entered.contains(&c.uid) && writes_unseen(c))
            .map(|(_, c)| PutBy::Cap(c.uid))
            .chain(calls.iter().cloned().map(PutBy::Callback))
            .chain(unseen.then_some(PutBy::Backing))
            .collect();
        let enters = Enters {
            caps: entered,
            calls,
        };
        self.note_beside_tasks(ctx, flow, &by, Some(enters));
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
        for (e, by) in beside {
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
                        out.backings = true;
                        for o in ran.origins {
                            self.backings_put(ctx, flow, o, &mut out);
                        }
                    }
                }
            }
            match e {
                Entered::Cap(i) => {
                    if let Some(c) = ran.got.get(i) {
                        self.enters_beside((ctx, flow), ran, c, out, span);
                    }
                }
                Entered::Callback(g) => {
                    let i = ran.code.params.iter().position(|p| p.name == g);
                    if let Some(i) = i {
                        self.callback_beside((ctx, flow), ran, i, out, span);
                    }
                }
            }
        }
    }

    /// The code `ran` runs what it is handed for parameter `i`, a callback, or a task of its,
    /// beside a task while `by` writes: this code enters what that closure does, and calls the
    /// callbacks it does, beside those writers, and what it captured may reach nothing of that.
    fn callback_beside(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        ran: Ran<'_>,
        i: usize,
        by: Written,
        span: Span,
    ) {
        let c = ran.code.closures.get(i).and_then(Option::as_deref);
        let (Some(arg), Some(origins), Some(ty)) =
            (ran.code.args.get(i), ran.origins.get(i), ran.tys.get(i))
        else {
            return;
        };
        let mut calls = ctx.callback_args(std::slice::from_ref(arg));
        let mut caps: BTreeSet<usize> = BTreeSet::new();
        if let Some(c) = c {
            let (held, on) = self.held_code(ctx, flow, origins);
            calls.extend(c.eff.calls.iter().cloned().chain(on));
            caps.extend(c.eff.enters.iter().chain(&c.eff.backs).copied().chain(held));
        }
        let writers = || {
            by.puts
                .iter()
                .filter(|s| reached(s))
                .cloned()
                .map(PutBy::Own)
        };
        for g in calls {
            let by = writers().chain(by.unseen.iter().cloned());
            self.note_entered(Entered::Callback(g), by);
        }
        let entered: Vec<CapInfo> = (ctx.scope_caps())
            .filter(|(_, d)| caps.contains(&d.uid))
            .map(|(_, d)| d.clone())
            .collect();
        let before = self.diags.len();
        for d in &entered {
            self.enters_beside((ctx, flow), ran, d, by.clone(), span);
        }
        if c.is_none() || self.diags.len() > before {
            return;
        }
        let mut meets = self.reached_regions(ctx, flow, ty, origins);
        meets.retain(|r| by.puts.contains(r) && reached(r));
        let views = Reached {
            ty,
            origins: origins.clone(),
            enters: BTreeSet::new(),
            past: BTreeSet::new(),
        };
        let met =
            (meets.iter()).find(|r| self.writers_meet((ctx, flow), ran, (&views, None), (r, &by)));
        if let Some(r) = met {
            let name = format!("the closure of argument {}", i + 1);
            self.beside_msg(ran.who, "calls", (&name, r), span);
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
        out.closures.insert(i);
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
        let mut by = by;
        by.puts.retain(reached);
        for u in c.entered() {
            let writers =
                (by.puts.iter().cloned().map(PutBy::Own)).chain(by.unseen.iter().cloned());
            self.note_entered(Entered::Cap(u), writers);
        }
        if by.puts.is_empty() {
            return;
        }
        let reach = self.cap_reach(ctx, flow, c, &NO_NODES);
        let met = (reach.intersection(&by.puts)).find(|r| {
            let views = c.node.map(Reached::instance);
            (views.as_ref())
                .is_none_or(|v| self.writers_meet((ctx, flow), ran, (v, Some(c.uid)), (r, &by)))
        });
        let Some(r) = met else { return };
        let name = c.node.map_or_else(
            || format!("the `{}` it is given", c.sig.key()),
            |n| format!("`{}`", ctx.locals[n].label()),
        );
        self.beside_msg(ran.who, "enters", (&name, r), span);
    }

    /// R-Spawn's report that `who` enters or calls (`does`) `name` beside a write of `r`.
    fn beside_msg(&mut self, who: &str, does: &str, (name, r): (&str, &Storage), span: Span) {
        let what = match r {
            Storage::Param(t) => format!("the storage behind `{t}`'s values"),
            Storage::Region(g) | Storage::Allocator(g) => format!("storage of region `{g}`"),
        };
        let apart = match r {
            Storage::Param(_) => "",
            _ => ", or keep what it reads in an arena of its own",
        };
        let msg = format!(
            "`{who}` {does} {name} while it writes {what}, one of the two in a task that may run on another thread, and {name} reads that storage: a data race (share it through `Atomic` or `Mutex`{apart})"
        );
        self.err(Rule::Spawn, span, msg);
    }

    /// Whether a value or capability `ran` is handed, through which `by` may write region storage
    /// `r`, may meet there what `views` reaches, the instance `own` of `ran`'s where it is one
    /// (`apart_in`). A closure writes only where `by` says so.
    fn writers_meet(
        &self,
        (ctx, flow): (&Ctx, &Flow),
        ran: Ran<'_>,
        (views, own): (&Reached<'_>, Option<usize>),
        (r, by): (&Storage, &Written),
    ) -> bool {
        let mut writers: Vec<Reached<'_>> = Vec::new();
        for (i, (ty, o)) in ran.tys.iter().zip(ran.origins).enumerate() {
            let backs = ctx.backings(flow, o);
            let mut enters: BTreeSet<usize> = backs.iter().map(|b| b.uid).collect();
            let writes = match ran.code.closures.get(i).and_then(Option::as_deref) {
                Some(c) => {
                    enters.extend(c.eff.enters.iter().chain(&c.eff.backs));
                    by.closures.contains(&i)
                }
                None => {
                    by.backings && !backs.is_empty()
                        || self.reached_regions(ctx, flow, ty, o).contains(r)
                }
            };
            if writes {
                writers.push(Reached {
                    ty,
                    origins: o.clone(),
                    enters,
                    past: BTreeSet::new(),
                });
            }
        }
        for d in ran.got {
            let reaches = match Some(d.uid) == own {
                // What its ops hand the receiving code, that code may write.
                true => self.instance_hands(ctx, flow, d, None, &NO_NODES),
                false => self.cap_reach(ctx, flow, d, &NO_NODES),
            };
            if reaches.contains(r) || d.puts.contains(r) {
                writers.extend(d.node.map(Reached::instance));
            }
        }
        writers.is_empty() || (writers.iter()).any(|w| !self.apart_in(ctx, flow, r, (w, views)))
    }
}
