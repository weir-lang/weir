//! What a unit enters beside a task (R-Spawn clause 25). Code that starts a task on another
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
/// `exported`; what neither names is gone where the unit returns.
pub(super) fn export_beside(
    beside: BesideTasks,
    index: impl Fn(&usize) -> Option<usize>,
    exported: impl Fn(&Storage) -> Option<Storage>,
) -> BesideTasks {
    let mut out = BesideTasks::new();
    for (u, by) in beside {
        let Some(i) = index(&u) else { continue };
        let by: BTreeSet<PutBy> = (by.into_iter())
            .filter_map(|w| match w {
                PutBy::Own(s) => exported(&s).map(PutBy::Own),
                PutBy::Cap(v) => index(&v).map(PutBy::Cap),
                PutBy::Backing => Some(PutBy::Backing),
            })
            .collect();
        if !by.is_empty() {
            out.insert(i, by);
        }
    }
    out
}

/// The code a point runs, for `Checker::entered_beside`: its name in a message, the capabilities
/// it is supplied, and the types and origins of the values it is handed.
#[derive(Clone, Copy)]
pub(super) struct Ran<'a> {
    pub(super) who: &'a str,
    pub(super) got: &'a [CapInfo],
    pub(super) tys: &'a [Ty],
    pub(super) origins: &'a [BTreeSet<usize>],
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
                let reach = flow.reach(flow.origins(t));
                let runs = (ctx.scope_caps())
                    .filter(|(_, c)| c.node.is_some_and(|n| reach.contains(&n)))
                    .map(|(_, c)| c.uid);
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

    /// `note_beside_tasks` at a point that enters the instances `entered`, and the backings of
    /// owners this code cannot see where `unseen`.
    pub(super) fn entered_beside_tasks(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        entered: &VecSet<usize>,
        unseen: bool,
    ) {
        if !ctx.has_children {
            return;
        }
        let by: Vec<PutBy> = (ctx.scope_caps())
            .filter(|(_, c)| entered.contains(&c.uid) && writes_unseen(c))
            .map(|(_, c)| PutBy::Cap(c.uid))
            .chain(unseen.then_some(PutBy::Backing))
            .collect();
        self.note_beside_tasks(ctx, flow, &by, entered);
    }

    /// R-Spawn clause 25 at a point that runs the code `ran`, which enters capabilities beside a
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
            let (mut puts, mut unseen) = (BTreeSet::new(), BTreeSet::new());
            for w in by {
                match w {
                    PutBy::Own(s) => _ = puts.insert(s),
                    PutBy::Cap(k) => {
                        if let Some(d) = ran.got.get(k) {
                            self.clauses_write(ctx, d, &mut puts, &mut unseen);
                        }
                    }
                    PutBy::Backing => {
                        for o in ran.origins {
                            self.backings_put(ctx, flow, o, &mut puts, &mut unseen);
                        }
                    }
                }
            }
            self.enters_beside((ctx, flow), ran, c, (puts, unseen), span);
        }
    }

    /// What the clauses of `c`, supplied here, write: `puts`, and out of view here `unseen`.
    pub(super) fn clauses_write(
        &self,
        ctx: &Ctx,
        c: &CapInfo,
        puts: &mut BTreeSet<Storage>,
        unseen: &mut BTreeSet<PutBy>,
    ) {
        puts.extend(c.reached_puts().cloned());
        let runs = (ctx.scope_caps()).filter(|(_, d)| c.entered().any(|u| u == d.uid));
        unseen.extend(
            runs.filter(|(_, d)| writes_unseen(d))
                .map(|(_, d)| PutBy::Cap(d.uid)),
        );
    }

    /// What the backings of the owners a value holding `origins` brings write, as `clauses_write`.
    fn backings_put(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        puts: &mut BTreeSet<Storage>,
        unseen: &mut BTreeSet<PutBy>,
    ) {
        let carried = self.carried(ctx, flow, origins);
        for b in &carried.known {
            self.clauses_write(ctx, b, puts, unseen);
        }
        if carried.unseen.is_some() {
            unseen.insert(PutBy::Backing);
        }
    }

    /// The code `ran` enters `c` beside a task while it writes `puts`, and what `unseen` says:
    /// the state of `c` may reach none of `puts`. This code enters what `c` does beside those.
    pub(super) fn enters_beside(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        ran: Ran<'_>,
        c: &CapInfo,
        (mut puts, unseen): (BTreeSet<Storage>, BTreeSet<PutBy>),
        span: Span,
    ) {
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
