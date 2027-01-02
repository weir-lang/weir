//! R-Edge at program points: dependencies at uses (R-Escape), scope ends, owner backings and
//! the records the points pass (`Borrower`, `TokenHold`); R-Loan at a use that may enter an
//! instance is `entering`, R-Migrate and R-Spawn are `migrate`.

mod entering;
mod migrate;

use super::*;
use carrier::Carried;
pub(super) use entering::Run;
use std::borrow::Cow;
use std::ops::Range;

/// Why an abort cannot run the guards it crosses, or release the owners it unwinds.
pub(super) enum Unwound {
    /// A crossed guard names this local, which is moved or consumed by then.
    Moved(usize),
    /// A crossed guard names the first local, which depends on the second, gone by then.
    Dep(usize, usize),
    /// The owner it unwinds, the first local, releases its region through its backing, and
    /// depends on the second, gone by then (R-Owner clause 5).
    Release(usize, usize),
}

/// The arguments a call, perform or `with` hands the code it runs, as `Checker::typed` reads
/// them: each one's closure, type and origins.
pub(super) type ArgParts<'a> = (
    &'a [Option<Rc<ClosureSig>>],
    &'a [Ty],
    &'a [BTreeSet<usize>],
);

/// No arguments (`ArgParts`): a use of an owner that hands it nothing else.
pub(super) const NO_ARGS: ArgParts<'static> = (&[], &[], &[]);

/// No node: a walk over all it reaches (`Flow::reach_but`).
pub(super) static NO_NODES: BTreeSet<usize> = BTreeSet::new();

/// What a value carries from this code's caller out of view (`Checker::carried`): an owner's
/// backing (R-BoundSupply clause 4).
pub(super) const OWNER_UNSEEN: &str = "an owner whose backing";

/// A borrow a use that may enter an instance meets (`Checker::borrowers`, R-Loan).
#[derive(Clone)]
pub(super) struct Borrower {
    /// Every node it reaches.
    reach: BTreeSet<usize>,
    /// The local holding it; `None` for a value handed to the use.
    holder: Option<usize>,
    /// An `&mut`, or a handed value whose type is not known here (decision 147).
    excl: bool,
    /// What a closure holding no `&mut` writes.
    writes: BTreeSet<usize>,
}

impl Borrower {
    /// Whether it borrows state node `s`, with whether it is exclusive there: it may write `s`,
    /// the only kind a `shared` use conflicts with (Mode).
    fn of(&self, s: usize) -> Option<bool> {
        (self.reach.contains(&s)).then(|| self.excl || self.writes.contains(&s))
    }

    /// How R-Loan's messages name it.
    fn who(&self, ctx: &Ctx) -> String {
        match self.holder {
            Some(h) => format!("`{}`", ctx.locals[h].label()),
            None => "an argument".to_string(),
        }
    }

    /// Values handed to code a point runs whose types are not known there: each may be an
    /// exclusive borrow (decision 147).
    pub(super) fn untyped(flow: &Flow, handed: &[BTreeSet<usize>]) -> Vec<Borrower> {
        (handed.iter())
            .map(|o| Borrower {
                reach: flow.reach(o),
                holder: None,
                excl: true,
                writes: BTreeSet::new(),
            })
            .collect()
    }
}

/// Code that runs at a point inside a clause and may enter the clause's own instance
/// (`Checker::own_entry`, R-Loan clause 5), with the point's effect.
#[derive(Clone, Copy)]
pub(super) enum Entrant<'e> {
    /// The body `resume` or `cancel` runs, lent the clause's hold.
    Body,
    /// Other tasks, at an S edge through an outer capability.
    Tasks(&'e Eff),
    /// Code a scheduling point inside lets run beside a `shared` clause (Q4's kept scheduling
    /// points, decision 13502).
    Sched(&'e Eff),
}

/// One point's use (`Checker::run_point`): what its code enters, with what it is handed, and how
/// clause 5 judges what it is handed.
pub(super) struct Use<'a> {
    /// What the code that runs here enters (R-Loan clauses 1–2, 8); `None` for a point that runs
    /// no code but its own edges (an `abort`, a `with`'s delimiter clauses).
    pub(super) entry: Option<&'a Eff>,
    /// What that code is handed (R-Loan clause 3, *Handing*).
    pub(super) handed: &'a [BTreeSet<usize>],
    /// How a handed value counts as a borrow at the point (R-Loan clause 4).
    pub(super) met: Met<'a>,
}

/// How the values a point hands its code borrow there (`Use::met`).
pub(super) enum Met<'a> {
    /// None counts: the point is no scheduling point inside a clause, or hands nothing.
    None,
    /// Each may be exclusive: its type is not known there (decision 147).
    Untyped,
    /// Each by its type, `handed` being the arguments' origins, and the called closure local.
    Typed(&'a [Option<Rc<ClosureSig>>], &'a [Ty], Option<usize>),
}

impl<'a> Use<'a> {
    /// A point whose code enters `entry`, handed nothing.
    pub(super) fn entering(entry: &'a Eff) -> Self {
        Use {
            entry: Some(entry),
            handed: &[],
            met: Met::None,
        }
    }
}

/// How the suspension state at a migration point holds a capability token
/// (`Checker::held_tokens`, R-Migrate).
pub(super) enum TokenHold<'c> {
    /// Later code names it.
    Named(&'c str),
    /// The drop glue of live local `.1` uses it, its capability of effect `.0`.
    Glue(String, usize),
    /// Destroying live local `.1` may use it, capability `.0` of a `drops` bound.
    Drops(String, usize),
    /// Reclaiming live local `.0` uses it, a `Free` capability.
    Free(usize),
    /// An `on_abort` guard in force uses it.
    Guard(&'c str),
}

impl TokenHold<'_> {
    /// How R-Migrate's messages say the state holds the token.
    pub(super) fn describe(&self, ctx: &Ctx) -> String {
        let label = |id: usize| ctx.locals[id].label();
        match self {
            TokenHold::Named(n) => format!("capability `{n}`"),
            TokenHold::Glue(eff, id) => format!(
                "the `{eff}` capability that the drop glue of `{}` uses",
                label(*id)
            ),
            TokenHold::Drops(n, id) => {
                format!(
                    "capability `{n}`, which destroying `{}` may use",
                    label(*id)
                )
            }
            TokenHold::Free(id) => format!(
                "the `Free` capability that reclaiming `{}` uses",
                label(*id)
            ),
            TokenHold::Guard(n) => {
                format!("capability `{n}`, which an `on_abort` guard in force uses")
            }
        }
    }
}

impl<'p> Checker<'p> {
    /// Whether a local still owed destruction or consumption keeps an obligation at its owner:
    /// a `self` field in `finally`/drop glue owes only linear consumption, since field glue runs
    /// after the body. A capture is owed by the enclosing frame, not by the closure.
    pub(super) fn owes(&self, l: &LocalInfo) -> bool {
        !l.captured && self.owed(l)
    }

    /// `owes`, counting a capture too: the enclosing frame still holds it after the closure
    /// returns and destroys it later, so its destruction is still to come here. A region its
    /// type names must outlive it (R-Escape, core.md §8.1 (b)). A pure dependency node holds no
    /// value, so it owes nothing whatever its type (an `Element` node carries its elements'
    /// type for R-Spawn).
    pub(super) fn owed(&self, l: &LocalInfo) -> bool {
        !l.kind.deferred()
            && !l.kind.is_node()
            && if matches!(l.kind, LocalKind::SelfField { glue: true, .. }) || l.literal {
                self.local_is_linear(l)
            } else {
                l.held_param || self.local_is_linear(l) || self.local_must_destroy(l)
            }
    }

    /// Locals live after the current point: owned values that must still be destroyed, values
    /// later code names, and pending values.
    pub(super) fn live(&self, ctx: &Ctx, flow: &Flow) -> Vec<usize> {
        (ctx.in_scope())
            .filter(|&id| {
                let l = &ctx.locals[id];
                flow.get(id) && (self.live_later(ctx, l) || self.owes(l))
            })
            .collect()
    }

    /// Whether code after the current point names the local, or its parent still holds it.
    pub(super) fn live_later(&self, ctx: &Ctx, l: &LocalInfo) -> bool {
        match l.kind {
            LocalKind::Var(uses) | LocalKind::SelfField { uses, .. } => {
                uses.is_some_and(|u| self.live.used(&ctx.live, u))
            }
            LocalKind::Pending | LocalKind::Child => true,
            LocalKind::Referent
            | LocalKind::SelfState
            | LocalKind::Instance
            | LocalKind::State
            | LocalKind::Frame
            | LocalKind::Generation
            | LocalKind::Variant
            | LocalKind::Replaced
            | LocalKind::Element
            | LocalKind::Shared
            | LocalKind::Holder
            | LocalKind::Home
            | LocalKind::Lent
            | LocalKind::Loan => false,
        }
    }

    /// R-Escape at a use of local `id`: every storage it depends on must still be owned at this
    /// point, transitively: its borrow origins, the owners of the regions its type names, and
    /// theirs. Flow-sensitive, so a move or `destroy` on any path into this point counts.
    pub(super) fn check_deps(&mut self, ctx: &Ctx, flow: &Flow, id: usize, span: Span) {
        self.release_deps(ctx, flow, id, true, span);
    }

    /// `check_deps` where local `id` is released (`destroy`): unless `reads` (its glue sees
    /// a borrow it holds, `release_sees_borrows`), an ended loan it holds, and a borrow into a shape
    /// that has changed, are no use of it, and only the storage it depends on must still be owned
    /// (R-Loan clause 1).
    pub(super) fn release_deps(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        reads: bool,
        span: Span,
    ) {
        let by = if reads { By::Use } else { By::Release };
        self.local_deps(ctx, flow, (id, by), span, Vec::new());
        self.child_written_use(ctx, flow, id, span);
    }

    /// R-Spawn clause 19: a cross-thread `held` task that took an `&mut` writes what it reaches
    /// until its `with` ends, so this code may not use that storage meanwhile, even to read it.
    /// A block's tasks are in scope until its end is checked, so those of a block whose end
    /// this is count.
    pub(super) fn child_written_use(&mut self, ctx: &Ctx, flow: &Flow, id: usize, span: Span) {
        if !ctx.has_children {
            return;
        }
        let mut children = (ctx.in_scope())
            .filter(|&c| {
                let l = &ctx.locals[c];
                c != id && l.kind.deferred() && l.elsewhere && flow.get(c)
            })
            .peekable();
        if children.peek().is_none() {
            return;
        }
        let by = BTreeSet::from([id]);
        let mut used = ctx.reach_atoms(flow, flow.origins(id));
        used.insert(id);
        for c in children {
            let written = self.child_writes(ctx, flow, c).named();
            let task = Some(flow.origins(c));
            if self.races(ctx, flow, (&written, task), (&used, Some(&by))) {
                let l = &ctx.locals[id];
                let writer = "a cross-thread task writes until its `with` ends";
                let msg = if l.kind.deferred() {
                    format!(
                        "`{}` may run here and use what {writer}: a data race",
                        l.label()
                    )
                } else {
                    format!("this uses `{}`, which {writer}: a data race", l.label())
                };
                self.err_noted(Rule::Spawn, span, msg, LocalInfo::held_note(&ctx.locals[c]));
                return;
            }
        }
    }

    /// R-Spawn clauses 14 and 19 at a perform handing over task `id`: its copies were taken at
    /// its literal (R-Held clause 4), before the later arguments ran, so the cross-thread
    /// children those arguments made (locals from `from` on) were never checked against them
    /// there; the two run beside each other, so neither may write what the other uses.
    pub(super) fn beside_later_args(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        from: usize,
        span: Span,
    ) {
        let mut later = (from..id)
            .filter(|&c| {
                let l = &ctx.locals[c];
                l.kind.deferred() && l.elsewhere && flow.get(c)
            })
            .peekable();
        if later.peek().is_none() {
            return;
        }
        let (writes, uses) = (
            self.child_writes(ctx, flow, id).named(),
            ctx.reach_atoms(flow, flow.origins(id)),
        );
        let mine = Some(flow.origins(id));
        for c in later {
            let other = self.child_writes(ctx, flow, c).named();
            let by = Some(flow.origins(c));
            let reach = ctx.reach_atoms(flow, flow.origins(c));
            if self.races(ctx, flow, (&writes, mine), (&reach, by))
                || self.races(ctx, flow, (&other, by), (&uses, mine))
            {
                let msg = "this task's copies, taken where its literal is written, reach what a cross-thread task a later argument handed over uses or writes: a data race";
                self.err_noted(Rule::Spawn, span, msg, LocalInfo::held_note(&ctx.locals[c]));
                return;
            }
        }
    }

    /// `check_deps` where a held value or a `held` task is destroyed, with a note at where it
    /// started being held.
    pub(super) fn check_held_deps(&mut self, ctx: &Ctx, flow: &Flow, id: usize, end: Span) {
        self.local_deps(
            ctx,
            flow,
            (id, By::Use),
            end,
            LocalInfo::held_note(&ctx.locals[id]),
        );
        // A cross-thread child's races with its siblings are R-Spawn's at the spawns.
        if !(ctx.locals[id].kind == LocalKind::Child && ctx.locals[id].elsewhere) {
            self.child_written_use(ctx, flow, id, end);
        }
    }

    /// Where a `with` ends (its `finally` runs), the children of the scope binding its
    /// capability end, its `held` tasks: what each depends on must still be owned (unless a block
    /// end already reported what it holds), the copies in their frames included; then they are
    /// gone, with those copies.
    pub(super) fn run_held(&mut self, ctx: &Ctx, flow: &mut Flow, ids: &[usize], end: Span) {
        for &id in ids {
            let reported = ctx.escaped.iter().any(|&(h, _)| h == id);
            if ctx.locals[id].kind.deferred() && flow.get(id) && !flow.dead && !reported {
                self.check_held_deps(ctx, flow, id, end);
            }
        }
        for &id in ids {
            flow.set(id, false);
        }
    }

    /// R-Escape (R-Loan for an ended loan, which counts only by a use) at what `by` does with
    /// local `id`: what it depends on must still be owned.
    pub(super) fn local_deps(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (id, by): (usize, By),
        span: Span,
        notes: Vec<Note>,
    ) {
        let l = &ctx.locals[id];
        if let Some(o) = self.lost_dep(ctx, flow, (l.ty(), by), flow.origins(id), Some(id)) {
            let who = format!("`{}`", l.label());
            let o = match by {
                By::Use => ctx.lost_loan(flow, flow.origins(id)).unwrap_or(o),
                _ => o,
            };
            let site = flow.store_site(id, o);
            let path = self.node_owned_path(ctx, flow, id, |n| n == o);
            let owned = self.shape_agrees((ctx, flow), (o, flow.origins(id), Some(id)), path);
            if !self.report_ended_loan(ctx, (&who, site), o, span, owned.clone()) {
                let msg = format!("{who} depends on {}", ctx.locals[o].lost());
                let mut notes = notes;
                notes.extend(self.lent_tie_note(ctx, o));
                self.err_owned((Rule::Escape, span), msg, (notes, Blame::new()), owned);
            }
        }
    }

    /// `check_deps` for evaluated argument `arg` (1-based) of type `ty` holding `origins`.
    pub(super) fn check_value_deps(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        ty: &Ty,
        origins: &BTreeSet<usize>,
        arg: usize,
        span: Span,
    ) {
        let who = format!("argument {arg}");
        self.value_deps(ctx, flow, (ty, origins), &who, span);
    }

    /// `check_deps` for a value no local holds (`who` names it) of type `ty` holding `origins`.
    pub(super) fn value_deps(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        who: &str,
        span: Span,
    ) {
        if let Some(o) = self.lost_dep(ctx, flow, (ty, By::Use), origins, None) {
            let o = ctx.lost_loan(flow, origins).unwrap_or(o);
            let path = self.owned_path(ctx, flow, (ty, origins), |n| n == o);
            let owned = self.shape_agrees((ctx, flow), (o, origins, None), path);
            if !self.report_ended_loan(ctx, (who, None), o, span, owned.clone()) {
                let msg = format!("{who} depends on {}", ctx.locals[o].lost());
                let notes = self.lent_tie_note(ctx, o).into_iter().collect();
                self.err_owned((Rule::Escape, span), msg, (notes, Blame::new()), owned);
            }
        }
    }

    /// The note a loss of `o` gives where it is the dead generation of a variant node a call
    /// tied its result to only because another type parameter's `canon` bound lends out of a
    /// value of a parameter's type (`NodeFacts::lent_ties`, R-ShapeStable clause 12).
    fn lent_tie_note(&self, ctx: &Ctx, o: usize) -> Option<Note> {
        if ctx.locals[o].kind != LocalKind::Replaced {
            return None;
        }
        let v = (ctx.nodes.gens.iter()).find_map(|(&v, &g)| (g == o).then_some(v))?;
        let (span, msg) = ctx.nodes.lent_ties.get(&v)?;
        Some(Note {
            span: *span,
            msg: msg.clone(),
            surface: None,
        })
    }

    /// The cause of a dependency lost at `o`, held by local `holder` or a value no local holds,
    /// holding `origins`: the parameter the holder's path `path` leaves through
    /// (`owned_path`); where `o` is a shape lost (the dead generation of the variant node of a
    /// parameter's referent holding a borrow only inside values of a parameter,
    /// `param_stand_in`), that parameter, unless an assignment retired into `o` the holder or
    /// a node it reaches, which it would have retired with every parameter closed
    /// (`NodeFacts::retired_anyway`): a borrow of the payload itself (`*out = Some(&n.val)`)
    /// loses its variant whatever the bound says.
    fn shape_agrees(
        &self,
        (ctx, flow): (&Ctx, &Flow),
        (o, origins, holder): (usize, &BTreeSet<usize>, Option<usize>),
        path: Option<(String, Span)>,
    ) -> Option<(String, Span)> {
        if ctx.locals[o].kind != LocalKind::Replaced {
            return path;
        }
        let shape = (ctx.nodes.gens.iter())
            .find_map(|(&v, &g)| (g == o).then_some(v))
            .and_then(|v| (ctx.nodes.variants.iter()).find_map(|(&s, &x)| (x == v).then_some(s)))
            .and_then(|s| self.param_stand_in(ctx, s));
        let Some((q, at)) = shape else {
            return path;
        };
        let mut held = flow.reach(origins);
        held.extend(holder);
        let retired = held
            .iter()
            .any(|&n| ctx.nodes.retired_anyway.contains(&(o, n)));
        (!retired).then_some((q, at))
    }

    /// The first storage a value of type `ty` holding `origins` depends on (its origins, the
    /// owners of the regions its type names, transitively) that is no longer owned in `flow`, as
    /// far as what is done `by` it minds. Where `finally` or drop glue decomposes `self`, a type
    /// naming a non-`copy` type parameter also names the region the owner field binds, where an
    /// instance may have put that value.
    pub(super) fn lost_dep(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, by): (&Ty, By),
        origins: &BTreeSet<usize>,
        own: Option<usize>,
    ) -> Option<usize> {
        let home = ctx.self_home();
        let mut seen: BTreeSet<usize> = own.into_iter().collect();
        let mut work: Vec<usize> = (origins.iter().copied())
            .chain(self.dep_binders((ctx, flow), home, ty))
            .collect();
        let spared = |o: usize| match by {
            By::Use => false,
            By::Exit => ctx.ended_loan(o).is_some(),
            By::Release => ctx.ended_loan(o).is_some() || ctx.locals[o].kind == LocalKind::Replaced,
        };
        while let Some(o) = work.pop() {
            if !seen.insert(o) || spared(o) {
                continue;
            }
            if self.dead(ctx, flow, o) {
                return Some(o);
            }
            work.extend(flow.origins(o).iter().copied());
            work.extend(self.dep_binders((ctx, flow), home, ctx.locals[o].ty()));
        }
        None
    }

    /// What a value of type `ty` depends on through its regions (`region_owners`) and, where
    /// `finally` or drop glue decomposes `self`, the binder of the region the owner field binds
    /// for a type naming a non-`copy` type parameter (`lost_dep`).
    fn dep_binders(
        &self,
        (ctx, flow): (&Ctx, &Flow),
        home: Option<&RegionId>,
        ty: &Ty,
    ) -> BTreeSet<usize> {
        let mut out = self.region_owners(ctx, flow, ty);
        if let Some(h) = home
            && self.opaque_storage(ty)
        {
            out.extend(ctx.region_binder(h.name()));
        }
        if let Some(b) = (self.moving_home.as_ref()).and_then(|r| ctx.region_binder(r)) {
            out.remove(&b);
        }
        out
    }

    /// The type parameter not bound `owned` through whose values alone a value of type `ty`
    /// holding `origins` reaches a node `to` accepts: every path of origins (as `lost_dep`
    /// follows them, region binders included) to such a node leaves some storage through what
    /// that storage holds only inside values of it (`held_in_param`). With `owned` no value of
    /// it holds a borrow (R-TypeBound clause 12), so no such path is left. `None` where a path
    /// is left, or where paths leave through two parameters' values (`owned` on one alone
    /// leaves the other's).
    pub(super) fn owned_path(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        to: impl Fn(usize) -> bool,
    ) -> Option<(String, Span)> {
        let home = ctx.self_home();
        let (cut, mut work) = self.held_in_param((ctx, flow), (ty, origins), None);
        work.extend(self.dep_binders((ctx, flow), home, ty));
        self.owned_walk(ctx, flow, (cut, work), to)
    }

    /// `owned_path` from storage node `n` itself.
    pub(super) fn node_owned_path(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        n: usize,
        to: impl Fn(usize) -> bool,
    ) -> Option<(String, Span)> {
        self.owned_walk(ctx, flow, (None, vec![n]), to)
    }

    /// `owned_path`'s walk from `work`, with the parameter `cut` already left through: the one
    /// parameter every cut path leaves through, if `to` is reached by none uncut.
    fn owned_walk(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (cut, mut work): (Option<(String, Span)>, Vec<usize>),
        to: impl Fn(usize) -> bool,
    ) -> Option<(String, Span)> {
        let home = ctx.self_home();
        let mut cuts: BTreeMap<String, Span> = cut.into_iter().collect();
        let mut seen = BTreeSet::new();
        while let Some(o) = work.pop() {
            if !seen.insert(o) {
                continue;
            }
            if to(o) {
                return None;
            }
            let l = &ctx.locals[o];
            let stored = match (l.kind, l.ty()) {
                (LocalKind::Referent, Ty::Borrow(_, t, _)) => Some(&**t),
                (LocalKind::Referent | LocalKind::Var(_) | LocalKind::Pending, t) => Some(t),
                _ => None,
            };
            let (p, follow) = match stored {
                Some(t) => self.held_in_param((ctx, flow), (t, flow.origins(o)), Some(o)),
                None => (None, flow.origins(o).iter().copied().collect()),
            };
            cuts.extend(p);
            work.extend(follow);
            work.extend(self.dep_binders((ctx, flow), home, l.ty()));
        }
        let mut cuts = cuts.into_iter();
        match (cuts.next(), cuts.next()) {
            (Some(p), None) => Some(p),
            _ => None,
        }
    }

    /// What storage of type `ty` holding `origins` holds only inside values of a type parameter
    /// not bound `owned` (that parameter, `borrow_only_in_param`), and the origins it holds
    /// otherwise: where its type holds a borrow only inside such values, those a trait op's
    /// handed-out `Mutex` payload gave `holder` (any holder for a value no local holds) that
    /// `owned` leaves holding borrows on this path (`Flow::elided_gains`), a loan's dead generation
    /// standing for its loan; for an `&mut`
    /// parameter `holder` of such a pointee (`self: &mut List<T>`), its referents
    /// (`out_referents`), which the walk leaves through, and what they do not hold: a store
    /// into a referent gave what it holds to it and to every borrow of it, as `self.head = n`
    /// does.
    fn held_in_param(
        &self,
        (ctx, flow): (&Ctx, &Flow),
        (ty, origins): (&Ty, &BTreeSet<usize>),
        holder: Option<usize>,
    ) -> (Option<(String, Span)>, Vec<usize>) {
        if let Some(p) = self.borrow_only_in_param(ty) {
            let gains = &flow.elided_gains;
            let (uncut, cut): (Vec<usize>, Vec<usize>) =
                (origins.iter().copied()).partition(|&o| {
                    // A write re-points a holder of a loan to the loan's dead generation.
                    let o = ctx.ended_loan(o).unwrap_or(o);
                    (gains.iter()).any(|&(h, x)| x == o && holder.is_none_or(|g| g == h))
                });
            return ((!cut.is_empty()).then_some(p), uncut);
        }
        let content = match ty {
            Ty::Borrow(_, pointee, _) => self.borrow_only_in_param(pointee).is_some(),
            _ => false,
        };
        if !content {
            return (None, origins.iter().copied().collect());
        }
        let referents: BTreeSet<usize> = (ctx.out_referents.iter())
            .filter(|&(_, &h)| Some(h) == holder)
            .map(|(&r, _)| r)
            .collect();
        let rest = (origins.iter().copied())
            .filter(|o| {
                referents.contains(o) || !referents.iter().any(|&r| flow.origins(r).contains(o))
            })
            .collect();
        (None, rest)
    }

    /// Whether storage `o` is gone on this path: a dependency node or a non-copy value that is
    /// not owned, or a `held` parameter spent on it (R-Held clause 1). A copy local stays
    /// usable until its scope ends (block exit checks
    /// that), and uninitialised storage exists (R-Init judges its reads).
    pub(super) fn dead(&self, ctx: &Ctx, flow: &Flow, o: usize) -> bool {
        let l = &ctx.locals[o];
        !flow.get(o)
            && l.kind != LocalKind::Holder
            && !flow.uninit.contains_key(&o)
            && (l.kind.is_node() || l.held_param || !self.local_is_copy(l))
    }

    /// R-Escape at a use of capability `name` (a perform, a capability argument, a closure
    /// call, `finally`): its instance and what it depends on must still be owned.
    pub(super) fn cap_use(&mut self, ctx: &Ctx, flow: &Flow, c: &CapInfo, name: &str, span: Span) {
        let Some(n) = c.node else { return };
        let of = BTreeSet::from([n]);
        if let Some(o) = self.lost_dep(ctx, flow, (&Ty::Unit, By::Use), &of, None) {
            let who = format!("capability `{name}`");
            let o = ctx.lost_loan(flow, &of).unwrap_or(o);
            if !self.report_ended_loan(ctx, (&who, None), o, span, None) {
                let msg = format!("{who} depends on {}", ctx.locals[o].lost());
                self.err(Rule::Escape, span, msg);
            }
        }
    }

    /// R-Owner / R-Escape after every operand of a call, `with` or `new` is evaluated:
    /// an operand may have destroyed or moved what a capability argument depends on. A
    /// capability argument left behind by a migration point is R-Migrate (`stale_use`). An
    /// owner's capability is used here, by code that allocates or frees through it: what its
    /// use writes (`owner_puts`, the token's `puts`) is written here, as a bound instance's
    /// writes are wherever its node runs (`held_puts`).
    pub(super) fn recheck_caps(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        caps: &[CapArg],
        got: &[CapInfo],
    ) -> bool {
        let mut ok = true;
        for (a, c) in caps.iter().zip(got) {
            match &a.kind {
                CapArgKind::Region(o, _) => match self.live_owner(ctx, flow, o, a.span) {
                    // Its uses run its backings' clauses, which an operand may have ended, and
                    // which a migration point may have left behind.
                    Some(_) => {
                        if let Some(n) = c.node {
                            self.check_deps(ctx, flow, n, a.span);
                            let backings = ctx.owner_tokens(flow, flow.origins(n));
                            self.stale_use(ctx, flow, backings, a.span, "this capability argument");
                        }
                        if let (Some(n), Some(r)) = (c.node, &c.sig.region) {
                            self.owner_writes(ctx, flow, flow.origins(n), c.sig.role, r, a.span);
                        }
                    }
                    None => ok = false,
                },
                CapArgKind::Name(x) => {
                    self.cap_use(ctx, flow, c, x, a.span);
                    self.stale_use(ctx, flow, [c.uid], a.span, "this capability argument");
                }
            }
        }
        ok
    }

    /// The locals an abort to `t` unwinds above `bound` (`t`, or a `with` it stops at) end
    /// there, as at a block end, so a local or `&mut` parameter's referent that outlives the
    /// abort may not keep a borrow of one (`scope_end_escape`). A non-copy local is unowned on
    /// the abort path, which `check_deps` sees at a later use; a copy local is never dead, so its
    /// holders are checked here.
    pub(super) fn unwound_holders(
        &mut self,
        ctx: &Ctx,
        state: &Flow,
        (t, bound): (Level, Level),
        span: Span,
    ) {
        let ended: BTreeSet<usize> = (ctx.in_scope())
            .filter(|&id| {
                let l = &ctx.locals[id];
                l.level > bound && matches!(l.kind, LocalKind::Var(_)) && self.local_is_copy(l)
            })
            .collect();
        if ended.is_empty() {
            return;
        }
        let ends = ScopeEnd {
            nodes: &ended,
            what: "the scopes this abort unwinds",
            end: span,
        };
        let holders = (ctx.in_scope())
            .filter(|&id| ctx.locals[id].level <= t)
            .chain(ctx.out_referents.keys().copied());
        let _ = self.scope_end_escape(ctx, state, &ends, None, holders);
    }

    /// Local `id` ends on abort path `state`, as at a block end: what it still owes there
    /// (R-Edge clause 3), partly initialised storage holding fields that need destruction
    /// (`Held::Part`, R-Init) or, for a value in scope (`scoped`: `L_h(p)`), one its owner owes
    /// (`owes`; `Held::Whole`). Its storage leaves the path.
    pub(super) fn ends_owing(
        &self,
        ctx: &Ctx,
        state: &mut Flow,
        id: usize,
        scoped: bool,
    ) -> Option<init::Held> {
        let held = match self.init_scope_end(ctx, state, id) {
            Some(init::Held::Part) => Some(init::Held::Part),
            _ => {
                (scoped && state.get(id) && self.owes(&ctx.locals[id])).then_some(init::Held::Whole)
            }
        };
        state.set(id, false);
        held
    }

    /// The block holding child `c` ends in `state`, or never ends, where a path leaves (an
    /// abort, a path that dies) (R-Escape): a child that may run on another thread runs until
    /// that block ends, so what it depends on must still be owned. The dependency lost, if any;
    /// none for a local that is no cross-thread child.
    pub(super) fn joined(&self, ctx: &Ctx, state: &Flow, c: usize) -> Option<usize> {
        let l = &ctx.locals[c];
        if !l.elsewhere {
            return None;
        }
        self.lost_dep(ctx, state, (l.ty(), By::Use), state.origins(c), Some(c))
    }

    /// Reports `joined`'s loss `lost` for child `c`, where a path leaves at `span`.
    pub(super) fn joined_err(&mut self, ctx: &Ctx, c: usize, lost: usize, span: Span) {
        let l = &ctx.locals[c];
        let (rule, lost) = ctx.lost_rule(lost);
        let msg = format!(
            "where this path leaves, `{}` may still run on another thread until its `with` ends, and it depends on {lost}",
            l.label(),
        );
        self.err_noted(rule, span, msg, LocalInfo::held_note(l));
    }

    /// In `finally`, code entering `entered` (`entry_check`'s use, whatever runs it: a perform,
    /// a call or glue given the own capability, a release whose block it frees, an owner's
    /// backing, a resumed or cancelled body) runs the own instance's clauses there: they read
    /// `self` (decision 34) and write its `mut` fields (`own_clauses_write`).
    pub(super) fn own_entered(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        entered: &VecSet<usize>,
        (span, what): (Span, &str),
    ) {
        if ctx.own_cap.is_some_and(|o| entered.contains(&o)) {
            self.reentry_check(ctx, flow, what, span);
            self.own_clauses_write(ctx, flow, entered);
        }
    }

    /// In `finally`, code entering `enters` (a point's own, a resumed or cancelled body, or a
    /// task it hands over) may run the own instance's clauses, which write the fields the
    /// handler declares `mut` (R-SharedState): a write of `self`'s storage (R-ShapeStable
    /// clause 5, decisions 768, 845).
    pub(super) fn own_clauses_write(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        enters: &VecSet<usize>,
    ) {
        if ctx.own_writes_self() && ctx.own_cap.is_some_and(|o| enters.contains(&o)) {
            let state = ctx.self_state.into_iter().chain(ctx.self_deps).collect();
            self.retire_variants(ctx, flow, &state);
        }
    }

    /// A direct use of an owner (a capability argument `r.alloc`/`r.free`, `recheck_caps`; an
    /// owner operand, `through_backing`) writes `owner_puts` here.
    pub(super) fn owner_writes(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        role: Role,
        region: &str,
        span: Span,
    ) {
        for r in ctx.owner_puts(flow, origins, role, region) {
            self.region_write(ctx, flow, r, span);
        }
    }

    /// R-Owner clause 7, the one charge of a use of what a value carries (`Carried`) that runs a
    /// backing out of view: one whose backing is not among the backings in view, or that may run
    /// one this code cannot see (`Carried::charged`). The use charges `role`'s atom (`Alloc` for
    /// an allocation or for code that may allocate or release, `Free` for a release), and its
    /// caller holds the backing's row where it supplies the owner (R-BoundSupply). A backing in
    /// view had its row charged where the owner was made (`check_owner_new`). Only a value that
    /// holds or borrows an instance itself (`Carry::held`; `None`: an owner operand) is charged:
    /// one that may carry only through a type parameter is its instantiating caller's, which sees
    /// the owner and holds its backing there (`Carry::generic`). Every use comes here: an owner
    /// operand (`through_backing`), a release (`release_value`, `destroy_here`), a call,
    /// perform, `with` or `resume` handing one on (`backing_entry`), a region token
    /// (`region_cap`) and a `Slots` table's (`table_backing`).
    pub(super) fn owner_charge(
        &self,
        carried: &Carried,
        (role, ty): (Role, Option<&Ty>),
    ) -> Option<Atom> {
        let out = ty.is_none_or(|t| self.idx.carry(t).held) && carried.charged();
        out.then(|| Atom::Named(EffAtom::named(role.effect())))
    }

    /// The declared result types of the ops of a capability of `sig` that may lend code
    /// performing them what its instance's state carries (R-HandOut clause 1): a result that
    /// may carry (`Index::may_carry`), an owner borrowed out of a field among them, whose
    /// backing the code may enter; `None` when none does.
    pub(super) fn op_results(&self, sig: &CapSig) -> Option<Rc<[Ty]>> {
        let e = self.idx.effect_decl(&sig.effect)?;
        let sub = subst_for(&e.tparams, &sig.args);
        let lent: Vec<Ty> = (e.ops.iter())
            .map(|o| o.ret.subst_ty(&sub))
            .filter(|t| self.idx.may_carry(t))
            .collect();
        (!lent.is_empty()).then(|| lent.into())
    }

    /// Runs `f`, which takes abort paths into `flow`, as a trial: when it finds a failure, it
    /// leaves no trace (no guard counts as run, no path is taken, no run-order edge visited).
    /// Returns whether it failed.
    pub(super) fn abort_trial(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        f: impl FnOnce(&mut Self, &mut Ctx, &mut Flow),
    ) -> bool {
        let ran: Vec<bool> = ctx.guards.iter().map(|g| g.ran).collect();
        let (aborted, unwinding) = (flow.aborted.clone(), flow.unwinding.clone());
        let probe = self.probe.as_ref().map(|p| p.mark());
        let ((), failed) = self.trial(|c| f(c, ctx, flow));
        if failed {
            for (g, ran) in ctx.guards.iter_mut().zip(ran) {
                g.ran = ran;
            }
            (flow.aborted, flow.unwinding) = (aborted, unwinding);
            if let (Some(p), Some(m)) = (&mut self.probe, probe) {
                p.rollback(m);
            }
        }
        failed
    }

    /// Whether local `id` (a `let` or a pending operand) is an owner, or holds one, that may be
    /// released without a `destroy` where its scope ends or an exit or abort leaves it: held on
    /// some path into here (`may_release`), since the release runs on each path that holds it.
    pub(super) fn released_owner(&self, ctx: &Ctx, flow: &Flow, id: usize) -> bool {
        let l = &ctx.locals[id];
        !l.captured
            && matches!(l.kind, LocalKind::Var(_) | LocalKind::Pending)
            && self.may_release(ctx, flow, id)
    }

    /// Whether implicitly dropping a value of type `ty` releases an owner, giving its storage
    /// back through its backing (R-Owner clause 5): an owner, or a holder of one, that needs no
    /// `destroy`, or a clause's answer type `R` under a bound that lets the clause drop it, which
    /// a `with` may make an owner (R-Owner clause 8).
    pub(super) fn releases(&self, ty: &Ty) -> bool {
        self.idx.drop_releases(ty) && !self.must_destroy(ty)
    }

    /// R-Escape's scope-end check, one for every scope (core.md R-Escape clause 10): the value
    /// leaving `ends` (its type, origins and where it is produced) may name no region whose
    /// binder it ends nor reach a node it ends, and no `holders` (the locals that outlive it)
    /// may reach such a node, one diagnostic per store that made it, at the store, naming every
    /// holder; nor may a live local outliving it name an ending region (`outlives_region`). A
    /// holder that is an `&mut` parameter's referent (`out_referents`) is R-Store clause 6's
    /// (decision 3664), unless the parameter holds the node itself. Returns how the value
    /// failed, if it did, and the (holder, node) pairs reported.
    pub(super) fn scope_end_escape(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        ends: &ScopeEnd<'_>,
        value: Option<(&Ty, &BTreeSet<usize>, Span)>,
        holders: impl IntoIterator<Item = usize>,
    ) -> (Option<Left>, Vec<(usize, usize)>) {
        let ScopeEnd { nodes, what, end } = *ends;
        // A region ends with its binder (R-Escape clause 5).
        let regions: Vec<String> = (nodes.iter())
            .filter(|&&id| ctx.is_region_binder(id))
            .filter_map(|&id| ctx.locals[id].region.as_ref().map(|r| r.name().to_string()))
            .collect();
        let ends_note = |x: &str| Note {
            span: end,
            msg: format!("`{x}` ends here"),
            surface: None,
        };
        let mut left = None;
        if let Some((ty, origins, at)) = value {
            let mut named = Vec::new();
            ty.held_regions(&mut named);
            let origins = &(origins | &self.home_gains(ctx, flow, ty));
            // One the value owns goes with it, under a name bound outside this scope.
            let along = |r: &str| {
                let outside = |id| !nodes.contains(&id);
                self.idx.owns_region(ty, r) && ctx.last_region_local(r, outside).is_some()
            };
            if let Some(r) = (named.iter()).find(|r| regions.contains(r) && !along(r)) {
                let msg =
                    format!("a value of type `{ty}` mentions region `{r}`, which ends with {what}");
                let note = Note {
                    span: end,
                    msg: format!("region `{r}` ends here"),
                    surface: None,
                };
                self.err_noted(Rule::Escape, at, msg, vec![note]);
                left = Some(Left::Region);
            } else if let Some(&x) = ctx.through_held(flow, origins).intersection(nodes).next() {
                // It borrows `x` directly (or through elements), so only its type can hold the
                // borrow inside a parameter's values.
                let owned = self.borrow_only_in_param(ty);
                let x = ctx.locals[x].label();
                let msg = format!("the value of {what} borrows `{x}`, which ends with it");
                let notes = vec![ends_note(&x)];
                self.err_owned((Rule::Escape, at), msg, (notes, Blame::new()), owned);
                left = Some(Left::Node);
            }
        }
        let mut held: BTreeMap<(Span, usize), Vec<usize>> = BTreeMap::new();
        let mut stored: BTreeMap<(Span, usize), Vec<usize>> = BTreeMap::new();
        for h in holders {
            // One whose home's binder left with an earlier scope holds what the home gained since.
            let gains = match flow.get(h) {
                true => self.home_gains(ctx, flow, ctx.locals[h].ty()),
                false => BTreeSet::new(),
            };
            // A holder borrowing nothing reaches no ending node.
            if flow.origins(h).is_empty() && gains.is_empty() {
                continue;
            }
            let held_origins = match gains.is_empty() {
                true => Cow::Borrowed(flow.origins(h)),
                false => Cow::Owned(flow.origins(h) | &gains),
            };
            let Some(&x) = ctx
                .through_held(flow, &held_origins)
                .intersection(nodes)
                .next()
            else {
                continue;
            };
            // A generation's store is recorded under the node it renamed, storage reached
            // through an `Element` node under that node.
            let renamed = (ctx.nodes.gens.iter()).find_map(|(&o, &g)| (g == x).then_some(o));
            let lent = || {
                (flow.origins(h).iter())
                    .filter(|&&e| ctx.is_element(e))
                    .find_map(|&e| flow.store_site(h, e))
            };
            let at = (flow.store_site(h, x))
                .or_else(|| renamed.and_then(|o| flow.store_site(h, o)))
                .or_else(lent)
                .unwrap_or(end);
            let into = match ctx.out_referents.get(&h) {
                // A dead path reaches no scope end (R-Escape clause 13), and a guard's code is
                // judged as it runs on an abort that lands in this unit (`guard_lands`): the
                // referents of the others are judged on the paths that leave the unit
                // (`leave_unit`). A parameter holding the node itself is reported below.
                Some(&p) => {
                    let guard = ctx.guard_scope.is_some() && !ctx.guard_lands;
                    if flow.dead || guard || flow.origins(p).contains(&x) {
                        continue;
                    }
                    &mut stored
                }
                None => &mut held,
            };
            into.entry((at, x)).or_default().push(h);
        }
        let mut reported = Vec::new();
        for ((at, x), hs) in held {
            // Holders of one name (runs of one hand-over a loop carries, `Carried`) are named once.
            let mut names: Vec<String> = (hs.iter())
                .map(|&h| format!("`{}`", ctx.locals[h].label()))
                .collect();
            names.dedup();
            let x_name = ctx.locals[x].label();
            let (last, rest) = names.split_last().expect("a store has a holder");
            let msg = if rest.is_empty() {
                format!("{last} holds a borrow of `{x_name}`, which ends with {what}")
            } else {
                format!(
                    "{} and {last} hold a borrow of `{x_name}`, which ends with {what}",
                    rest.join(", ")
                )
            };
            // Holders that hold this borrow only inside values of a type parameter not bound
            // `owned`: the bound is what is missing.
            let owned = (hs.iter())
                .map(|&h| self.node_owned_path(ctx, flow, h, |n| n == x))
                .collect::<Option<Vec<_>>>()
                .and_then(|ps| ps.into_iter().next());
            let notes = vec![ends_note(&x_name)];
            self.err_owned((Rule::Escape, at), msg, (notes, Blame::new()), owned);
            reported.extend(hs.iter().map(|&h| (h, x)));
        }
        // A store through an `&mut` parameter's referent of what ends here (R-Store clause 6).
        for ((at, x), rs) in stored {
            let mut names: Vec<String> = (rs.iter())
                .map(|r| format!("`{}`", ctx.locals[ctx.out_referents[r]].label()))
                .collect();
            names.dedup();
            let x_name = ctx.locals[x].label();
            let msg = format!(
                "what parameter {} points to holds a borrow of `{x_name}`, which ends with {what}",
                names.join(", ")
            );
            let owned = (rs.iter())
                .map(|&r| self.node_owned_path(ctx, flow, r, |n| n == x))
                .collect::<Option<Vec<_>>>()
                .and_then(|ps| ps.into_iter().next());
            let notes = vec![ends_note(&x_name)];
            self.err_owned((Rule::Store, at), msg, (notes, Blame::new()), owned);
            reported.extend(rs.iter().map(|&r| (r, x)));
        }
        self.outlives_region(ctx, flow, &regions, nodes, end);
        (left, reported)
    }

    /// R-Escape at the end of the binders of the regions `ending`: a local that is live after
    /// them (named later, or owed, here or by the frame a closure captured it from: its
    /// destruction touches the region) may not name one in its type. A tracked owner's type
    /// lists what it stores, so this is also where a container outlives what it holds. `inner`
    /// are the scope's own locals.
    pub(super) fn outlives_region(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        ending: &[String],
        inner: &BTreeSet<usize>,
        end: Span,
    ) {
        if flow.dead || ending.is_empty() {
            return;
        }
        for id in ctx.in_scope() {
            let l = &ctx.locals[id];
            if inner.contains(&id) || !flow.get(id) || !(self.owed(l) || self.live_later(ctx, l)) {
                continue;
            }
            let mut regions = Vec::new();
            l.ty().regions(&mut regions);
            if let Some(r) = regions.iter().find(|r| ending.contains(r)) {
                let msg = format!(
                    "`{}: {}` outlives region `{r}`, which ends here",
                    l.label(),
                    l.ty()
                );
                self.err(Rule::Escape, end, msg);
            }
        }
    }

    /// Code that may enter this handler's clauses from `finally` (a use of the own capability,
    /// a resumed or cancelled body): the state they read must still be in `self`.
    pub(super) fn reentry_check(&mut self, ctx: &Ctx, flow: &Flow, what: &str, span: Span) {
        let Some(owned) = &ctx.self_fields else {
            return;
        };
        for f in &ctx.reentry {
            if let Some(fid) = owned.get(f)
                && self.dead(ctx, flow, fid)
            {
                let msg = format!(
                    "{what} may re-enter a clause that reads `self.{f}`, which `finally` has moved out"
                );
                self.err(Rule::Move, span, msg);
            }
        }
    }

    /// Code local `id` (a capability's instance, a called closure) runs here, and what it
    /// writes, `atoms` (returned), changes a variant here (R-ShapeStable clause 5). A closure's
    /// changes and the loans it ends are its body's, run after the call's own checks
    /// (W-ClosureBorrow clause 4); an instance's clauses end loans where it is entered
    /// (`entry_check`). That it races, its writes and the region storage it writes, is the
    /// caller's (`write_beside`, `region_write`; a child's are R-Spawn's at the spawns), as are
    /// the facts it forgets (`forget_call`, `forget_ran`), after a call's entry facts are checked.
    pub(super) fn code_runs(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        id: usize,
    ) -> BTreeSet<usize> {
        let atoms = (self.held_writes(ctx, flow, id, (Grain::Atoms, Writes::All))).named();
        // Writing elements through an `Element` node keeps the storage's shape. A callback
        // parameter changes none of what it is handed beside this code's other operands: its
        // caller's handing check kept that apart from what they borrow.
        if ctx.locals[id].kind.is_node() {
            self.retire_variants(ctx, flow, &atoms);
        }
        atoms
    }
}

/// How a closure `spawn_check` judges runs beside the code that hands it over (R-Spawn).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Runs {
    /// A `held` task: one run, as a child's. A `local` handler never starts it, since only a
    /// `cross` handler's clause writes `task(f)` (R-Held clause 2), so its failures blame what
    /// it captures before the cross-thread dispatch (R-Spawn clause 18).
    Task,
    /// A `portable` callback: its holder may call it on several threads at once.
    Shared,
}

/// What one scope end ends (R-Escape clause 11): `nodes`, with the regions they bind; `what`
/// names the scope in diagnostics, `end` is where it ends.
#[derive(Clone, Copy)]
pub(super) struct ScopeEnd<'a> {
    pub(super) nodes: &'a BTreeSet<usize>,
    pub(super) what: &'a str,
    pub(super) end: Span,
}

/// How the value leaving a scope end failed `scope_end_escape`.
pub(super) enum Left {
    /// Its type names a region the scope ends.
    Region,
    /// It reaches a node the scope ends.
    Node,
}

/// What an implicit release drops (`Checker::release_value`).
pub(super) enum Released {
    /// A local or pending operand, where its scope ends or an exit leaves it.
    Local(usize),
    /// A local or pending operand an abort unwinds, whose dependencies `unwind` checked before
    /// the locals it unwinds end.
    Unwound(usize),
    /// A value no local holds, as the diagnostics name it.
    Value(String),
}

/// What is done with a value whose dependencies are judged (`lost_dep`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum By {
    /// It is used: nothing it borrows may have ended.
    Use,
    /// The exit of a `with` reads its instance, whose ended loans are told elsewhere.
    Exit,
    /// It is released by glue that sees no borrow it holds (R-Loan clause 1): neither an ended
    /// loan nor a shape that has changed is read.
    Release,
}

impl Ctx {
    /// An ended loan (R-Loan) among what `origins` reach, which explains a lost dependency
    /// before any other: the write that ended it is the cause. Of those one write ended at a
    /// re-point (`Loan::repoint`), it is one taken through the others (`&*t` over `t`'s
    /// `&mut b`), which is what the code wrote for the value.
    pub(super) fn lost_loan(&self, flow: &Flow, origins: &BTreeSet<usize>) -> Option<usize> {
        if self.nodes.loan_ends.is_empty() {
            return None;
        }
        let reach = flow.reach(origins);
        let ended = |o: usize| Some((o, self.ended_loan(o)?));
        let (mut at, mut l) = reach.iter().find_map(|&o| ended(o))?;
        let end = |l: usize| {
            (self.nodes.loan_ends.get(&l))
                .and_then(|(_, span, given)| given.as_ref().map(|_| *span))
        };
        if let Some(span) = end(l) {
            for (o, m) in reach.iter().filter_map(|&o| ended(o)) {
                if self.nodes.loans[&m].via.contains(&l) && end(m) == Some(span) {
                    (at, l) = (o, m);
                }
            }
        }
        Some(at)
    }

    /// Whether `u` is a stand-in here: it names no instance a loan or a summary can.
    pub(super) fn is_stand_in(&self, u: usize) -> bool {
        self.nodes.unseen.borrow().contains_key(&u)
    }

    /// Whether this code unit is a function's (or a closure's in one), whose caller sees its
    /// summary, rather than handler code or drop glue, which a perform, a `with` or a
    /// destruction runs knowing only the handler's or the type's facts.
    pub(super) fn has_caller(&self) -> bool {
        self.self_state.is_none() && self.self_ty.is_none()
    }

    /// Whether capability `c` comes from outside this code, so that code this code was handed
    /// may enter it: its clauses are not known here (a capability parameter, a Δ_inst
    /// capability), and it is not the instance whose `finally` this is.
    pub(super) fn outside(&self, c: &CapInfo) -> bool {
        c.results.is_none() && self.own_cap != Some(c.uid)
    }

    /// Whether callback `g` is a clause parameter: in a clause, the closure behind a callback
    /// is the perform site's, which the clause cannot see, and that site cannot see the clause
    /// (R-Envelope clause 11), so no caller is left to check what the closure enters.
    pub(super) fn clause_param(&self, g: &str) -> bool {
        self.clause.is_some() && self.callbacks.contains_key(g)
    }

    /// The state nodes, in scope, of the instances `uids`.
    pub(super) fn states_of(&self, uids: &BTreeMap<usize, Fact>) -> BTreeSet<usize> {
        (self.scope_caps())
            .filter(|(_, c)| uids.contains_key(&c.uid))
            .filter_map(|(_, c)| c.state)
            .collect()
    }

    /// Whether the own instance's clauses write `self`'s storage: the handler declares a `mut`
    /// field (R-SharedState, R-ShapeStable clause 5).
    fn own_writes_self(&self) -> bool {
        (self.clause.as_ref()).is_some_and(|cl| cl.fields.iter().any(|f| f.mutable))
    }

    /// The capabilities in scope whose instance node is `id` and whose token may not move to
    /// another thread (R-ShareCap).
    fn unportable_instances(&self, id: usize) -> impl Iterator<Item = &CapInfo> {
        (self.scoped_caps().map(|(_, c)| c))
            .filter(move |c| c.node == Some(id) && !c.sig.portable_token())
    }

    /// The capabilities in scope whose instance has state node `id` and a state that may not
    /// be read on another thread (R-ShareCap).
    fn unportable_states(&self, id: usize) -> impl Iterator<Item = &CapInfo> {
        (self.scoped_caps().map(|(_, c)| c))
            .filter(move |c| c.state == Some(id) && !c.sig.state_portable())
    }

    /// How diagnostics name storage `id` that may not move to another thread; an instance with
    /// why its token may not (`token_why`).
    pub(super) fn non_portable_storage(&self, id: usize) -> String {
        let l = &self.locals[id];
        match l.kind {
            LocalKind::State => format!("the non-portable state of `{}`", l.name),
            LocalKind::SelfState => "the handler's non-portable state `self`".to_string(),
            LocalKind::Instance => {
                let why = (self.unportable_instances(id).next())
                    .map_or_else(|| "R-ShareCap".to_string(), |c| self.token_why(c));
                format!(
                    "the handler instance `{}`, whose clauses it enters and whose token is not portable ({why})",
                    l.name
                )
            }
            LocalKind::Var(_)
            | LocalKind::Referent
            | LocalKind::SelfField { .. }
            | LocalKind::Pending
            | LocalKind::Holder
            | LocalKind::Frame
            | LocalKind::Generation
            | LocalKind::Variant
            | LocalKind::Replaced
            | LocalKind::Element
            | LocalKind::Shared
            | LocalKind::Loan
            | LocalKind::Home
            | LocalKind::Lent
            | LocalKind::Child => format!("non-portable `{}: {}`", l.label(), l.ty()),
        }
    }

    /// What the clauses of the backings of a value holding `origins` (R-Owner clause 5) write:
    /// what entering the owner's `alloc` token runs (`CapInfo::puts`, written where its node
    /// runs, `held_puts`).
    pub(super) fn backing_puts(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<Storage> {
        (self.backings(flow, origins).iter())
            .flat_map(|b| b.puts.iter().cloned())
            .collect()
    }

    /// What a use through `role` of the owner a value holding `origins` is, holds or borrows
    /// runs of its backings' clauses (R-Owner clause 5): an owner frees nothing one by one
    /// (§4), so its `free` runs no backing. A token handed on (`region_cap`) carries these as
    /// its `puts`; a use where the owner is named writes them too (`owner_puts`).
    pub(super) fn use_backing_puts(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        role: Role,
    ) -> BTreeSet<Storage> {
        if role != Role::Alloc {
            return BTreeSet::new();
        }
        self.backing_puts(flow, origins)
    }

    /// What a use through `role` of the owner of `region` that a value holding `origins` is,
    /// holds or borrows writes, where the owner is named (R-Owner clause 5, R-Spawn clause 12):
    /// its own state (`owner_state_write`) and its backings' clauses' writes
    /// (`use_backing_puts`). A token handed on carries the owner's state in its signature
    /// instead, as a handler whose clauses write its state does (R-SharedState): the token
    /// stays on one thread.
    pub(super) fn owner_puts(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        role: Role,
        region: &str,
    ) -> BTreeSet<Storage> {
        let mut puts = self.use_backing_puts(flow, origins, role);
        puts.extend(role.owner_state_write(region));
        puts
    }

    /// The tokens a use of the owners a value holding `origins` is, holds or borrows uses
    /// (`stale_use`; R-Owner clause 8): every capability whose instance or state it reaches,
    /// its backings in view among them, since running a capability's clauses (an op result's
    /// owner, made over its Δ_inst) runs the backings inside it.
    pub(super) fn owner_tokens(&self, flow: &Flow, origins: &BTreeSet<usize>) -> Vec<usize> {
        let reached = flow.reach(origins);
        (self.scope_caps())
            .filter(|(_, c)| {
                [c.node, c.state]
                    .iter()
                    .flatten()
                    .any(|n| reached.contains(n))
            })
            .map(|(_, c)| c.uid)
            .collect()
    }

    /// The parameters, by index, whose referent pseudo-locals (`referents[i]`) a value live at
    /// a migration point of this body reached, with those points' facts: the summary's
    /// `holds_params`, the referents' `Marks::held`.
    pub(super) fn held_params(&self, referents: &[Range<usize>]) -> BTreeMap<usize, Fact> {
        (referents.iter().enumerate())
            .filter_map(|(i, r)| Some((i, self.marks_of(r.clone()).held?)))
            .collect()
    }

    /// The parameters, by index, whose referent pseudo-locals (`referents[i]`) an owner whose
    /// backings this body enters reaches: the summary's `enters_backings`, the referents'
    /// `Marks::backed`.
    pub(super) fn backed_params(&self, referents: &[Range<usize>]) -> BTreeSet<usize> {
        (referents.iter().enumerate())
            .filter(|(_, r)| self.marks_of((*r).clone()).backed)
            .map(|(i, _)| i)
            .collect()
    }

    /// Why token `c`'s handler instance may not move to another thread (`CapSig::unportable_why`),
    /// naming the token in scope it is given that may not, if one is.
    pub(super) fn token_why(&self, c: &CapInfo) -> String {
        let given = (self.scope_caps())
            .find(|(_, g)| {
                g.uid != c.uid && c.reach.contains_key(&g.uid) && !g.sig.portable_token()
            })
            .map(|(n, g)| {
                let of = (g.handler.as_deref()).map_or(String::new(), |h| format!(" of `{h}`"));
                format!("`{n}`, a non-portable `{}` token{of}", g.sig.key())
            });
        c.sig.unportable_why(given)
    }

    /// Whether `c` is a region owner's `alloc` or `free` (R-ShareCap clause 2): a frame chunk
    /// it serves goes back by its `free`, which is portable (R-FrameAlloc).
    pub(super) fn owner_token(&self, c: &CapInfo) -> bool {
        c.node
            .is_some_and(|n| matches!(self.locals[n].ty(), Ty::Owner(..)))
    }
}
