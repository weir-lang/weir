//! Entry and exit (R-Loan clause 11, R-Store clause 6; docs/research/entry-kernel.md): the
//! storage a code unit receives, as stand-in nodes shaped by its type, and the capabilities it
//! is given; and what it may leave in that storage.
//! Every unit kind enters through `receive` (or `receive_self` for `*self`) and `bind_cap`, and
//! leaves through `leave_unit`; only where the received storage lives (`Home`) and which unit
//! leaves (`Leave`) differ.

use super::*;

/// Where the storage a unit receives lives: what its stand-ins depend on, whether they are live
/// at entry, and the scope level they stand at.
#[derive(Clone, Copy, Debug)]
pub(super) enum Home {
    /// The caller's storage (a function's, closure's or `dyn` literal's parameter): outside the
    /// unit, live for all of it, dependent on nothing the unit sees.
    Caller,
    /// The perform site's frame (a clause's parameter): every stand-in depends on it, and is
    /// live only while it is (R-HandOut clause 1: a `raise` clause runs after it unwound).
    Frame { node: usize, live: bool },
    /// `*self`, what the fields of the handler's state or the struct being destroyed borrow
    /// (`Ctx::self_deps`), which outlives the clause, `finally` or glue.
    SelfDeps,
}

/// What `receive` built for one received value: its stand-ins, in order and contiguous, and
/// those below the first (`behind`).
#[derive(Debug, Default)]
pub(super) struct Received {
    pub(super) nodes: std::ops::Range<usize>,
    pub(super) behind: Vec<usize>,
}

/// Which unit leaves (`leave_unit`): what names it in a report, what its storage outlives, and
/// where what it left is reported.
#[derive(Clone, Copy, Debug)]
pub(super) enum Leave<'a> {
    /// Function `name`: reported at the parameter's declaration.
    Fn(&'a str),
    /// The clause of op `op`, of any kind: reported at the parameter's declaration.
    Clause(&'a str),
    /// A closure or `dyn` literal. What it stores outside it is W-ClosureBorrow's (clause 5:
    /// one that stores is called only by name), so its exit judges only the loans its own
    /// writes ended, returned for where the literal is handed on (`Left::handed`): a call by
    /// name reruns the body on the caller's own loans (W-ClosureBorrow clause 4).
    Closure,
}

/// What `leave_unit` found: per value judged, what its storage reaches on each exit, and for a
/// closure or `dyn` literal the loan report owed where it is handed on.
pub(super) struct Left {
    pub(super) reached: Vec<(usize, Vec<BTreeSet<usize>>)>,
    pub(super) handed: Option<Rc<EndedAtExit>>,
}

impl Checker<'_> {
    /// R-Loan for `e`, once per loan (`report_ended_at_exit`).
    pub(super) fn report_ended(&mut self, e: &EndedAtExit) {
        self.report_ended_at_exit(e.key, e.span, (e.msg.clone(), e.notes.clone()));
    }

    /// Value `id`, of type `ty`, received from `home` (statement E): one stand-in for what its
    /// borrows point to (the referent: one node whatever its borrow positions, as a declared
    /// origin names it), and below it one per type of borrow position the pointed-to storage
    /// holds, at every depth, held by each stand-in whose storage holds such a position
    /// (`receive_below`). A `portable` callback from the caller holds nothing: its captures
    /// were checked at the call site.
    pub(super) fn receive(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, ty): (usize, &Ty),
        home: Home,
    ) -> Received {
        self.receive_homes(ctx, flow, id, ty);
        let start = ctx.locals.len();
        let mut out = Received::default();
        let portable = matches!(ty, Ty::Fn(f) if f.portable);
        let root = match home {
            Home::Caller => !portable,
            Home::Frame { .. } | Home::SelfDeps => true,
        };
        if root && self.carries_borrow(ty) {
            let referent = self.receiving(ctx, flow, (id, 1), ty.clone(), home);
            flow.add_origins(&ctx.locals, id, [referent]);
            self.receive_below(
                ctx,
                flow,
                (id, referent),
                std::slice::from_ref(ty),
                home,
                &mut out,
            );
        }
        out.nodes = start..ctx.locals.len();
        out
    }

    /// The homes received value `id` owns end with it (R-Escape clause 15): it binds its own
    /// (`bind_home`), and one only a value inside it owns gets a node that ends where `id` does
    /// or where a write may empty it (`LocalKind::Home`).
    fn receive_homes(&mut self, ctx: &mut Ctx, flow: &mut Flow, id: usize, ty: &Ty) {
        if matches!(ty, Ty::Borrow(..)) {
            return;
        }
        self.bind_home(ctx, id);
        let mut named = Vec::new();
        ty.held_regions(&mut named);
        for r in named {
            if r != HOME && ctx.region_binder(&r).is_none() && self.idx.owns_region(ty, &r) {
                let mut held = self.shape_of(ctx, [id], false);
                held.insert(id);
                let l = &ctx.locals[id];
                let mut home = LocalInfo::node(l.name.clone(), LocalKind::Home, l.level);
                home.region = Some(RegionId::named(&r));
                let node = ctx.locals.len();
                ctx.locals.push(home);
                flow.set(node, true);
                flow.set_origins(&ctx.locals, node, held);
            }
        }
    }

    /// The fields of `self` (`fields`), received in `*self`, the node `Ctx::self_deps` that
    /// stands for what they borrow: below it, a stand-in per borrow position as for a
    /// parameter's referent (`receive_below`). A non-`copy` field `finally` or glue owns holds
    /// what it borrows, `*self` (`own_self_fields`).
    pub(super) fn receive_self(&mut self, ctx: &mut Ctx, flow: &mut Flow, fields: &[Param]) {
        let (Some(s), Some(d)) = (ctx.self_state, ctx.self_deps) else {
            unreachable!("`self`'s state and `*self` are declared before its fields are received")
        };
        let tys: Vec<Ty> = (fields.iter())
            .map(|p| p.ty.clone())
            .filter(|t| self.carries_borrow(t))
            .collect();
        if tys.is_empty() {
            return;
        }
        // A struct being destroyed holds what its fields borrow, as a by-value parameter holds
        // its referent, so a borrow of its field freezes what an `&mut` held there points to;
        // a handler's state and what its fields borrow are apart (decision 1460).
        if ctx.self_ty.is_some() {
            flow.add_origins(&ctx.locals, s, [d]);
        }
        let mut out = Received::default();
        let start = ctx.locals.len();
        self.receive_below(ctx, flow, (d, d), &tys, Home::SelfDeps, &mut out);
        ctx.self_stands = start..ctx.locals.len();
    }

    /// Below stand-in `top` of what value `id` received, standing for the storage the borrows
    /// among `held` (the received types) point to: a stand-in per borrow position that storage
    /// holds (`borrow_positions`), at every depth, held by the one above it, down to storage
    /// that holds no borrow. Positions of one type share one stand-in (`Index::once`): a
    /// recursive type's storage is one node, and so is the storage two positions of one type
    /// point to, wherever they are. So the walk makes at most one stand-in per type of borrow
    /// position the received types reach and reads each one's positions once: finitely many,
    /// as W-Type clause 13 keeps a program's instances, or its declarations' while an
    /// expansive cycle is reported (decision 7266). A walk making one per way down was
    /// exponential in the depth a type nests to (`N<N<…>>` holding `&N<T>`). A type
    /// parameter's value, a closure's captures and a continuation's frame are opaque.
    fn receive_below(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, top): (usize, usize),
        held: &[Ty],
        home: Home,
        out: &mut Received,
    ) {
        let mut first = Vec::new();
        for t in held {
            self.borrow_positions(t, &mut first);
        }
        // Each position type's stand-in.
        let mut made: FxMap<Ty, usize> = FxMap::default();
        for b in &first {
            made.entry(self.idx.once(b)).or_insert(top);
        }
        self.receive_under(ctx, flow, (id, top, 2), &first, home, &mut made, out);
    }

    /// `receive_below`'s walk: the positions the storage behind `held`, which stand-in `holder`
    /// at depth `k - 1` stands for, holds; `made` each position type's stand-in.
    #[allow(clippy::too_many_arguments)]
    fn receive_under(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, holder, k): (usize, usize, usize),
        held: &[Ty],
        home: Home,
        made: &mut FxMap<Ty, usize>,
        out: &mut Received,
    ) {
        let mut below: Vec<Ty> = Vec::new();
        for b in held {
            if let Ty::Borrow(_, pointee, _) = b {
                self.borrow_positions(pointee, &mut below);
            }
        }
        for (i, c) in below.iter().enumerate() {
            if below[..i].contains(c) {
                continue;
            }
            let key = self.idx.once(c);
            if let Some(&n) = made.get(&key) {
                flow.add_origins(&ctx.locals, holder, [n]);
                continue;
            }
            let n = self.receiving(ctx, flow, (id, k), c.clone(), home);
            out.behind.push(n);
            flow.add_origins(&ctx.locals, holder, [n]);
            made.insert(key, n);
            self.receive_under(
                ctx,
                flow,
                (id, n, k + 1),
                std::slice::from_ref(c),
                home,
                made,
                out,
            );
        }
    }

    /// Whether `x` stands for what the received values borrow shared, whose shapes that borrow
    /// freezes: no write of this unit changes one.
    pub(super) fn frozen_stand_in(&self, ctx: &Ctx, x: usize) -> bool {
        let l = &ctx.locals[x];
        l.kind == LocalKind::Referent
            && !l.whole
            && matches!(l.ty(), Ty::Borrow(Mutability::Shared, t, _) if self.idx.freezes(t))
    }

    /// Whether frozen stand-in `x` holds no shape itself, and only values of type parameters may
    /// lead on from it to one: the callers see what those borrow.
    pub(super) fn hides_only(&self, ctx: &Ctx, x: usize) -> bool {
        let Ty::Borrow(_, there, _) = ctx.locals[x].ty() else {
            return false;
        };
        ctx.clause.is_none()
            && self.frozen_stand_in(ctx, x)
            && !self.idx.holds_variant(there)
            && !self.borrows_concretely(there)
    }

    /// The type parameter stand-in `x` stands for, if it is one: a parameter's referent whose
    /// type (through the borrow, for `*self` of `self: &mut Tree<T>`) holds no borrow position
    /// of its own (`*c` of `c: Tree<T>`), so whatever borrow it holds is inside a value of a
    /// type parameter of that type whose bound does not say `owned`; that parameter's name and
    /// declaration. Read off the stand-in the entry built, never by checking again under
    /// another bound (docs/process.md §3).
    pub(super) fn param_stand_in(&self, ctx: &Ctx, x: usize) -> Option<(String, Span)> {
        let l = &ctx.locals[x];
        if l.kind != LocalKind::Referent {
            return None;
        }
        let ty = match l.ty() {
            Ty::Borrow(_, pointee, _) => &**pointee,
            t => t,
        };
        self.borrow_only_in_param(ty)
    }

    /// The field of `ty` (through a borrow, a pointee's) whose boxed closures are the only place
    /// a value of it holds a borrow: every borrow position it holds is a `dyn` box marked `&`,
    /// which may capture `&` copies (R-Dyn clause 3), and no type parameter of it may stand for
    /// a borrow.
    /// `Sheet.fs` for a struct, else `a boxed closure`. For a diagnostic only: what the
    /// position reaches is `borrow_positions`'s and the stores' own.
    pub(super) fn dyn_holder(&self, ty: &Ty) -> Option<String> {
        let ty = match ty {
            Ty::Borrow(_, pointee, _) => &**pointee,
            t => t,
        };
        let positions = |t: &Ty| {
            let mut out = Vec::new();
            self.borrow_positions(t, &mut out);
            out
        };
        let all = positions(ty);
        let mut params = Vec::new();
        tywalk::ty_params(ty, &mut params);
        let opaque = (params.iter())
            .any(|p| tp_lookup(self.scope.tparams.tps(), p).is_none_or(|tp| !tp.bound.owned));
        if all.is_empty() || opaque || !all.iter().all(|p| matches!(p, Ty::Dyn(..))) {
            return None;
        }
        let field = match ty {
            Ty::Named(n, home, args) => (self.idx.struct_decl(n)).and_then(|s| {
                (s.fields.iter())
                    .find(|f| {
                        (self.idx.field_ty_at(n, home.as_deref(), args, &f.name))
                            .is_some_and(|t| !positions(&t).is_empty())
                    })
                    .map(|f| format!("`{}.{}`", n.as_str(), f.name))
            }),
            _ => None,
        };
        Some(field.unwrap_or_else(|| "a boxed closure".to_string()))
    }

    /// The stand-in at depth `k` of what value `id` received from `home`, typed `ty` as a
    /// parameter's referent is, by the borrow pointing at it; a caller's is declared where the
    /// parameter is, as the model's `receiving` has it (decision 7342).
    fn receiving(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, k): (usize, usize),
        ty: Ty,
        home: Home,
    ) -> usize {
        let n = ctx.locals.len();
        let name = format!("{}{}", "*".repeat(k - 1), ctx.locals[id].name);
        let kind = LocalKind::Referent;
        match home {
            Home::Caller => {
                let mut l = LocalInfo::node(name, kind, ctx.level).with_ty(ty);
                l.decl = ctx.locals[id].decl;
                ctx.locals.push(l);
                flow.set(n, true);
            }
            Home::Frame { node, live } => {
                ctx.declare_node(flow, kind, &name, OUTER, live, BTreeSet::from([node]));
                ctx.locals[n].set_ty(ty);
            }
            Home::SelfDeps => {
                ctx.declare_node(flow, kind, &name, OUTER, true, BTreeSet::new());
                ctx.locals[n].set_ty(ty);
            }
        }
        n
    }

    /// Capability `name` of signature `sig`, received by the unit: an instance with a state,
    /// like a `with`'s, so an op result may borrow the state and a region owner built over it
    /// holds the instance,
    /// and the state lends what its ops' results lend (`LocalInfo::lent`, R-BoundSupply clause
    /// 4; decision 7020). In handler code (`of_self`, the `*self` node) both depend on it: Δ_inst
    /// outlives the clause through `self`. Returns the (instance, state) nodes.
    pub(super) fn bind_cap(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (name, sig): (&str, &CapSig),
        of_self: Option<usize>,
    ) -> (usize, usize) {
        let (deps, state) = match of_self {
            None => (BTreeSet::new(), None),
            Some(d) => (BTreeSet::from([d]), Some(BTreeSet::from([d]))),
        };
        let n = ctx.declare_node(flow, LocalKind::Instance, name, OUTER, true, deps);
        let st = state.unwrap_or_else(|| BTreeSet::from([n]));
        let s = ctx.declare_node(flow, LocalKind::State, name, OUTER, true, st);
        ctx.locals[s].lent = self.op_results(sig);
        (n, s)
    }

    /// R-Store clause 6 and R-Loan (*Exclusivity*) where `unit` leaves through `exits`, each
    /// with the A edges that lead there: the one exit of every unit kind, as `receive` is the one
    /// entry. Each value it received through which it may write (`received`: the value, what
    /// `receive` built for it, where it is declared) points into storage that outlives the
    /// unit, its referent and every stand-in below it (`own`): what that storage reaches,
    /// whatever the value points to now, may borrow only storage that outlives the unit too
    /// (`left_behind`, with the perform site's frame a clause's referent lies in), hold no loan
    /// a write here ended, and no loan of `own` itself the body took.
    pub(super) fn leave_unit(
        &mut self,
        ctx: &Ctx,
        exits: &[(&Flow, Fact)],
        unit: Leave<'_>,
        received: &[(usize, &Received, Span)],
    ) -> Left {
        let (who, outlives) = match unit {
            Leave::Fn(name) => (format!("`{name}`"), "the call"),
            Leave::Clause(op) => (format!("clause `{op}`"), "the clause"),
            Leave::Closure => ("the closure".to_string(), "the call"),
        };
        let mut out = Left {
            reached: Vec::with_capacity(received.len()),
            handed: None,
        };
        for &(id, r, span) in received {
            if !self.local_has_mut_borrow(&ctx.locals[id]) {
                continue;
            }
            let own: BTreeSet<usize> = r.nodes.clone().collect();
            let found = ctx.left_in(exits, id, &own);
            let p = ctx.locals[id].label();
            let what = format!("what {who} stores through parameter `{p}`");
            // The parameter inside whose values alone what `p` points to reaches `o`, on the
            // first exit it reaches `o` on.
            let path = |o: usize| {
                let (st, _) = exits.iter().find(|(st, _)| st.reach(&own).contains(&o))?;
                self.owned_path(ctx, st, (&Ty::Unit, &own), |n| n == o)
            };
            let (ended_in, stored_in) = (
                found.ended.and_then(path),
                found.stored.as_ref().and_then(|s| path(s.0)),
            );
            match (unit, found.ended) {
                (_, None) => {}
                (Leave::Fn(_) | Leave::Clause(_), Some(o)) => {
                    self.report_ended_loan(ctx, (&what, None), o, span, ended_in);
                }
                (Leave::Closure, Some(o)) => {
                    out.handed = out.handed.or_else(|| {
                        let l = ctx.ended_loan(o)?;
                        let (msg, notes) = ctx.ended_loan_report((&what, None), l);
                        let key = ctx.loan_key(l);
                        Some(Rc::new(EndedAtExit {
                            span,
                            msg,
                            notes,
                            key,
                        }))
                    });
                }
            }
            if let Leave::Fn(_) | Leave::Clause(_) = unit {
                if found.looped {
                    let owned = (r.nodes.clone()).find_map(|n| self.param_stand_in(ctx, n));
                    let msg = format!(
                        "{who} may leave a borrow of what parameter `{p}` points to stored in it: a later `&mut` of that place outside it could not end the loan"
                    );
                    self.err_owned((Rule::Loan, span), msg, (Vec::new(), Blame::new()), owned);
                }
                let mut all: BTreeSet<usize> = found.reached.iter().flatten().copied().collect();
                // The loans the referent held already freeze what it borrows shared (R-ShapeStable
                // clause 6). The frame of a clause stands for no more than those it reaches.
                let others = (all.iter())
                    .any(|n| ctx.locals[*n].kind == LocalKind::Referent && !r.nodes.contains(n));
                all.retain(|&x| {
                    !(ctx.variant_of(x)).is_some_and(|s| {
                        r.behind.contains(&s) && self.frozen_stand_in(ctx, s)
                            || ctx.locals[s].kind == LocalKind::Frame && !others
                    })
                });
                let leaving = (ctx.locals[id].ty(), Leaving::Referent);
                self.shape_exit(ctx, leaving, &all, &what, span);
                if let Some((o, site, why)) = found.stored {
                    let x = ctx.locals[o].label();
                    let mut msg = format!(
                        "{who} may store a borrow of `{x}` through parameter `{p}`, into storage that outlives {outlives}"
                    );
                    if let Some(f) = self.dyn_holder(ctx.locals[id].ty()) {
                        msg = format!(
                            "{msg}: what `{p}` points to holds a borrow only in {f}, whose boxed closures' type is marked `+ &` and so may capture `&` copies, so a borrow of `{x}` may be left there; drop the `+ &` if they capture no borrow, declare `{x}` where it outlives what `{p}` points to (a parameter, or a local of the caller), or hand on its contents by value"
                        );
                    }
                    let at = site.unwrap_or(span);
                    self.err_owned((Rule::Store, at), msg, (Vec::new(), vec![why]), stored_in);
                }
            }
            out.reached.push((id, found.reached));
        }
        if let Leave::Fn(_) | Leave::Clause(_) = unit {
            self.leave_caps(ctx, exits, &who);
        }
        out
    }

    /// R-Store clause 6 and R-Loan at the exits of a function or clause (`who`) for the state
    /// of each capability it was handed that has holder positions (a capability parameter's, a
    /// Δ_inst one's; `Ctx::seam_position`): storage outside the unit, keeping what was stored
    /// there to every exit, so it may hold no loan a write in the unit ended, no loan of
    /// itself, and no borrow into an enum payload (R-ShapeStable clause 6). What it may borrow
    /// is judged where a store lands (`gain_origins`), as for handler storage. Each is
    /// reported where the borrow was stored.
    fn leave_caps(&mut self, ctx: &Ctx, exits: &[(&Flow, Fact)], who: &str) {
        let caps: Vec<(String, CapInfo)> = (ctx.scoped_caps())
            .filter(|(_, c)| c.state.is_some_and(|s| ctx.seam_position(s)))
            .map(|(n, c)| (n.to_string(), c.clone()))
            .collect();
        for (name, c) in caps {
            let Some(s) = c.state else { continue };
            let Some(handed) = self.op_handouts(&c).into_iter().next().map(|(_, t)| t) else {
                continue;
            };
            let own = BTreeSet::from([s]);
            let found = ctx.left_in(exits, s, &own);
            // Where `o` was stored there, else (a generation a later write renamed) where the
            // first store into it was made.
            let site = |o: usize| {
                (exits.iter()).find_map(|(st, _)| {
                    (st.store_site(s, o)).or_else(|| {
                        st.stores
                            .range((s, 0)..(s + 1, 0))
                            .next()
                            .map(|(_, &at)| at)
                    })
                })
            };
            let what = format!("what {who} stores where capability `{name}` lends");
            if let Some(o) = found.ended
                && let Some(at) = site(o)
            {
                self.report_ended_loan(ctx, (&what, None), o, at, None);
            }
            let all: BTreeSet<usize> = found.reached.iter().flatten().copied().collect();
            let of_itself =
                |o: &usize| (ctx.nodes.loans.get(o)).is_some_and(|l| l.base.contains(&s));
            if found.looped
                && let Some(at) = (all.iter().copied()).filter(of_itself).find_map(site)
            {
                let msg = format!(
                    "{who} may leave a borrow of what capability `{name}` lends stored there: a later use of it outside could not end the loan"
                );
                self.err(Rule::Loan, at, msg);
            }
            if let Some(at) = (all.iter().copied())
                .find(|&x| ctx.shape_node(x))
                .and_then(site)
            {
                self.shape_exit(ctx, (&handed, Leaving::Value), &all, &what, at);
            }
        }
    }

    /// R-Store clause 6 for what handler code or drop glue (`who`) leaves behind its fields
    /// (`fields`), which outlives it as an `&mut` parameter's referent does a function:
    /// `*self` (`Ctx::self_deps`) stands for all of it. Where a field reaches storage written
    /// through a shared borrow only (`has_mut_borrow` but not `exclusive_mut`: a `Mutex`
    /// payload behind an `&`, which R-Store clause 2 does not judge where the store lands),
    /// what `*self` reaches on each exit borrows no enum payload, as `leave_unit` judges a
    /// parameter: the `with`'s caller, or the destroy's, cannot see a borrow of its own storage
    /// stored there, as a caller cannot see one a callee leaves (R-Store clause 4).
    /// The fields share `*self`, so the report names those whose referent's type holds, as a
    /// type argument at any depth, the type of the elements whose borrow is stored (an
    /// `Element` node among what `*self` reaches), else every field that could carry it; the
    /// `owned` hint is offered only when each named field holds a borrow only inside a type
    /// parameter, and the report is where the store lands, else at the first named field that
    /// holds one elsewhere. Answers whether it reported.
    pub(super) fn leave_self(
        &mut self,
        ctx: &Ctx,
        exits: &[(&Flow, Fact)],
        who: &str,
        fields: &[Param],
    ) -> bool {
        let Some(d) = ctx.self_deps else {
            return false;
        };
        let shared_writes = |f: &&Param| self.has_mut_borrow(&f.ty) && !self.exclusive_mut(&f.ty);
        let through: Vec<&Param> = fields.iter().filter(shared_writes).collect();
        if through.is_empty() {
            return false;
        }
        let own = BTreeSet::from([d]);
        let all: BTreeSet<usize> = (exits.iter()).flat_map(|(st, _)| st.reach(&own)).collect();
        let Some(&x) = all.iter().find(|&&x| ctx.shape_node(x)) else {
            return false;
        };
        let elems: Vec<&Ty> = (all.iter())
            .filter(|&&o| ctx.locals[o].kind == LocalKind::Element)
            .map(|&o| ctx.locals[o].ty())
            .collect();
        let holds = |f: &&Param| elems.iter().any(|e| holds_type(&f.ty, e));
        let sources: Vec<&Param> = through.iter().copied().filter(holds).collect();
        let named = if sources.is_empty() { through } else { sources };
        let site = (exits.iter())
            .find_map(|(st, _)| (st.reach(&own).iter()).find_map(|&n| st.store_site(n, x)));
        let pointee = |t: &Ty| match t {
            Ty::Borrow(_, p, _) => (**p).clone(),
            t => t.clone(),
        };
        // The field the report is made for: one holding a borrow outside a type parameter, if
        // any, so `shape_exit` offers `owned` only where it would clear the error.
        let f = (named.iter())
            .find(|f| self.borrow_only_in_param(&pointee(&f.ty)).is_none())
            .unwrap_or(&named[0]);
        let names: Vec<String> = named.iter().map(|f| format!("`{}`", f.name)).collect();
        let what = match names.as_slice() {
            [one] => format!("what {who} stores behind field {one}"),
            more => format!("what {who} stores behind its fields {}", more.join(", ")),
        };
        let at = site.unwrap_or(f.span);
        self.shape_exit(ctx, (&f.ty, Leaving::Referent), &all, &what, at);
        true
    }
}

impl Checker<'_> {
    /// Where an `unsafe` block, whose stores no origin follows, may leave by the types alone a
    /// borrow of what a value of `from` lends in storage that one of `into` leads to through an
    /// `&mut`: the places of the two, which are one value only where its parts may hold each
    /// other's borrows (`borrows_beside`). A borrow that only a type parameter's value may hold
    /// this code sees no storage for.
    pub(super) fn unseen_landing(
        &self,
        into: &[&Ty],
        from: &[&Ty],
        admits: impl Fn((usize, usize)) -> bool,
    ) -> Option<(usize, usize)> {
        let pairs = (0..into.len()).flat_map(|i| (0..from.len()).map(move |j| (i, j)));
        pairs.filter(|&p| admits(p)).find(|&(i, j)| {
            let storage = match into[i] {
                Ty::Borrow(Mutability::Mut, t, _) => &**t,
                t => t,
            };
            (!std::ptr::eq(into[i], from[j]) || self.idx.borrows_beside(into[i]))
                && self.has_mut_borrow(into[i])
                && self.concrete_borrow(storage)
                && !self.idx.borrows_unlike(from[j], storage)
                && self.idx.may_borrow_of(storage, from[j])
        })
    }
}

/// Whether `ty` is `e`, or holds it as a type argument at any depth (`Buf<W>` holds `W`),
/// regions aside.
fn holds_type(ty: &Ty, e: &Ty) -> bool {
    Ty::same_up_to_regions(std::slice::from_ref(ty), std::slice::from_ref(e))
        || ty.args().any(|(_, a)| holds_type(a, e))
}

/// What `left_in` finds of one received value: what its storage reaches on each exit, the
/// first node it may not borrow (with where it was stored and the edges to that exit), the
/// first ended loan it holds, and whether it holds a loan of itself.
#[derive(Default)]
struct Found {
    reached: Vec<BTreeSet<usize>>,
    stored: Option<(usize, Option<Span>, Fact)>,
    ended: Option<usize>,
    looped: bool,
}

impl Ctx {
    /// Whether this unit stores in `own`, the storage value `x` it received brings, a borrow of
    /// more of it (R-Store clause 18): one stand-in may be both (`receive_below`), and one the
    /// body only reads gains nothing. An `unsafe` block may store what no origin follows.
    pub(super) fn stores_within(
        &self,
        exits: &[(&Flow, Fact)],
        x: usize,
        own: &BTreeSet<usize>,
    ) -> bool {
        if self.unsafe_code.is_some() {
            return true;
        }
        let mine = |n: &usize| *n == x || own.contains(n);
        let of = |fl: &Flow, o: usize| {
            let lent = self.nodes.loans.get(&o).map(|l| &l.base);
            fl.reach(&BTreeSet::from([o])).iter().any(mine)
                || lent.is_some_and(|b| b.iter().any(mine))
        };
        (exits.iter()).any(|(fl, _)| {
            (own.iter())
                .any(|&h| (fl.stores.range((h, 0)..=(h, usize::MAX))).any(|(&(_, o), _)| of(fl, o)))
        })
    }

    /// `stores_within` for what this handler code's fields borrow.
    pub(super) fn stores_within_self(&self, exits: &[(&Flow, Fact)]) -> bool {
        let (Some(s), Some(d)) = (self.self_state, self.self_deps) else {
            return false;
        };
        self.stores_within(exits, s, &self.self_stands.clone().chain([d]).collect())
    }

    /// `leave_unit`'s findings for value `id`, whose storage outliving the unit is `own`.
    fn left_in(&self, exits: &[(&Flow, Fact)], id: usize, own: &BTreeSet<usize>) -> Found {
        let mut found = Found::default();
        // A pair a block end reported, held by the parameter or by one of its referents
        // (`leave_block`), is not reported again.
        let reported = |o: usize| {
            (self.escaped.iter())
                .any(|&(h, n)| n == o && (h == id || self.out_referents.get(&h) == Some(&id)))
        };
        for (st, why) in exits {
            // The referents, not `id`'s current origins: a reassignment of `id` leaves them as
            // they were, still the caller's.
            let r = st.reach(own);
            let frame = OpResult {
                frame: true,
                ..OpResult::default()
            };
            let unreported = (r.iter().copied()).filter(|&o| !reported(o));
            found.stored = found.stored.or_else(|| {
                (self.left_behind(st, unreported, frame)).map(|o| {
                    let site = own.iter().find_map(|&n| st.store_site(n, o));
                    (o, site, why.clone())
                })
            });
            // A borrow whose loan ended here would be read where the storage is, after the write.
            found.ended = found
                .ended
                .or_else(|| (r.iter().copied()).find(|&o| self.ended_loan(o).is_some()));
            // A loan of the referent left in it, or in what it borrows (`**p`): the code outside
            // cannot see the loan. One left in another parameter's referent it sees there, where
            // that argument's own write-back puts its own loan.
            found.looped |= (own.iter()).any(|&n| {
                (st.origins(n).iter())
                    .any(|&o| (self.nodes.loans.get(&o)).is_some_and(|l| !l.base.is_disjoint(own)))
            });
            found.reached.push(r);
        }
        found
    }
}
