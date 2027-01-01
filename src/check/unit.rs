//! What a unit may read and how it is set up: a body's `Ctx` and its declarations, its
//! capability parameters and bounds, and the summaries, glue and reach it reads from the round's
//! `View`. Judgements about control below the walk, called by every form that enters a unit.

use super::*;
use std::sync::Arc;
use view::QuietRead;

/// Where a capability bound is declared, which says what its `inside` list may name.
#[derive(Clone, Copy)]
pub(super) enum InsideSite<'a> {
    /// A function's capability parameters, beside its value parameters.
    Fn(&'a [Param]),
    /// A callback type's or closure literal's, whose literal's `captures` it may name.
    Callback,
    /// A handler's or drop glue's: no `inside`.
    Elsewhere,
}

impl<'p> Checker<'p> {
    /// W-Name: each limit the bound expression `b` names is a `limit` item, and each effect its
    /// `names` components name is declared. Whether all are: a name that resolves to nothing
    /// would limit nothing.
    pub(super) fn check_bound_names(&mut self, b: &BoundExpr, span: Span) -> bool {
        let mut ok = true;
        for n in b.bound_names() {
            if !self.idx.declares_bound(n) {
                self.err(Rule::Name, span, format!("unknown limit `{n}`"));
                ok = false;
            }
        }
        for e in b.effect_names() {
            if !self.idx.effect_decl(e).is_some() {
                self.err(
                    Rule::Name,
                    span,
                    format!("limit names unknown effect `{e}`"),
                );
                ok = false;
            }
        }
        ok
    }

    /// Whether `atom` of a written row is a ground atom or a declared effect (W-Name clause 8).
    pub(super) fn row_atom_declared(&self, atom: &str) -> bool {
        GroundAtom::from_name(atom).is_some() || self.idx.effect_decl(atom).is_some()
    }

    pub(super) fn handler_instance(&self, h: &'p HandlerDecl) -> usize {
        self.view.id(Unit::Handler(&h.name))
    }

    /// What a `with` of `h` must supply (R-Bound): its body instance's summary as known now,
    /// the top of every bound until it is checked.
    pub(super) fn handler_summary(&mut self, h: &'p HandlerDecl) -> Arc<InstSummary> {
        self.handler_part(h, view::Part::Whole)
    }

    pub(super) fn handler_part(
        &mut self,
        h: &'p HandlerDecl,
        part: view::Part,
    ) -> Arc<InstSummary> {
        let unit = Unit::Handler(&h.name);
        let (_, s) = self.published(unit, part, |c| {
            let mut s = optimistic(&c.idx, &[], c.start_bounds(&h.caps, None, false));
            s.handler = Some(HandlerIface {
                answer: Answer::Open(ANSWER_TOP),
                resume: ResumeEnv::TOP,
                facts: Default::default(),
            });
            s
        });
        s
    }

    /// The summary of `f` as known now (R-Bound), the top of every summary lattice until it is
    /// checked; a call instantiates it with the capabilities it supplies.
    pub(super) fn callee_summary(&mut self, f: Callee<'p>, site: Span) -> Arc<InstSummary> {
        // A declared function's callers read its committed entry, never its body (R-Interface).
        if let Some(s) = self.declared_summary(f.name) {
            // Its loaded body runs here, so it is checked, though no caller reads its summary:
            // a std module's units are checked only where reached (decision 2440).
            if !self.idx.opaque(f.name) {
                self.note_quiet(QuietRead::Reached(f.unit));
                self.view.reach(f.unit);
            }
            if self.mute == 0 && self.probe.is_some() {
                self.probe_declared(f, &s, site);
            }
            return s;
        }
        // A header's function whose entry does not read back has no body to check: its
        // package reports the entry (R-Interface), and its callers assume the bounds alone.
        if self.idx.opaque(f.name) {
            return Arc::new(optimistic(&self.idx, f.params, self.declared_bounds(f)));
        }
        let (id, s) = self.published(f.unit, view::Part::Whole, |c| {
            optimistic(&c.idx, f.params, c.declared_bounds(f))
        });
        if self.mute == 0 && self.probe.is_some() {
            self.probe_summary(f, id, &s, site);
        }
        s
    }

    /// A debug build logs `r`, a read of `view`, while a silent clause check that
    /// `clause_with_ty` may skip runs (`Checker::skip_repeat`).
    #[inline]
    pub(super) fn note_quiet(&mut self, r: QuietRead<'p>) {
        #[cfg(debug_assertions)]
        if let Some(log) = &mut self.quiet_reads {
            log.push(r);
        }
        #[cfg(not(debug_assertions))]
        let _ = r;
    }

    /// The summary of `unit`'s instance as the previous round published it, `top` until it is
    /// checked, with the instance's id; recorded in `view`. Outside a ghost (muted) check the
    /// code being checked uses it, and is checked again if it changes.
    fn published(
        &mut self,
        unit: Unit<'p>,
        part: view::Part,
        top: impl FnOnce(&Self) -> InstSummary,
    ) -> (usize, Arc<InstSummary>) {
        let used = self.mute == 0;
        self.note_quiet(QuietRead::Summary(unit, part));
        match self.view.read(unit, used, part) {
            Ok(read) => read,
            Err(id) => {
                let top = top(self);
                self.view.read_top(unit, id, used, part, top)
            }
        }
    }

    /// What the divergence call graph decides about `unit` (`Index::reach`): its ambient atoms,
    /// `diverge` among them, recorded in `view`.
    pub(super) fn unit_reach(&mut self, unit: Unit<'p>) -> Reach {
        let d = self.idx.reach(unit);
        self.note_quiet(QuietRead::Reach(unit));
        self.view.note_reach(unit, &d);
        d
    }

    /// Whether `a` and `b` share a cycle of the frame graph (`Index::same_cycle`), recorded in
    /// `view` as `diverges` is.
    pub(super) fn same_cycle(&mut self, a: Unit<'p>, b: Unit<'p>) -> bool {
        let d = self.idx.same_cycle(a, b);
        self.note_quiet(QuietRead::Cycle(a, b));
        self.view.note_cycle((a, b), d);
        d
    }

    /// What a `destroy` at `site` that runs `s`'s glue sees, as a call sees its callee.
    pub(super) fn glue_summary(
        &mut self,
        s: &'p StructDecl,
        drop: &'p DropDecl,
        site: Span,
    ) -> Arc<InstSummary> {
        let unit = Unit::Drop(&s.name);
        let (id, summary) = self.published(unit, view::Part::Whole, |c| {
            optimistic(&c.idx, &[], c.start_bounds(&drop.caps, None, false))
        });
        if self.mute == 0 && self.probe.is_some() {
            self.probe_drop(s, id, site);
        }
        summary
    }

    /// R-Bound inference for the current body instance (core.md §3.7, *Solution*): B₀ is
    /// `start`, and Bᵢ₊₁ = Bᵢ ⊓ ⋀C(Bᵢ), the constraints `check`'s failures under Bᵢ emit
    /// (`constraints`), every Bᵢ checked from scratch, until they narrow nothing; the last
    /// check's bounds, summary and diagnostics stand. A unit the rounds settled starts from
    /// what it was settled at too (`View::floors`). `iface`: the unit has an answer bound and a
    /// resume envelope.
    pub(super) fn infer(
        &mut self,
        start: UnitBounds,
        params: &[CapParam],
        iface: bool,
        check: impl Fn(&mut Self, &UnitBounds) -> InstSummary,
    ) -> (UnitBounds, InstSummary) {
        let mark = self.pass_mark();
        let mut b = start;
        if let Some(u) = self.checking {
            let floor = self.view.floor(u).to_vec();
            b.meet(floor.clone());
            self.view.note_floor(floor);
        }
        loop {
            self.unit = Some(Vec::new());
            self.region_names.clear();
            let s = check(self, &b);
            let uids = self.unit.take().expect("set above");
            let cs = self.constraints(&b, params, &uids, iface);
            if !b.meet(cs) {
                return (b, s);
            }
            self.forget_pass(mark);
        }
    }

    /// Where the probe stands before a check of the current unit, for `forget_pass`.
    pub(super) fn pass_mark(&self) -> Option<usize> {
        self.probe.as_ref().map(|p| p.mark())
    }

    /// Drops what the checks of the current unit since `mark` reported: another replaces them.
    pub(super) fn forget_pass(&mut self, mark: Option<usize>) {
        self.diags.clear();
        self.seen.clear();
        self.loan_reports.clear();
        if let (Some(p), Some(m)) = (&mut self.probe, mark) {
            p.rollback(m);
        }
    }

    /// The constraints the current unit's diagnostics emit (R-Bound clause 10). Each failure
    /// emits, for its first fact whose causes are all components of the unit's bounds (`uids`),
    /// those components; a failure with no such fact is a body diagnostic and emits nothing,
    /// whatever else is reported at its position. A diagnostic whose constraints `b` already
    /// meets means a misattributed cause or a non-monotone analysis: it is reported, with a note.
    fn constraints(
        &mut self,
        b: &UnitBounds,
        params: &[CapParam],
        uids: &[usize],
        iface: bool,
    ) -> Vec<Constraint> {
        // Per capability parameter, the attributes its declaration opts out of (`migrates`
        // keeps out `any`, `cross` keeps out `local`): inference never narrows them (R-Bound
        // clause 9).
        let keeps = |i: usize, n: &Narrowing| {
            matches!(n, Narrowing::Attr(a) if params.get(i).is_some_and(|p| {
                p.bound.opt_in.iter().any(|o| o.instead_of() == *a)
            }))
        };
        // A cause the unit's declaration keeps out of its bound (`migrates`, `cross`) is not one
        // of its components: the failure falls to its next fact.
        let need = |c: &Cause| {
            let at = |u: &usize| uids.iter().position(|x| x == u);
            let (u, n) = match c {
                Cause::Cap(u, n) => (u, n.clone()),
                Cause::Moves(u, Via::PinsArgs(_) | Via::AbortsArgs(_)) => {
                    (u, Narrowing::Attr(BoundAttr::Unpinned))
                }
                Cause::Moves(u, _) => (u, Narrowing::Attr(BoundAttr::Any)),
                Cause::Iface(s) if iface => return Some(Need::Iface(*s)),
                Cause::Iface(_) | Cause::Fixed => return None,
            };
            at(u).filter(|&i| !keeps(i, &n)).map(|i| Need::Cap(i, n))
        };
        let mut out = Vec::new();
        for d in &mut self.diags {
            // Each failure's first fact whose causes are all this unit's components.
            let needs: BTreeSet<Need> = (d.blame.iter())
                .filter_map(|blame| {
                    (blame.iter())
                        .filter_map(|f| f.iter().map(need).collect::<Option<Vec<Need>>>())
                        .find(|ns| !ns.is_empty())
                })
                .flatten()
                .collect();
            if needs.is_empty() {
                continue;
            }
            if needs.iter().all(|n| b.satisfies(n)) {
                d.notes.push(Note {
                    span: d.span,
                    msg: "the bounds already require what this failure is blamed on, so inference cannot remove it (an analysis is not monotone in the bound; R-Bound)".into(),
                    surface: None,
                });
                continue;
            }
            out.extend(needs.into_iter().map(|need| Constraint {
                need,
                rule: d.rule,
                span: d.span,
                msg: d.msg.clone(),
                unguarded: d.unguarded.clone(),
                admits: d.admits.clone(),
                relocate: d.relocate.clone(),
                root: d.root.clone(),
            }));
        }
        out
    }

    pub(super) fn new_ctx(&mut self, caps: Vec<(String, CapSig)>) -> (Ctx, Flow) {
        let mut ctx = Ctx::default();
        let scope = caps
            .into_iter()
            .map(|(n, sig)| {
                let uid = self.uid();
                (n, Binding::Cap(Box::new(CapInfo::new(sig, OUTER, uid))))
            })
            .collect();
        ctx.scopes.push(scope);
        (ctx, Flow::default())
    }

    /// Each capability parameter (scope 0 of `new_ctx`) is bound as the unit receives it
    /// (`bind_cap`). The caller sees through the summary which of their instances and states
    /// a result or store holds. Returns the parameters' uids and (instance, state) nodes.
    pub(super) fn bind_cap_params(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
    ) -> (Vec<usize>, Vec<(usize, usize)>) {
        let mut cap_nodes = Vec::new();
        let mut cap_uids: Vec<usize> = Vec::new();
        for i in 0..ctx.scopes[0].len() {
            // `new_ctx` binds exactly the capability parameters in scope 0.
            let (name, Binding::Cap(c)) = &ctx.scopes[0][i] else {
                unreachable!("scope 0 of a function or drop glue binds only its capabilities");
            };
            let (name, sig) = (name.clone(), Rc::clone(&c.sig));
            let (n, s) = self.bind_cap(ctx, flow, (&name, &sig), None);
            let Some(Binding::Cap(c)) = ctx.scopes[0].binding_mut(i) else {
                unreachable!("scope 0 of a function or drop glue binds only its capabilities");
            };
            c.node = Some(n);
            c.state = Some(s);
            cap_uids.push(c.uid);
            cap_nodes.push((n, s));
        }
        if let Some(u) = &mut self.unit {
            u.clone_from(&cap_uids);
        }
        (cap_uids, cap_nodes)
    }

    pub(super) fn declare(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        name: &str,
        ty: Ty,
        closure: Option<Rc<ClosureSig>>,
        decl: Span,
    ) -> usize {
        let id = ctx.locals.len();
        let kind = LocalKind::Var(self.live.local(name));
        // An owner binder owns the region its type is branded with, which a move hands on
        // (R-Owner clause 1); an unbranded one, just made or taken out of storage no binder
        // names, gets a fresh region and its brand.
        let (ty, region) = match &ty {
            Ty::Owner(_, Some(r), _) => (ty.clone(), Some(RegionId::named(r))),
            Ty::Owner(_, None, _) => {
                let r = self.fresh_region(ctx, name);
                (ty.branded(r.name()), Some(r))
            }
            _ => (ty, None),
        };
        let mut l = LocalInfo::new(name, kind, ty, ctx.level, decl);
        l.closure = closure;
        l.region = region;
        ctx.locals.push(l);
        flow.set(id, true);
        // A loop's next pass binds another value here.
        (flow.routes).retain(|&l, r| l != id && r.of != id && !r.by.contains(&id));
        ctx.scopes
            .last_mut()
            .expect("scope")
            .push((name.to_string(), Binding::Local(id)));
        id
    }

    /// A parameter. One that is or borrows an owner binds `region`, the region its argument
    /// owns (R-Home clause 6), as its type's brand; a borrowing one does not own it
    /// (`region_binder`). What it receives from the caller is storage shaped by its type
    /// (`receive`): phantom locals that outlive the body, each its own origin, so values derived
    /// from the argument are told apart from borrows of the parameter itself.
    pub(super) fn declare_param(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (name, region): (&str, Option<RegionId>),
        ty: Ty,
        decl: Span,
    ) -> (usize, entry::Received) {
        let ty = match &region {
            Some(r) => ty.branded(r.name()),
            None => ty,
        };
        let id = self.declare(ctx, flow, name, ty.clone(), None, decl);
        if region.is_some() {
            ctx.set_region(id, region);
        }
        if matches!(&ty, Ty::Fn(f) if f.portable) {
            ctx.locals[id].portable_cb = true;
        }
        let r = self.receive(ctx, flow, (id, &ty), entry::Home::Caller);
        (id, r)
    }

    /// Whether a value of `ty` may hold a borrow its type names, not only through type
    /// parameters.
    pub(super) fn borrows_concretely(&self, ty: &Ty) -> bool {
        let mut names = Vec::new();
        super::tywalk::ty_params(ty, &mut names);
        let sub: Vec<(String, Ty)> = names.into_iter().map(|n| (n, Ty::Unit)).collect();
        self.idx.carries_borrow(&ty.subst_ty(&sub))
    }

    /// Whether every value of a type parameter in a parameter of declared type `ty` lies behind
    /// a borrow it brings (`&T`, `Option<&T>`), so a value of one read out of it is no borrow it
    /// brought: `InstSummary::returned` says whether the result holds such a borrow all the same.
    pub(super) fn lends(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Borrow(..) => true,
            Ty::Fn(..) => false,
            _ => self.borrows_concretely(ty) && !self.idx.holds_param(ty),
        }
    }

    /// The `SelfState` pseudo-local of a clause, `finally` or a closure inside one: borrows of
    /// handler state have it as their origin. It is in no scope, so nothing ends or moves it;
    /// like every dependency node it has no type of its own.
    pub(super) fn declare_self_state(&mut self, ctx: &mut Ctx, flow: &mut Flow) -> usize {
        let id = ctx.locals.len();
        let l = LocalInfo::node("self", LocalKind::SelfState, OUTER);
        ctx.locals.push(l);
        flow.set(id, true);
        ctx.self_state = Some(id);
        id
    }

    /// The `*self` referent of a clause, `finally` or drop glue: what the handler's or
    /// struct's fields borrow, which outlives this code. Like `self`, it is in no scope.
    pub(super) fn declare_self_deps(&mut self, ctx: &mut Ctx, flow: &mut Flow) -> usize {
        let (kind, roots) = (LocalKind::Referent, BTreeSet::new());
        let d = ctx.declare_node(flow, kind, "self", OUTER, true, roots);
        ctx.self_deps = Some(d);
        d
    }

    /// `assumed_caps` as the unit's body sees them: the region a capability serves and those
    /// its effect instance names are the unit's binders.
    pub(super) fn body_caps(
        &self,
        params: &[CapParam],
        bounds: &[CapBound],
    ) -> Vec<(String, CapSig)> {
        let mut caps = assumed_caps(params, bounds);
        for (_, sig) in &mut caps {
            if let Some(r) = &mut sig.region
                && let Some(rid) = self.scope.rparam_ids.get(r)
            {
                *r = rid.clone();
            }
            sig.args = (sig.args.iter())
                .map(|t| self.resolve_regions_in(None, t))
                .collect();
        }
        caps
    }

    /// The bounds `f`'s capability parameters start from: each declared bound over the top of
    /// its effect, with the `pub` defaults (`pub_defaults`) for a `pub` function and the clause
    /// rows its bound admits as default row, which R-BoundSupply already demands of callers.
    /// The `unsafe` code a `pub` function reaches declares what its signature leaves to
    /// inference (`unsafe_halts`); its entry adds nothing to what its body needs. Malformed
    /// parts are left out here and reported by `check_declared_bounds`.
    pub(super) fn declared_bounds(&self, f: Callee) -> Vec<CapBound> {
        let own = f.public && self.unsafe_halts(f.name);
        self.bounds_halting(f, |_| own)
    }

    /// `f`'s declared bounds, each parameter whose `Panic` the signature leaves to inference
    /// (`CapParam::infers_halt`) asking for one that halts where `halt` says so.
    pub(super) fn bounds_halting(
        &self,
        f: Callee,
        halt: impl Fn(&CapParam) -> bool,
    ) -> Vec<CapBound> {
        let bound = f.bound.and(self.idx.fn_bound(f.name));
        let mut bounds = self.start_bounds(f.caps, bound, f.public);
        for (p, b) in f.caps.iter().zip(&mut bounds) {
            if f.public && p.infers_halt() && halt(p) {
                *b = b.narrow(&halts());
            }
        }
        bounds
    }

    /// Whether the `unsafe` code `pub` function `f` reaches in its file is why its undeclared
    /// `Panic` must halt: inference sees no invariant of raw storage that a panic unwinding
    /// between two of its operations would break, so its author says that none does, by
    /// `{panic: raise}`.
    pub(super) fn unsafe_halts(&self, f: &str) -> bool {
        self.idx.program().unsafe_panics.iter().any(|n| n == f)
    }

    /// `declared_bounds` for any capability parameter list, with the bound's rows, if any.
    pub(super) fn start_bounds(
        &self,
        caps: &[CapParam],
        bound: Option<&Bound>,
        public: bool,
    ) -> Vec<CapBound> {
        (caps.iter())
            .map(|p| {
                let mut base = self.effect_sig(&p.effect, self.cap_param_args(p, &[]));
                if self.idx.carries_region(&p.effect) {
                    let r = p.region.as_deref().unwrap_or(AMBIENT);
                    base.region = Some(r.to_string());
                }
                let declared = base.kinds.clone();
                let mut b = CapBound::top(base);
                if let Some(bound) = bound {
                    b = b.narrowed(&Narrowing::Row(bound_row(bound)));
                }
                for (op, k) in &p.bound.kinds {
                    if declared.get(op).is_some_and(|d| kind_conforms(*d, *k)) {
                        b = b.narrowed(&Narrowing::Kind(op.clone(), *k));
                    }
                }
                for a in &p.bound.attrs {
                    b = b.narrowed(&Narrowing::Attr(*a));
                }
                if let Some(row) = &p.bound.row {
                    let row = row.iter().map(|a| Atom::written(a, &self.idx)).collect();
                    b = b.narrowed(&Narrowing::Row(row));
                }
                for x in &p.bound.inside {
                    b = b.narrowed(&Narrowing::Inside(x.clone()));
                }
                if public {
                    for n in pub_defaults(p) {
                        b = b.narrowed(&n);
                    }
                }
                b
            })
            .collect()
    }

    /// W-Name/W-Type for a declared bound: each op of the effect, at its declared kind or a
    /// stricter one; each effect a row wildcard's `names except` lists declared; no opt-in
    /// beside the attribute it opts out of; an `inside` list only where `site` admits one,
    /// naming what it may.
    pub(super) fn check_declared_bounds(&mut self, caps: &[CapParam], site: InsideSite) {
        for p in caps {
            let Some(at) = p.bound.span else { continue };
            self.check_inside(caps, p, at, site);
            let declared = self.effect_sig(&p.effect, Vec::new()).kinds;
            for (op, k) in &p.bound.kinds {
                match declared.get(op) {
                    None => self.err(
                        Rule::Name,
                        at,
                        format!("effect `{}` has no op `{op}`", p.effect),
                    ),
                    Some(d) if !kind_conforms(*d, *k) => self.err(
                        Rule::Type,
                        at,
                        format!("the bound `{op}: {k}` is not `{op}`'s declared kind `{d}` or a stricter one"),
                    ),
                    Some(_) => {}
                }
            }
            // Its atoms, and a row wildcard's `names except` list, as a bound expression's
            // (W-Name).
            let named = (p.bound.row.iter().flatten()).flat_map(|a| match a {
                BoundRowAtom::Rest { except, .. } => except.as_deref().unwrap_or_default(),
                BoundRowAtom::Name(n) => std::slice::from_ref(n),
            });
            for e in named {
                if !self.row_atom_declared(e) {
                    let msg = format!("bound row names unknown effect `{e}`");
                    self.err(Rule::Name, at, msg);
                }
            }
            for o in &p.bound.opt_in {
                if p.bound.attrs.contains(&o.instead_of()) {
                    self.err(
                        Rule::Type,
                        at,
                        format!(
                            "the bound declares both `{}` and `{}`",
                            o.keyword(),
                            o.instead_of().keyword()
                        ),
                    );
                }
            }
        }
    }

    /// W-Type/W-Name for capability parameter `p`'s `inside` list, in a signature whose
    /// capability parameters are `caps` (R-Bound): each name is another of them or, in a
    /// function's, a borrow parameter or a portable callback parameter (what it captures);
    /// `captures` is written only in a callback type.
    fn check_inside(&mut self, caps: &[CapParam], p: &CapParam, at: Span, site: InsideSite) {
        if p.bound.inside.is_empty() {
            return;
        }
        let params = match site {
            InsideSite::Fn(ps) => ps,
            InsideSite::Callback => &[],
            InsideSite::Elsewhere => {
                let msg = "`inside(…)` is written only on a function's or a callback type's capability parameter";
                return self.err(Rule::Type, at, msg);
            }
        };
        for x in &p.bound.inside {
            match x {
                Inside::Captures if matches!(site, InsideSite::Callback) => {}
                Inside::Captures => self.err(
                    Rule::Type,
                    at,
                    "`inside(captures)` is written only in a callback type, whose literal's captures it names",
                ),
                Inside::Name(n) if *n == p.name => self.err(
                    Rule::Name,
                    at,
                    format!("`{n}` is not inside its own `with`"),
                ),
                Inside::Name(n) => {
                    let cap = caps.iter().any(|c| c.name == *n);
                    let named = (params.iter()).any(|q| {
                        q.name == *n
                            && (matches!(&q.ty, Ty::Borrow(..))
                                || matches!(&q.ty, Ty::Fn(cb) if cb.portable))
                    });
                    if !cap && !named {
                        let msg = format!(
                            "`inside({n})`: `{n}` is no other capability parameter, borrow parameter or portable callback parameter of this signature"
                        );
                        self.err(Rule::Name, at, msg);
                    }
                }
            }
        }
    }

    /// The binder identities of the region parameters among `tps`, made in the code unit being
    /// checked (`rparam_ids`); per body check, after `infer` has cleared `region_names`.
    pub(super) fn region_param_ids(&mut self, tps: &[TypeParam]) -> BTreeMap<String, String> {
        (tps.iter().filter(|tp| tp.bound.sort == ParamSort::Region))
            .map(|tp| {
                let rid = self.fresh_region_unscoped(&tp.name);
                (tp.name.clone(), rid.name().to_string())
            })
            .collect()
    }

    /// Root handler `r`'s signature for `effect<args>` as an exact bound, serving `region` if it
    /// serves one.
    pub(super) fn root_bound(
        &self,
        effect: &str,
        args: Vec<Ty>,
        r: &prelude::RootHandler,
        region: &str,
    ) -> CapBound {
        CapBound::exact(CapSig {
            kinds: r.kinds.iter().map(|(o, k)| (o.to_string(), *k)).collect(),
            row: ground_atoms(r.ground()).collect(),
            attrs: HandlerAttrs {
                recv: Recv::Shared,
                ..HandlerAttrs::default()
            },
            region: r.effect.serves_region().then(|| region.into()),
            ..self.effect_sig(effect, args)
        })
    }

    /// The rule a residual atom `a` at `at` outside a bound breaks: R-GroundCharge for a ground
    /// atom a built-in or `par` charges there, else R-Residual.
    pub(super) fn ground_rule(&self, a: &Atom, at: Span) -> Rule {
        match a {
            Atom::Ground(_) if self.ground_sites.contains(&at) => Rule::GroundCharge,
            _ => Rule::Residual,
        }
    }
}
