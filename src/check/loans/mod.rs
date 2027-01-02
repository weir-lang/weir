//! Place loans (R-Loan, *Exclusivity*): a borrow expression takes a loan of its place, a node
//! every value holding the borrow reaches. An `&mut` borrow and a write end every loan of an
//! overlapping place but those they are taken or made through, by giving the loan a dead
//! generation, so a later use of what holds it is R-Loan: `&mut` is exclusive, and nothing
//! writes what a live `&` reaches. A call's `&mut` operands are reserved while later operands
//! run and activated at the call where their reservation points, whatever their source holds
//! by then, which writes what the callee's footprint says. What a write ends is `writes`;
//! reporting an ended loan is `report`.

mod report;
mod writes;

use super::loanstate::*;
use super::path::is_elements;
use super::*;

/// `rc_suffix`'s answer for a place: no `Rc`/`Arc` dereference since its last step past a
/// borrow, `Ref`, `Gen` or pointer, or the loan place of what holds the outermost such handle
/// (`None` where no place lends it).
enum Suffix {
    NoRc,
    Holder(Option<Box<LoanPlace>>),
}

/// The source a `loan_nodes` site's loan is named by (`loan_node`): a borrow of a place,
/// exclusive if `true` (a `Behind` or `Holder` loan's is the shared borrow's), a place read that
/// may copy an `&mut` (`copy_reborrow`: `&mut *e`, `&*e` where `false`), a call's result, or a
/// payload binder. Built only where a loan node or a diagnostic needs the name.
enum LoanSite<'e> {
    Borrow(bool, &'e Expr),
    Copy(bool, &'e Expr),
    Result(&'e Expr),
    Binder(&'e str),
}

impl LoanSite<'_> {
    fn name(&self) -> String {
        match self {
            LoanSite::Borrow(excl, place) => borrow_text(*excl, place),
            LoanSite::Copy(excl, e) => {
                format!("&{}*{}", if *excl { "mut " } else { "" }, print::expr(e))
            }
            LoanSite::Result(e) => print::expr(e),
            LoanSite::Binder(name) => name.to_string(),
        }
    }

    /// The place a borrow or a copy's reborrow lends, as written: `place`, or `*e`.
    fn place(&self) -> String {
        match self {
            LoanSite::Borrow(_, place) => print::expr(place),
            LoanSite::Copy(_, e) => format!("*{}", print::expr(e)),
            LoanSite::Result(_) | LoanSite::Binder(_) => {
                unreachable!("only a borrow or a copy's reborrow lends a place as written")
            }
        }
    }
}

/// Borrow `&place` or `&mut place` as written: what a loan of it is called.
fn borrow_text(excl: bool, place: &Expr) -> String {
    format!("&{}{}", if excl { "mut " } else { "" }, print::expr(place))
}

/// Call or perform `e` as a loan its result takes is called: its text as written
/// (`v.slice_mut(0, 4)`, `&mut v[0..4]`), not as elaboration wrote it
/// (`Buf::slice_mut(&mut *v, 0usize, 4usize)`), which is left for a text not at hand.
fn result_text(e: &Expr) -> String {
    crate::syntax::written(e.span, &print::expr(e))
}

/// The loan sites of borrow `&place` (`&mut place` where `excl`) named by `id`, a borrow
/// expression's or a by-borrow `match` scrutinee's (`take_loan`): its own loan, and a shared
/// one's `behind_loan` and `holder_loan`.
fn borrow_sites<'e>(
    sites: &mut Vec<(LoanAt, LoanSite<'e>)>,
    id: ExprId,
    excl: bool,
    place: &'e Expr,
) {
    sites.push((LoanAt::Borrow(id), LoanSite::Borrow(excl, place)));
    if !excl {
        sites.push((LoanAt::Behind(id), LoanSite::Borrow(false, place)));
        if !matches!(place.kind, ExprKind::Var(_)) {
            sites.push((LoanAt::Holder(id), LoanSite::Borrow(false, place)));
        }
    }
}

/// The borrow `held_mut_ends_loans` ends loans for (`LoanEnd::Behind`): as written, the place
/// as written, whether it is shared, and whether it is a closure's capture.
struct HeldEnd {
    borrow: String,
    holder: String,
    shared: bool,
    closure: bool,
}

impl Checker<'_> {
    /// Before a loop's fixpoint: the loan nodes of its borrow expressions, by-borrow `match`
    /// scrutinees (a variant view's too), payload binders and calls, of the value reads its
    /// outer types say copy an `&mut` (`copy_sites`), and the dead generation of every loan,
    /// exist already, so the back edge can carry them. A read a pass finds copying one beside
    /// those makes its node in the pass, which the loop then makes here too and runs again
    /// (`copy_sites_made`). An element range's loan (`element_loan`) is a node of no site: one
    /// taken before the loop that the body ends gets its generation here too, or the generation
    /// would be a node of the iteration, and its holder outside the loop an escape at the back
    /// edge (`iteration_end`; decision 7319).
    /// `binder` is the loop's own (a counted `for`'s), bound around `b`.
    pub(super) fn loan_nodes(&mut self, ctx: &mut Ctx, b: &Block, binder: Option<&str>) {
        let copies = self.copy_sites(ctx, b, binder);
        let mut sites: Vec<(LoanAt, LoanSite<'_>)> = Vec::new();
        walk::walk_block(b, &mut |e| match &e.kind {
            ExprKind::Borrow(m, place) => borrow_sites(&mut sites, e.id, m.is_mut(), place),
            ExprKind::Call { args, .. } | ExprKind::Perform { args, .. } => {
                sites.push((LoanAt::Result(e.id), LoanSite::Result(e)));
                // Of an `&mut` operand beside another argument (`kept_loan`): one written so, or
                // a read copying one. A pass finds the rest (`loan_sites_made`).
                if args.len() > 1 {
                    let lends_mut = |a: &Expr| {
                        copies.contains(&a.id)
                            || matches!(a.kind, ExprKind::Borrow(m, _) if m.is_mut())
                    };
                    sites.extend(
                        (args.iter().filter(|a| lends_mut(a)))
                            .map(|a| (LoanAt::Kept(a.id), LoanSite::Result(a))),
                    );
                }
            }
            ExprKind::Match {
                mode: MatchMode::Borrow(m),
                scrutinee,
                arms,
            } => {
                borrow_sites(&mut sites, scrutinee.id, m.is_mut(), scrutinee);
                for (arm, a) in arms.iter().enumerate() {
                    let [p] = &a.pats[..] else { continue };
                    for (binder, (name, _)) in p.binders.iter().enumerate() {
                        if name != "_" {
                            let expr = scrutinee.id;
                            let at = LoanAt::Binder { expr, arm, binder };
                            sites.push((at, LoanSite::Binder(name)));
                        }
                    }
                }
            }
            ExprKind::VariantMatch {
                mutability: m,
                scrutinee,
                ..
            }
            | ExprKind::ReflectMatch {
                mutability: m,
                scrutinee,
                ..
            } => borrow_sites(&mut sites, scrutinee.id, m.is_mut(), scrutinee),
            _ if copies.contains(&e.id) => {
                sites.push((LoanAt::Borrow(e.id), LoanSite::Copy(true, e)));
            }
            _ => {}
        });
        for (at, site) in sites {
            ctx.loan_node(at, || site.name());
        }
        self.loan_generations(ctx);
    }

    /// The dead generation of every loan node.
    fn loan_generations(&mut self, ctx: &mut Ctx) {
        let loans: Vec<usize> = (0..ctx.locals.len())
            .filter(|&x| ctx.locals[x].kind == LocalKind::Loan)
            .filter(|x| (ctx.nodes.loans.get(x)).is_none_or(|l| l.repoint.is_none()))
            .collect();
        for l in loans {
            ctx.generation(l);
        }
    }

    /// The value reads of loop body `b` (`binder` bound around it) that copy an `&mut`
    /// (`copy_reborrow`) by the types of the places they read before the loop, a place rooted at
    /// `self` or at a local `b` does not bind, and those of a name an arm of a `match` in `b`
    /// binds, whose payload is often a borrow. Not a borrow's or assignment's place, nor the
    /// base of a field or dereference, which are read as places (`place_walk`), nor a read in a
    /// closure body, whose context is its own (`inner_ctx`).
    fn copy_sites(&self, ctx: &Ctx, b: &Block, binder: Option<&str>) -> HashSet<ExprId> {
        let mut in_place: HashSet<ExprId> = HashSet::new();
        let mut in_closure: HashSet<ExprId> = HashSet::new();
        let mut arm_binders: HashSet<&str> = HashSet::new();
        let mut out = HashSet::new();
        walk::walk_scoped(b, &mut |e, scope| {
            match &e.kind {
                ExprKind::Borrow(_, p) | ExprKind::Assign(p, _) => {
                    in_place.insert(p.id);
                }
                ExprKind::Field(base, _)
                | ExprKind::ReflectField(base, _)
                | ExprKind::Deref(base, _) => {
                    in_place.insert(base.id);
                }
                ExprKind::Closure { body, .. } => {
                    walk::walk_block(body, &mut |x| _ = in_closure.insert(x.id));
                }
                ExprKind::Match { arms, .. } => {
                    let pats = arms.iter().flat_map(|a| &a.pats);
                    arm_binders.extend(pats.flat_map(|p| &p.binders).map(|(n, _)| n.as_str()));
                }
                ExprKind::VariantMatch { binder, .. } => {
                    arm_binders.extend(binder.iter().map(|(n, _)| n.as_str()));
                }
                _ => {}
            }
            let read = match &e.kind {
                ExprKind::Var(x) => x != "self",
                ExprKind::Field(..) | ExprKind::ReflectField(..) | ExprKind::Deref(..) => true,
                _ => false,
            };
            if !read || in_place.contains(&e.id) || in_closure.contains(&e.id) {
                return;
            }
            let root = walk::place_root(e);
            let outer =
                |x: &str| x == "self" || (walk::binder(scope, x).is_none() && binder != Some(x));
            let copies = match root {
                Some(x) if outer(x) => {
                    (self.pure_place(ctx, e)).is_some_and(|p| self.copied_mut(&p.ty).is_some())
                }
                Some(x) => matches!(e.kind, ExprKind::Var(_)) && arm_binders.contains(x),
                None => false,
            };
            if copies {
                out.insert(e.id);
            }
        });
        out
    }

    /// Before a loop's pass runs again: the loan nodes `loan_sites_made` found, with their dead
    /// generations, as `loan_nodes` makes them.
    pub(super) fn made_loan_nodes(&mut self, ctx: &mut Ctx, made: Vec<(LoanAt, String)>) {
        for (at, name) in made {
            match at {
                LoanAt::Past(l) => _ = ctx.past_node(l),
                LoanAt::Last(l) => _ = ctx.last_node(l),
                at => _ = ctx.loan_node(at, || name),
            }
        }
        self.loan_generations(ctx);
    }

    /// Borrow expression `e` of `place` takes its loan, exclusive if `excl`; a shared one also
    /// the loan of what the `&mut`s held there point to where no loan of its place freezes it
    /// (`behind_loan`), and of the place holding the `Rc` or `Arc` it points past
    /// (`holder_loan`): `origins`, the borrow's value's, gains each; returns the place's. An
    /// `&mut` that is not a call operand ends every loan of an overlapping place but those it
    /// is taken through; a call operand's is reserved, and the call activates it
    /// (`activate_operands`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn take_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        place: &Expr,
        excl: bool,
        reserved: bool,
        origins: &mut BTreeSet<usize>,
    ) -> Option<usize> {
        // A shared borrow through a local's that has no origins, a static's (W-Const clause 7),
        // is of no storage a write could reach: it has none either.
        let of_static = |lp: &LoanPlace| {
            !excl
                && lp.of_static()
                && (ctx.place_root_local(place)).is_some_and(|r| flow.origins(r).is_empty())
        };
        let place_lent = (self.loan_place(ctx, flow, place)).filter(|lp| !of_static(lp));
        let own = place_lent.map(|lp| {
            let site = LoanSite::Borrow(excl, place);
            self.place_loan(ctx, flow, (e, site), lp, excl, reserved)
        });
        origins.extend(own);
        if let Some(l) = own {
            ctx.told_by(l, origins);
        }
        if !excl {
            origins.extend(self.behind_loan(ctx, flow, e, place, own));
            origins.extend(self.holder_loan(ctx, flow, e, place));
        }
        own
    }

    /// R-Loan clause 24 (K5, [from Rust]: `&*rc` borrows `rc`): shared borrow `e` of `place`,
    /// whose storage lies in an `Rc` or `Arc` payload reached from the handle through fields,
    /// `Box`es and further such handles only, is also a shared loan of the place holding the
    /// outermost one, as a borrow through a `Box` is of the box's place: while it lives that
    /// place is not replaced, reassigned or handed `&mut` to a writer (clause 15). It lends the
    /// handle's place alone: other copies of the handle keep the payload alive and lend nothing,
    /// and it freezes nothing past the handle (`frozen_storage`, `freezes`); a `Ref`'s or
    /// `Gen`'s target lives with its region.
    fn holder_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        place: &Expr,
    ) -> Option<usize> {
        let Suffix::Holder(Some(lp)) = self.rc_suffix(ctx, flow, place) else {
            return None;
        };
        let what = borrow_text(false, place);
        let l = ctx.loan_node(LoanAt::Holder(e.id), || what.clone());
        let loan = ctx.nodes.loans.entry(l).or_insert_with(|| Loan {
            excl: false,
            base: BTreeSet::new(),
            behind: BTreeSet::new(),
            path: lp.path.clone(),
            via: BTreeSet::new(),
            past: Vec::new(),
            may: BTreeMap::new(),
            below: lp.below.clone(),
            what: what.clone(),
            span: e.span,
            lent: None,
            holder: true,
            repoint: None,
            recv: None,
            unplaced: false,
        });
        loan.base.extend(lp.base.iter().copied());
        loan.behind.extend(lp.behind.iter().copied());
        join_into(&mut loan.path, &lp.path);
        loan.via
            .extend(lp.through.iter().copied().filter(|&x| x != l));
        loan.also_below(&lp.below);
        loan.lend_instead(&lp);
        let end = LoanEnd::Shared {
            borrow: what,
            place: print::expr(place),
            call: None,
            closure: false,
        };
        self.shared_ends_exclusive(ctx, flow, &lp, (l, &BTreeSet::new()), end, e.span);
        Some(l)
    }

    /// `holder_loan`'s walk of place `p` from its root: whether the storage `p` names lies in an
    /// `Rc`/`Arc` payload reached through owned steps only (fields, `Box`es, inner handles of
    /// those kinds), and then the loan place of what holds the outermost such handle (`None`
    /// where that holder lies past a `Ref`, `Gen` or pointer, region storage no loan lends).
    fn rc_suffix(&self, ctx: &Ctx, flow: &Flow, p: &Expr) -> Suffix {
        let ty = |e: &Expr| self.pure_place(ctx, e).map(|p| p.ty.into_owned());
        match &p.kind {
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => {
                // A field read auto-dereferences `b` through borrows, boxes and handles.
                let mut s = self.rc_suffix(ctx, flow, b);
                let Some(mut t) = ty(b) else {
                    return Suffix::NoRc;
                };
                let mut lp = self.loan_place(ctx, flow, b);
                let mut first = true;
                loop {
                    let inner = match &t {
                        Ty::Boxed(_, u) => (**u).clone(),
                        Ty::Rc(_, _, u) => {
                            if matches!(s, Suffix::NoRc) {
                                s = Suffix::Holder(lp.clone().map(Box::new));
                            }
                            (**u).clone()
                        }
                        Ty::Borrow(_, u, _) | Ty::RRef(_, u) | Ty::Gen(_, u) | Ty::Ptr(_, u) => {
                            s = Suffix::NoRc;
                            (**u).clone()
                        }
                        _ => break,
                    };
                    lp = match (&t, lp) {
                        (Ty::Borrow(..) | Ty::Boxed(..), Some(lp)) if first => {
                            self.deref_loan(ctx, flow, b, &t, lp)
                        }
                        (Ty::Borrow(..) | Ty::Boxed(..), Some(lp)) => {
                            self.deref_unknown(ctx, flow, &t, lp)
                        }
                        _ => None,
                    };
                    first = false;
                    t = inner;
                }
                s
            }
            ExprKind::Deref(b, _) => {
                let s = self.rc_suffix(ctx, flow, b);
                match ty(b) {
                    Some(Ty::Rc(..)) => match s {
                        Suffix::NoRc => Suffix::Holder(self.loan_place(ctx, flow, b).map(Box::new)),
                        held => held,
                    },
                    Some(Ty::Boxed(..)) => s,
                    _ => Suffix::NoRc,
                }
            }
            _ => Suffix::NoRc,
        }
    }

    /// `take_loan`'s loan of place `lp` itself, taken by `e` and named by `site`; what it ends,
    /// it ends as a use of `e` where it is a copy's reborrow (`reborrow_copy`), else as a write.
    fn place_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (e, site): (&Expr, LoanSite<'_>),
        mut lp: LoanPlace,
        excl: bool,
        reserved: bool,
    ) -> usize {
        let l = ctx.loan_node(LoanAt::Borrow(e.id), || site.name());
        // What a path of one storage says, a route through no field adds nothing to.
        let vague = lp.base.len() != 1 || known(&lp.path).len() != lp.path.len();
        let deep = |b: &Expr| matches!(b.kind, ExprKind::Field(..) | ExprKind::Deref(..));
        let asked = vague || !flow.routes.is_empty();
        lp.route = match &site {
            LoanSite::Borrow(_, place) => match &place.kind {
                ExprKind::Field(b, _) | ExprKind::Deref(b, _) if asked || deep(b) => {
                    self.route(ctx, flow, place)
                }
                _ => None,
            },
            LoanSite::Copy(_, b) if asked || deep(b) => self.route_past(ctx, flow, b, 1),
            _ => None,
        };
        // One loan stands for every take of its site still held, so none says where it lies.
        match &lp.route {
            Some(r) if (vague && !r.by.is_empty() || r.tells()) && flow.origins.is_unheld(l) => {
                flow.routes.insert(l, r.clone());
            }
            _ => _ = flow.routes.remove(&l),
        }
        // A method call's borrow of its receiver, which the text writes without an `&`, is
        // named by the call (`Receiver`).
        let recv = self.receivers.get(&e.id).copied();
        // What one holder holds beside the `&mut` it goes through is no way to it: a write
        // goes through exclusive loans only.
        let through: Vec<usize> = (lp.through.iter().copied())
            .filter(|&x| x != l && (!excl || ctx.nodes.loans.get(&x).is_none_or(|v| v.excl)))
            .collect();
        let loan = ctx.nodes.loans.entry(l).or_insert_with(|| Loan {
            excl,
            base: BTreeSet::new(),
            behind: BTreeSet::new(),
            path: lp.path.clone(),
            via: BTreeSet::new(),
            past: Vec::new(),
            may: BTreeMap::new(),
            below: lp.below.clone(),
            what: site.name(),
            span: e.span,
            lent: None,
            holder: false,
            repoint: None,
            recv,
            unplaced: false,
        });
        loan.base.extend(lp.base.iter().copied());
        loan.behind.extend(lp.behind.iter().copied());
        // A loop's passes may reach the place through different loans: the path covers each.
        join_into(&mut loan.path, &lp.path);
        // A loan does not refine itself, or it would never be its holder's own (`target_of`)
        // and its place would drop out of a write's.
        loan.via.extend(through);
        loan.also_below(&lp.below);
        loan.lend_instead(&lp);
        for s in self.passed_muts(ctx, flow, &site) {
            let past = &mut ctx.nodes.loans.get_mut(&l).expect("a loan just taken").past;
            if !past.contains(&s) {
                past.push(s);
            }
        }
        // R-Loan clause 14 [from Rust: E0502, `&mut w` or `&w` beside a borrow through `*w`]:
        // a loan lends too what the `&mut`s held at its place point to, so it ends the loans
        // taken through them as code writing through them does, a shared one only the exclusive
        // ones (`held_mut_ends_loans`). A closure's capture of a local is such a borrow where the
        // literal becomes a value (a generic `F: Fn` argument's struct, surface.md §10). An
        // operand of a call or perform is the callee's, which the call judges (clauses 16, 17:
        // `activate_operands`, `handed`).
        let lent = match site {
            LoanSite::Borrow(_, p) => self.pure_place(ctx, p).map(|pp| pp.ty.into_owned()),
            LoanSite::Copy(_, c) => match self.pure_place(ctx, c).map(|pp| pp.ty.into_owned()) {
                Some(Ty::Borrow(_, t, _)) => Some(*t),
                _ => None,
            },
            LoanSite::Result(_) | LoanSite::Binder(_) => None,
        };
        let operand = (ctx.call_args.get(&e.id)).is_some_and(|u| u.reserved);
        let behind = !operand && lent.is_some_and(|t| self.has_mut_borrow(&t));
        // A shared loan freezes what the `&mut`s at its place point to (R-Loan clause 14), its
        // `behind`, kept apart from the place (clause 21).
        if behind && !excl {
            let more = self.behind_mut(ctx, flow, &lp.base);
            let loan = ctx.nodes.loans.get_mut(&l).expect("a loan just taken");
            loan.behind.extend(more.difference(&loan.base));
        }
        let closure = self.closure_captures.contains(&e.id);
        let held_end = |shared| HeldEnd {
            borrow: site.name(),
            holder: site.place(),
            shared,
            closure,
        };
        if excl && !reserved {
            // What still holds the loan a loop's last pass took here (`LoanAt::Last`) holds an
            // ended loan, unless this take goes through it, or is the value a store puts where
            // alone the last one is held (`t.m = &mut z`). The instance's own of
            // `bytes_storage`'s operand is taken again by the operand (`lend_to_region`).
            let mut keep = ctx.gone_through(&lp.through);
            keep.extend(ctx.nodes.loans[&l].lent.map(|_| l));
            if let Some((_, held)) = self.replacing.as_ref().filter(|(at, _)| *at == e.id)
                && let Some(&last) = ctx.nodes.loan_sites.get(&LoanAt::Last(l))
                && flow.origins.holders_of(last).all(|h| held.contains(&h))
            {
                keep.insert(last);
            }
            let end = || match (&site, recv) {
                (LoanSite::Copy(..), _) => LoanEnd::Use(print::expr(e)),
                (_, Some(r)) => LoanEnd::Receiver {
                    call: r.call_text(&site.name()),
                    recv: r.recv_text(&site.place()),
                    at: r.call,
                },
                _ => LoanEnd::Write(format!("`{}`", site.name())),
            };
            self.end_loans_as(ctx, flow, &lp, &keep, (end, e.span));
            if behind {
                let end = held_end(false);
                self.held_mut_ends_loans(ctx, flow, (&lp, &keep), (end, e.span));
            }
        }
        if !excl {
            let end = match recv {
                Some(r) => LoanEnd::Shared {
                    borrow: r.call_text(&site.name()),
                    place: r.recv_text(&site.place()),
                    call: Some(r.call),
                    closure,
                },
                None => LoanEnd::Shared {
                    borrow: site.name(),
                    place: site.place(),
                    call: None,
                    closure,
                },
            };
            self.shared_ends_exclusive(ctx, flow, &lp, (l, &BTreeSet::new()), end, e.span);
            // Exempt as there: the loans it is reached through and the two-phase operands.
            if behind && !ctx.unfrozen_state(&lp) {
                let mut keep = ctx.reached_through(&lp, l);
                keep.extend(ctx.two_phase_loans());
                keep.insert(l);
                let end = held_end(true);
                self.held_mut_ends_loans(ctx, flow, (&lp, &keep), (end, e.span));
            }
        }
        l
    }

    /// The places of the `&mut`s borrow `site` goes through (`Loan::past`).
    fn passed_muts(&self, ctx: &Ctx, flow: &Flow, site: &LoanSite<'_>) -> Vec<Spot> {
        let (mut at, mut out) = (None, Vec::new());
        let mut pass = |b: &Expr| {
            let holds = (self.pure_place(ctx, b))
                .is_some_and(|p| matches!(&*p.ty, Ty::Borrow(Mutability::Mut, ..)));
            if let Some(lp) = holds.then(|| self.loan_place(ctx, flow, b)).flatten() {
                out.push(Spot {
                    base: lp.base,
                    path: lp.path,
                });
            }
        };
        match site {
            LoanSite::Borrow(_, p) => at = Some(*p),
            LoanSite::Copy(_, c) => {
                pass(c);
                at = Some(*c);
            }
            LoanSite::Result(_) | LoanSite::Binder(_) => {}
        }
        while let Some(p) = at {
            at = match &p.kind {
                ExprKind::Deref(b, _) | ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => {
                    pass(b);
                    Some(b)
                }
                _ => None,
            };
        }
        out
    }

    /// R-Loan clause 32: what one storage reaches, through its parts and the `&mut`s it holds,
    /// holds no exclusive loan of a place beside a live borrow taken through an `&mut` that place
    /// holds: code handed the storage writes by the one what the other borrows, and nothing says
    /// which part a write goes by. Asked of a value being made (`into` is `None`; `what` names
    /// it), whose `gained` are its parts' origins, and of storage `into` gains `gained`, but for
    /// the `&mut`s in the places it replaces, `written` (`at.cur = &mut (*at.cur).next`).
    /// Answers what it refuses, none where it reports nothing: a value made of this one is not
    /// asked of those loans again, and storage does not gain them.
    pub(super) fn held_beside(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        (into, written): (Option<usize>, &[Spot]),
        gained: &BTreeSet<usize>,
        what: impl FnOnce() -> String,
        span: Span,
    ) -> BTreeSet<usize> {
        let loans = &ctx.nodes.loans;
        if (loans.values()).all(|l| l.past.is_empty() && (l.excl || l.behind.is_empty())) {
            return BTreeSet::new();
        }
        let above = |l: usize| {
            let (mut seen, mut work) = (BTreeSet::from([l]), vec![l]);
            while let Some(l) = work.pop() {
                let via = loans.get(&l).into_iter().flat_map(|loan| &loan.via);
                work.extend(via.copied().filter(|&v| seen.insert(v)));
            }
            seen
        };
        let taken = |of: &BTreeSet<usize>| -> BTreeSet<usize> {
            (of.iter().copied())
                .filter(|l| loans.get(l).is_some_and(|loan| loan.repoint.is_none()))
                .collect()
        };
        // A shared loan of a place holding `&mut`s freezes what they point to: what holds it may
        // borrow through them (`get(&s.w)`). One past a handle is a shared borrow (W-Type clause
        // 15).
        let tps = self.scope.tparams.tps();
        let writes = |x: &usize| (ctx.stood_ty(*x)).is_none_or(|t| self.idx.owned_mut_with(t, tps));
        let past = |of: &BTreeSet<usize>| -> Vec<Spot> {
            (of.iter().filter_map(|l| loans.get(l)))
                .flat_map(|loan| {
                    let itself =
                        !loan.excl && !loan.behind.is_empty() && loan.base.iter().any(writes);
                    (loan.past.iter().cloned()).chain(itself.then(|| loan.spot()))
                })
                .collect()
        };
        // Of the locals a value depends on, it reaches those a loan held on the way lends, one
        // another there was taken through being that one's origin alone (`q = &mut *(*x).r`
        // reaches no `*x`).
        let behind = |from: BTreeSet<usize>| {
            let mut reached = self.mut_reach(ctx, flow, from.clone());
            let lent: BTreeSet<usize> = (reached.iter())
                .flat_map(|&x| {
                    let own = Vec::from_iter(taken(flow.origins(x)));
                    ctx.top_loans(&own).collect::<Vec<usize>>()
                })
                .flat_map(|l| loans[&l].base.iter().chain(&loans[&l].behind))
                .copied()
                .collect();
            reached.retain(|x| {
                let local = matches!(ctx.locals[*x].kind, LocalKind::Var(_));
                !local || from.contains(x) || lent.contains(x)
            });
            reached
        };
        let replaced = |s: &Spot| {
            (written.iter())
                .any(|w| w.base.len() == 1 && w.base == s.base && s.path.starts_with(&w.path))
        };
        // An element lies in what lends it.
        let lies_in = |s: &Spot, reached: &BTreeSet<usize>| {
            let (mut seen, mut work) = (s.base.clone(), Vec::from_iter(s.base.iter().copied()));
            while let Some(x) = work.pop() {
                let of = ctx.nodes.elements.get(&x).into_iter().flat_map(|r| &r.of);
                work.extend(of.copied().filter(|&o| seen.insert(o)));
            }
            !seen.is_disjoint(reached)
        };
        // What one was taken through, with what storage that a shared one lends holds: a borrow out
        // of `&c` may be one through the `&mut`s in `c`, or in what those point to (decision 17380).
        let through = |y: usize| {
            let mut seen = above(y);
            let mut work = Vec::from_iter(seen.iter().copied());
            while let Some(l) = work.pop() {
                let Some(loan) = loans.get(&l).filter(|l| !l.excl && !l.behind.is_empty()) else {
                    continue;
                };
                for x in loan.base.iter().chain(&loan.behind) {
                    for l in taken(flow.origins(*x)) {
                        let new = above(l).into_iter().filter(|&l| seen.insert(l));
                        work.extend(Vec::from_iter(new));
                    }
                }
            }
            seen
        };
        let gained = taken(gained);
        // Most stores bring neither a borrow taken through an `&mut` nor one of a place holding
        // some: only then is any reach walked.
        let passed: Vec<(usize, Vec<Spot>)> = (gained.iter())
            .map(|&y| (y, past(&through(y))))
            .filter_map(|(y, mut past)| {
                past.retain(|s| !replaced(s));
                (!past.is_empty()).then_some((y, past))
            })
            .collect();
        // One of a place that holds an `&mut` itself, whatever lies beside it (`&mut s.seen`).
        let holds = |x: &usize, path: &[Step]| {
            let at = ctx.stood_ty(*x).and_then(|t| self.ty_at_path(t, path));
            writes(x) && at.is_none_or(|t| self.idx.owned_mut_with(&t, tps))
        };
        let excl: Vec<usize> = (gained.iter().copied())
            .filter(|x| {
                let loan = &loans[x];
                loan.excl && loan.base.iter().any(|b| holds(b, &loan.path))
            })
            .collect();
        if passed.is_empty() && excl.is_empty() {
            return BTreeSet::new();
        }
        // Storage that gains, with each that reaches it.
        let holders: Vec<(usize, BTreeSet<usize>)> = match into {
            Some(h) => (0..ctx.locals.len())
                .filter(|&x| x == h || !flow.origins(x).is_empty() && self.holds_mut(ctx, flow, x))
                .map(|x| (x, behind(BTreeSet::from([x]))))
                .filter(|(_, reached)| reached.contains(&h))
                .collect(),
            None => Vec::new(),
        };
        let itself = passed.iter().find_map(|(y, past)| {
            let holder = holders.iter().find(|(h, reached)| {
                // A pointer that is all its holder holds is beside nothing (`first(j, d)`).
                let pointer = matches!(ctx.locals[*h].ty(), Ty::Borrow(..));
                let alone =
                    |s: &Spot| pointer && s.path.is_empty() && s.base == BTreeSet::from([*h]);
                (past.iter()).any(|s| !alone(s) && lies_in(s, reached))
            })?;
            Some((holder.0, *y))
        });
        let mut beside: BTreeSet<usize> = gained.clone();
        for (_, reached) in &holders {
            beside.extend(reached.iter().flat_map(|&x| taken(flow.origins(x))));
        }
        let meets = |&x: &usize| {
            let (loan, own) = (&loans[&x], above(x));
            let mut reached = behind(loan.base.clone());
            reached.retain(|n| !loan.base.contains(n));
            let mut by = beside.clone();
            by.extend(reached.iter().flat_map(|&n| taken(flow.origins(n))));
            by.into_iter().find(|&y| {
                let up = above(y);
                let up: BTreeSet<usize> = up.difference(&own).copied().collect();
                !above(y).contains(&x)
                    && past(&up).into_iter().any(|s| {
                        let at = LoanPlace {
                            base: s.base.clone(),
                            path: s.path.clone(),
                            ..LoanPlace::default()
                        };
                        // In one storage the paths say whether the two meet (`(&e.key, &mut e.value)`).
                        match s.base.is_disjoint(&loan.base) {
                            true => lies_in(&s, &reached) || self.places_meet(ctx, flow, loan, &at),
                            false => self.places_meet(ctx, flow, loan, &at),
                        }
                    })
            })
        };
        let met: BTreeMap<usize, usize> = (excl.iter())
            .filter_map(|x| Some((*x, meets(x)?)))
            .collect();
        let note = |span, msg: &str| Note {
            span,
            msg: msg.to_string(),
            surface: None,
        };
        let (msg, notes) = if let Some((x, y)) = met.first_key_value() {
            let (x, y) = (&loans[x], &loans[y]);
            let msg = format!(
                "{} holds `{}` beside `{}`, which borrows what that `&mut` reaches too: keep the two apart (an index in place of the borrow, or the borrow in a local), and borrow through the `&mut` where the borrow is needed",
                what(),
                x.what,
                y.what
            );
            let notes = vec![
                note(x.span, "the `&mut` borrow is taken here"),
                note(y.span, "and the other here"),
            ];
            (msg, notes)
        } else if let Some((h, l)) = itself {
            let y = &loans[&l];
            let msg = format!(
                "`{}` comes to hold `{}`, borrowed through an `&mut` it reaches itself: keep the two apart (an index in place of the borrow, or the borrow in a local), and borrow through the `&mut` where the borrow is needed",
                ctx.locals[h].label(),
                y.what
            );
            (msg, vec![note(y.span, "the borrow is taken here")])
        } else {
            return BTreeSet::new();
        };
        self.err_noted(Rule::Loan, span, msg, notes);
        (met.into_keys()).chain(itself.map(|(_, l)| l)).collect()
    }

    /// R-Loan clause 14: a loan of place `lp` lends too what the `&mut`s held there point to, so
    /// taking it ends the loans of the places they lend (`writer_ends_loans_as`), a shared one
    /// only the exclusive ones, but `keep` and what the storage holds itself ("that the value
    /// does not hold itself").
    /// Not an `&mut` the place is reached through (`(*e).v` of `e = &mut …`: `e`'s loan, and
    /// what it refines, lends the place itself), nor a loan of that storage, nor one behind a
    /// shared borrow held there, which writes nothing (W-Type clause 15). Of the rest, the places
    /// of the loans no other of them refines, as a value use's (`moved_ends_reborrows`):
    /// `wx = &mut (*w).x` lends `x` alone.
    fn held_mut_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (lp, keep): (&LoanPlace, &BTreeSet<usize>),
        (end, span): (HeldEnd, Span),
    ) {
        let own: BTreeSet<usize> = (lp.base.iter())
            .flat_map(|&b| flow.origins(b).iter().copied())
            .collect();
        let held = ctx.handed_loans(flow, std::slice::from_ref(&own));
        // The loans the place is reached through, and what they refine, but those the storage
        // holds (`*ww` is reached through `ww`'s loan and the `&mut o` that `w` holds).
        let mut reached = BTreeSet::new();
        let mut work: Vec<usize> = lp.through.iter().copied().collect();
        while let Some(l) = work.pop() {
            if reached.insert(l)
                && let Some(loan) = ctx.nodes.loans.get(&l)
            {
                work.extend(loan.via.iter().copied());
            }
        }
        reached.retain(|l| !held.contains(l));
        // What a shared borrow held there reaches, and the storage it lends.
        let frozen: BTreeSet<usize> = (held.iter())
            .filter_map(|l| ctx.nodes.loans.get(l).filter(|loan| !loan.excl))
            .flat_map(|loan| loan.base.iter().copied())
            .flat_map(|b| flow.reach(flow.origins(b)).into_iter().chain([b]))
            .collect();
        let excl: BTreeSet<usize> = (ctx.exclusive_loans(flow, &own).into_iter())
            .filter(|l| {
                let loan = &ctx.nodes.loans[l];
                !reached.contains(l)
                    && !frozen.contains(l)
                    && loan.base.is_disjoint(&lp.base)
                    && !self.places_meet(ctx, flow, loan, lp)
            })
            .collect();
        let above: BTreeSet<usize> = (excl.iter())
            .flat_map(|l| ctx.nodes.loans[l].via.iter().copied())
            .filter(|a| excl.contains(a))
            .collect();
        let direct: BTreeSet<usize> = excl.difference(&above).copied().collect();
        let mut keep: BTreeSet<usize> = keep.union(&held).copied().collect();
        // A shared one ends only the exclusive loans there.
        if end.shared {
            let shared = (flow.origins.held_loans())
                .filter(|x| ctx.nodes.loans.get(x).is_some_and(|loan| !loan.excl));
            keep.extend(shared);
        }
        // Nor is the storage the place lies in, which the loans it is reached through lend,
        // behind it, nor what a shared borrow held there reaches.
        let around: BTreeSet<usize> = (reached.iter())
            .filter_map(|l| ctx.nodes.loans.get(l))
            .flat_map(|l| l.base.iter().copied())
            .collect();
        let written: BTreeSet<usize> = (self.behind_mut(ctx, flow, &lp.base).into_iter())
            .filter(|x| !around.contains(x) && !frozen.contains(x))
            .collect();
        let via = direct.clone();
        let end = || LoanEnd::Behind {
            borrow: end.borrow.clone(),
            holder: end.holder.clone(),
            shared: end.shared,
            closure: end.closure,
            via: via.clone(),
        };
        self.writer_ends_loans_as(ctx, flow, (direct, &written, &keep), (end, span));
    }

    /// R-Loan clause 23: shared borrow `e` of a `place` in handler state, whose storage lends
    /// no loan that freezes what the `&mut`s held there point to (apart from what its fields
    /// borrow), reborrows that through them: it takes a shared loan of the place a write
    /// through them lands on (`held_mut_target`, the write's own resolver), taken through their
    /// exclusive loans and the borrow's own loan `own`. So a write through them in another
    /// clause or by a callee ends it (clause 15), as a use of what holds one of those `&mut`s
    /// but a read or a reborrow does (clause 14), and it ends the exclusive loans of that place
    /// it is not taken through. Past a handle no `&mut` is written (W-Type clause 15).
    fn behind_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        place: &Expr,
        own: Option<usize>,
    ) -> Option<usize> {
        let mut tp = self.held_mut_target(ctx, flow, place)?;
        let what = borrow_text(false, place);
        let l = ctx.loan_node(LoanAt::Behind(e.id), || what.clone());
        tp.through.extend(own);
        tp.through.remove(&l);
        let loan = ctx.nodes.loans.entry(l).or_insert_with(|| Loan {
            excl: false,
            base: BTreeSet::new(),
            behind: BTreeSet::new(),
            path: tp.path.clone(),
            via: BTreeSet::new(),
            past: Vec::new(),
            may: BTreeMap::new(),
            below: tp.below.clone(),
            what: what.clone(),
            span: e.span,
            lent: None,
            holder: false,
            repoint: None,
            recv: None,
            unplaced: false,
        });
        loan.base.extend(tp.base.iter().copied());
        loan.behind.extend(tp.behind.iter().copied());
        join_into(&mut loan.path, &tp.path);
        loan.via.extend(tp.through.iter().copied());
        loan.also_below(&tp.below);
        loan.lend_instead(&tp);
        let end = LoanEnd::Shared {
            borrow: what,
            place: print::expr(place),
            call: None,
            closure: false,
        };
        self.shared_ends_exclusive(ctx, flow, &tp, (l, &BTreeSet::new()), end, e.span);
        Some(l)
    }

    /// Where a write through an `&mut` held at or below `place`, in the handler's state, lands
    /// (`behind_loan`): as `borrow_target` resolves one through a field of `self` (what its
    /// fields borrow, `*self`), and through no field (drop glue's `self` whole) in `*self` at a
    /// path no loan knows. `None` where `place` is no pure place (one through a reflected field
    /// `x.[f]`), where its type reaches no `&mut`, where it lies past a handle, which no `&mut`
    /// held there writes (W-Type clause 15), where it is not in the state, or where the write
    /// lands on no storage an `&mut` made outside a handle points to.
    fn held_mut_target(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<LoanPlace> {
        let t = self.pure_place(ctx, place)?.ty.into_owned();
        if !self.has_mut_borrow(&t)
            || self.handle_held(ctx, place)
            || !walk::self_rooted(place)
            || ctx.self_state.is_none()
        {
            return None;
        }
        let mut f = place;
        while walk::self_field(f).is_none() {
            match &f.kind {
                ExprKind::Field(b, _) | ExprKind::Deref(b, _) => f = b,
                _ => break,
            }
        }
        let tp = match walk::self_field(f) {
            Some(_) => {
                let held = self.loan_place(ctx, flow, f)?;
                self.borrow_target(ctx, flow, f, held)
            }
            None => LoanPlace {
                base: ctx.self_deps.into_iter().collect(),
                ..LoanPlace::somewhere()
            },
        };
        ctx.made_outside(tp)
    }

    /// R-Loan clause 14, both ways [from Rust NLL, RFC 2094]: shared loan `l` of place `lp`,
    /// just taken (by `&p`, `match &p`, a by-borrow payload binder, a call result lending
    /// shared, an element range), ends every live exclusive loan of an overlapping place, as a
    /// write does, so an `&mut` and a shared borrow of one place are never both used. Exempt:
    /// - the loans `lp` is reached through (`reached_through`): `&*m` keeps `m`'s loan;
    /// - the `&mut` operands of a call or built-in still checking its operands
    ///   (`two_phase_loans`, clause 16): `v.push(v.len())`;
    /// - handler state a `shared` receiver's clause borrows (`unfrozen_state`, clause 4);
    /// - what a closure's capture may have been given, or not (`Loan::repoint`): a write through
    ///   the capture ends `l` instead (`ended_by`);
    /// - `spared`, what the storage that keeps `l` held already (`kept_operands`).
    ///
    /// Two more never reach here, by construction: an instance's region loan
    /// (`lend_to_region`), its own hold of the bytes; and storage past a handle, which
    /// `loan_place` gives no loan (clause 24).
    fn shared_ends_exclusive(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        lp: &LoanPlace,
        (l, spared): (usize, &BTreeSet<usize>),
        end: LoanEnd,
        span: Span,
    ) {
        if ctx.unfrozen_state(lp) {
            return;
        }
        let mut keep = ctx.reached_through(lp, l);
        keep.extend(spared);
        keep.extend(ctx.two_phase_loans());
        let given = instead(lp);
        let ended: Vec<(usize, Option<usize>)> = (flow.origins.held_loans())
            .filter(|&x| !keep.contains(&x))
            .filter_map(|x| {
                let ln = ctx
                    .nodes
                    .loans
                    .get(&x)
                    .filter(|ln| ln.excl && ln.repoint.is_none())?;
                if flow.parted(x, lp.route.as_ref()) {
                    return None;
                }
                if self.places_meet(ctx, flow, ln, lp) {
                    return Some((x, None));
                }
                let by = (given.iter()).find(|(_, at)| self.places_meet(ctx, flow, ln, at));
                let of = || self.lends_instead(ctx, flow, ln, lp);
                by.map(|&(g, _)| g).or_else(of).map(|g| (x, Some(g)))
            })
            .collect();
        for (x, given) in ended {
            self.end_loan(ctx, flow, (x, given), &end, span);
        }
    }

    /// R-Loan clause 14 [from Rust NLL, RFC 2094]: a value holding `origins` is used other
    /// than by a read or a reborrow through it (copied or moved out of its place into a block, a
    /// struct, a `let`, a closure, a handle; a call operand is its footprint's): every loan
    /// taken through an exclusive loan it holds (a reborrow of what that `&mut` points to) ends
    /// but those the value holds itself, wherever the value then goes, and those taken by another
    /// route from the value it was read out of (`route`). `what` names the value.
    pub(super) fn moved_ends_reborrows(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (origins, route): (&BTreeSet<usize>, Option<&Route>),
        what: impl FnOnce() -> String,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        let reach = flow.reach(origins);
        let excl: BTreeSet<usize> = (reach.iter().copied())
            .filter(|x| ctx.nodes.loans.get(x).is_some_and(|l| l.excl))
            .collect();
        if excl.is_empty() {
            return;
        }
        // The value holds the place of each of its exclusive loans no other of them refines;
        // through the loans those refine (a `match &mut s`'s, below a payload binder's) only
        // reborrows of an overlapping path are made through what it holds.
        let above: BTreeSet<usize> = (excl.iter())
            .flat_map(|l| ctx.nodes.loans[l].via.iter().copied())
            .filter(|a| excl.contains(a))
            .collect();
        let direct: Vec<LoanPlace> = (excl.iter())
            .filter(|l| !above.contains(l))
            .map(|l| ctx.nodes.loans[l].place())
            .collect();
        let ended: Vec<usize> = (flow.origins.held_loans())
            .filter(|&x| !reach.contains(&x) && !flow.parted(x, route))
            .filter(|x| {
                (ctx.nodes.loans.get(x)).is_some_and(|l| {
                    (l.via.iter()).any(|v| excl.contains(v) && !above.contains(v))
                        || (!l.via.is_disjoint(&above)
                            && direct.iter().any(|d| self.places_meet(ctx, flow, l, d)))
                })
            })
            .collect();
        if ended.is_empty() {
            return;
        }
        let end = LoanEnd::Use(what());
        for x in ended {
            self.end_loan(ctx, flow, (x, None), &end, span);
        }
    }

    /// R-Loan clause 14 at a place read as a value (`x`, `h.f`, `*r`): a value holding an
    /// `&mut` without being one (`has_mut_borrow`) ends the reborrows made through its
    /// exclusive loans (`moved_ends_reborrows`), unless it is a call operand the callee's
    /// footprint judges (`footed`), where only what the callee writes through it ends anything.
    /// A copy of an `&mut` is a reborrow through it instead (`copy_reborrow`).
    pub(super) fn value_use_ends_reborrows(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        info: &ExprInfo,
    ) {
        if ctx.call_args.get(&e.id).is_some_and(|u| u.footed)
            || matches!(info.ty, Ty::Borrow(Mutability::Mut, ..))
            || !self.has_mut_borrow(&info.ty)
        {
            return;
        }
        let route = (!flow.routes.is_empty())
            .then(|| self.route(ctx, flow, e))
            .flatten();
        let from = (&info.origins, route.as_ref());
        self.moved_ends_reborrows(ctx, flow, from, || print::expr(e), e.span);
        self.received_ends_reborrows(ctx, flow, e, info);
    }

    /// `moved_ends_reborrows` for the `&mut`s the unit received among what `info`, the value read
    /// out of place `e`, holds: no loan here stands for one, so what was taken through it is
    /// each loan of the storage it points to that no exclusive loan of the value lends. The
    /// operands of a call still checking them (`two_phase_loans`) are its handing check's, which
    /// tells the pair and why the two meet. A type parameter's `&mut` is none this code can
    /// borrow through: what a call lent the value for depends on the value itself (R-Escape).
    fn received_ends_reborrows(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        info: &ExprInfo,
    ) {
        if ctx.nodes.loans.is_empty() || !info.origins.iter().any(|&x| ctx.received_mut(x)) {
            return;
        }
        let mut held = Vec::new();
        self.borrow_positions(&info.ty, &mut held);
        if !held.iter().any(|t| self.has_mut_borrow(t)) {
            return;
        }
        let mut own = ctx.handed_loans(flow, std::slice::from_ref(&info.origins));
        let lent: BTreeSet<usize> = (own.iter())
            .filter_map(|l| ctx.nodes.loans.get(l).filter(|loan| loan.excl))
            .flat_map(|loan| loan.base.iter().copied())
            .collect();
        let ws = (Grain::Nodes, Writes::Places);
        let base: BTreeSet<usize> = (self
            .value_writes(ctx, flow, (&None, &info.ty, &info.origins), ws)
            .named()
            .into_iter())
        .filter(|x| ctx.received_mut(*x) && !lent.contains(x))
        .collect();
        if base.is_empty() {
            return;
        }
        let lp = LoanPlace {
            base,
            ..LoanPlace::default()
        };
        own.extend(ctx.two_phase_loans());
        let end = || LoanEnd::Use(print::expr(e));
        self.end_loans_as(ctx, flow, &lp, &own, (end, e.span));
    }

    /// R-Loan clause 14 (design decision 86) [from Rust: an `&mut` is moved or implicitly
    /// reborrowed, never copied]: a value read of an `&mut` out of place `e` is the reborrow
    /// `&mut *e` (`reborrow_copy`), `&*e` where a shared borrow is expected (`exp`); one of a
    /// `copy` value holding `&mut`s reborrows through them (`holder_copy`). The value gains
    /// that loan, taken through the loans `e` holds, so a later write or `&mut` through `e`
    /// ends it (clause 15), as it ends any loan taken through `e`, and the copy ends what it
    /// overlaps and is not taken through, as `&mut *e` written there would. A call operand's is
    /// reserved until the call activates it (clause 16).
    pub(super) fn copy_reborrow(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (e, exp): (&Expr, Option<&Ty>),
        info: &mut ExprInfo,
    ) {
        let Some(holder) = self.copied_mut(&info.ty) else {
            return;
        };
        // A value holding an ended loan is reported where it is read (`report_ended_loan`):
        // its copy is that report's use, and takes no loan of its own (clause 22).
        if (flow.reach(&info.origins).iter()).any(|&o| ctx.ended_loan(o).is_some()) {
            return;
        }
        let l = match holder {
            true => self.holder_copy(ctx, flow, e),
            false => {
                let shared = matches!(exp, Some(Ty::Borrow(Mutability::Shared, ..)));
                self.reborrow_copy(ctx, flow, e, !shared)
            }
        };
        info.origins.extend(l);
        if let Some(l) = l {
            ctx.told_by(l, &mut info.origins);
        }
    }

    /// Whether a value read of type `ty` copies an `&mut` (`copy_reborrow`): `Some(false)` for
    /// an `&mut`, `Some(true)` for a `copy` value holding `&mut`s without being one, `None`
    /// for any other.
    fn copied_mut(&self, ty: &Ty) -> Option<bool> {
        match ty {
            Ty::Borrow(Mutability::Mut, ..) => Some(false),
            Ty::Borrow(..) | Ty::Fn(_) => None,
            t => (self.is_copy(t) && self.has_mut_borrow(t)).then_some(true),
        }
    }

    /// `copy_reborrow` of a value read out of place `e` that holds `&mut`s without being one (a
    /// `copy` struct, an enum, an array): an exclusive loan of the storage they point to
    /// (`copied_storage`), taken through the exclusive loans `e`'s storage holds, which a later
    /// write through `e` ends. Each `&mut` of the copy leads somewhere below what those loans share
    /// (`shared_path`), at no path that the one loan of them all says.
    fn holder_copy(&mut self, ctx: &mut Ctx, flow: &mut Flow, e: &Expr) -> Option<usize> {
        let lp = self.loan_place(ctx, flow, e)?;
        let behind = self.copied_storage(ctx, flow, &lp.base);
        if behind.is_empty() {
            return None;
        }
        // The copy's `&mut`s are those the holder copied still holds.
        let from = Spot {
            base: lp.base.clone(),
            path: lp.path.clone(),
        };
        let mut through = lp.through;
        through.extend(
            (lp.base.iter())
                .flat_map(|&b| flow.reach(flow.origins(b)))
                .filter(|x| ctx.nodes.loans.get(x).is_some_and(|l| l.excl)),
        );
        let site = LoanSite::Copy(true, e);
        let l = ctx.loan_node(LoanAt::Borrow(e.id), || site.name());
        let path = ctx.shared_path(through.iter().filter(|&&x| x != l), &behind);
        let reserved = ctx.copy_reserved(e);
        let loan = ctx.nodes.loans.entry(l).or_insert_with(|| Loan {
            excl: true,
            base: BTreeSet::new(),
            behind: BTreeSet::new(),
            path: path.clone(),
            via: BTreeSet::new(),
            past: Vec::new(),
            may: BTreeMap::new(),
            below: Vec::new(),
            what: site.name(),
            span: e.span,
            lent: None,
            holder: false,
            repoint: None,
            recv: None,
            unplaced: false,
        });
        join_into(&mut loan.path, &path);
        loan.base.extend(behind.iter().copied());
        loan.via.extend(through.iter().copied().filter(|&x| x != l));
        if !loan.past.contains(&from) {
            loan.past.push(from);
        }
        let lp = LoanPlace {
            base: behind,
            may: ctx.given_whole(&through),
            through,
            path,
            ..LoanPlace::default()
        };
        (ctx.nodes.loans.get_mut(&l).expect("a loan just taken")).lend_instead(&lp);
        if !reserved {
            // As in `place_loan`: the last pass's loan of this copy ends.
            let keep = ctx.gone_through(&lp.through);
            let end = || LoanEnd::Use(print::expr(e));
            self.end_loans_as(ctx, flow, &lp, &keep, (end, e.span));
        }
        Some(l)
    }

    /// The storage a copy of the holder in storage `base` reborrows through its `&mut`s
    /// (`holder_copy`): what they point to (`behind_mut`), of which a local only where an
    /// exclusive loan held there lends it, as an `&mut`'s own loan is where it points
    /// (`target_of`). A borrowing capture a closure's body reads may also hold borrows of the
    /// other captures, alternatives no loan lends (`check_closure`): a copy of an
    /// `Option<&mut Int>` there reborrows the storage its loans lend, or the storage no loan
    /// lends that it points to (handler state an op result borrows), not a capture beside it.
    fn copied_storage(&self, ctx: &Ctx, flow: &Flow, base: &BTreeSet<usize>) -> BTreeSet<usize> {
        let behind = self.behind_mut(ctx, flow, base);
        let excl = |x: &usize| ctx.nodes.loans.get(x).is_some_and(|l| l.excl);
        let lent: BTreeSet<usize> = (base.iter().chain(&behind))
            .flat_map(|&y| flow.reach(flow.origins(y)))
            .filter(excl)
            .flat_map(|l| ctx.nodes.loans[&l].base.iter().copied())
            .collect();
        // Of a literal, nor what only its fields that hold no `&mut` lead to.
        let of = |muts: bool| -> BTreeSet<usize> {
            (base.iter().filter_map(|b| ctx.literal_lets.get(b)))
                .flat_map(|parts| parts.iter().filter(|p| p.muts == muts))
                .flat_map(|p| flow.reach(&p.held))
                .collect()
        };
        let (shared, muts) = (of(false), of(true));
        (behind.into_iter())
            .filter(|x| !matches!(ctx.locals[*x].kind, LocalKind::Var(_)) || lent.contains(x))
            .filter(|x| !shared.contains(x) || muts.contains(x))
            .collect()
    }

    /// `copy_reborrow` of the `&mut` at place `e`: the loan of `&mut *e` (`&*e` where `excl` is
    /// false), named by `e`'s site.
    fn reborrow_copy(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        excl: bool,
    ) -> Option<usize> {
        let reserved = ctx.copy_reserved(e);
        let lp = self.deref_place(ctx, flow, e)?;
        let site = LoanSite::Copy(excl, e);
        Some(self.place_loan(ctx, flow, (e, site), lp, excl, reserved))
    }

    /// Payload binder `at`, named `name`, of variant `variant`, whose `match` took loan `of` of
    /// its scrutinee: a loan of that place on the payload's path, refining `of` (*Exclusivity*:
    /// a payload is a field of the variant). It is taken with `of` and ends nothing `of` left.
    pub(super) fn binder_loan(
        &mut self,
        ctx: &mut Ctx,
        (at, name): (LoanAt, &str),
        variant: &str,
        of: usize,
    ) -> usize {
        let LoanAt::Binder { binder, .. } = at else {
            unreachable!("a binder loan is taken at a binder")
        };
        let mut path = ctx.nodes.loans[&of].path.clone();
        path.push(Step::Payload(variant.into(), binder));
        let l = ctx.loan_node(at, || name.to_string());
        ctx.refining_loan((l, of), path)
    }

    /// R-Loan: the result of call or perform `e`, of type `ty`, holding `origins`, lends a place
    /// below the ones its own loans lend (an argument's, what an instance's fields borrow), at a
    /// path the callee chose: it gains a loan of that place with an unknown step, refining those
    /// loans (`result_sources`), so a field read through it is no known path. Below an exclusive
    /// loan's place lies what the `&mut`s held there point to too (`behind_mut`), which the
    /// callee may reach through them and hand out, or a write through the result may reach: the
    /// loan covers that storage whole, as its `behind`, which no write through the result lands
    /// on directly (a cursor's item writes an element, never the collection's shape). A shared
    /// loan's `behind` lies outside its place (`place_loan`): the result refining it keeps it as
    /// such, never in its place, which would move where a read-out through the result lands
    /// (`lock_payload`).
    /// Not where that loan is the element range the call lends (`lent`), which is the place.
    /// A result borrowing an instance's state reborrows through the `&mut`s that state holds
    /// (R-Loan clause 21): it refines their loans too, so a use of what they were taken from (an
    /// `&mut` handed to the instance's constructor, then written through) ends it. A result
    /// reaching `self`'s state that no loan of a `self` path among its own lent it reached it
    /// through a capability standing for the own instance (`finally`'s, R-Loan clause 6, used
    /// or handed on): it borrows that state at a path no loan knows (clause 3), so its loan
    /// lends `self`'s storage whole, and a write of any `self` path ends it (clause 15).
    pub(super) fn result_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (e, ty, lent): (&Expr, &Ty, Option<usize>),
        origins: &mut BTreeSet<usize>,
    ) {
        let own_state = ctx.self_state.filter(|s| origins.contains(s));
        if ctx.nodes.loans.is_empty() && own_state.is_none() {
            return;
        }
        let at = LoanAt::Result(e.id);
        let mine = ctx.nodes.loan_sites.get(&at).copied();
        let below = ctx.contents(flow, origins);
        let held: BTreeSet<usize> = (origins.iter())
            .filter(|&&x| ctx.locals[x].kind == LocalKind::State && !below.contains(&x))
            .flat_map(|&s| flow.reach(flow.origins(s)))
            .collect();
        let own: Vec<usize> = (ctx.own_loans(flow, origins).into_iter())
            .chain(ctx.own_exclusive(flow, &held))
            .filter(|&l| Some(l) != mine)
            .collect::<BTreeSet<usize>>()
            .into_iter()
            .collect();
        let srcs = ctx.result_sources(&own);
        let state = own_state.filter(|s| {
            !below.contains(s) && !own.iter().any(|l| ctx.nodes.loans[l].base.contains(s))
        });
        if let Some(l) = lent.filter(|l| srcs.contains(l)) {
            self.forgets(ctx, (l, mine), e);
            return;
        }
        if srcs.is_empty() && state.is_none() {
            return;
        }
        let l = ctx.loan_node(at, || print::expr(e));
        // A shared result lends shared whatever it refines: nothing writes through it. One
        // lending `self`'s state is exclusive where its type writes, as `&mut self.f` is.
        let excl = !self.lends_shared(ty)
            && (state.is_some() || srcs.iter().any(|s| ctx.nodes.loans[s].excl));
        let behinds: Vec<BTreeSet<usize>> = (srcs.iter())
            .map(|s| match ctx.nodes.loans[s].excl {
                true => self.behind_mut(ctx, flow, &ctx.nodes.loans[s].base),
                false => BTreeSet::new(),
            })
            .collect();
        // One loan's place, below which the callee chose a path; several places share none.
        let path = match &srcs[..] {
            [of] if behinds[0].is_empty() && state.is_none() => {
                let loan = &ctx.nodes.loans[of];
                let mut p = match loan.below.is_empty() {
                    true => known(&loan.path).to_vec(),
                    false => loan.path.clone(),
                };
                if p.last() != Some(&Step::Any) {
                    p.push(Step::Any);
                }
                p
            }
            _ => vec![Step::Any],
        };
        // The loan keeps the name of the one loan it refines as it is; else it is the result's
        // own borrow: of `self`'s state, of several places, or shared below an exclusive one
        // (`h.peeka(&z)`, `f(&mut q, &d)`, never `&z` or "the shared `&mut q`").
        let several = srcs.len() > 1 || state.is_some();
        let own_name = (several || srcs.iter().any(|s| ctx.nodes.loans[s].excl != excl))
            .then(|| result_text(e));
        for (&of, behind) in srcs.iter().zip(behinds) {
            // The callee may have borrowed through the `&mut`s held where the loan lends.
            let past = (!behind.is_empty()).then(|| ctx.nodes.loans[&of].spot());
            ctx.refining_loan((l, of), path.clone());
            let loan = ctx.nodes.loans.get_mut(&l).expect("a loan just taken");
            loan.past.extend(past.filter(|s| !loan.past.contains(s)));
            ctx.lends_behind(flow, (l, of), behind);
            let loan = ctx.nodes.loans.get_mut(&l).expect("a loan just taken");
            loan.excl = excl;
            loan.unplaced = true;
        }
        if let Some(s) = state {
            let loan = ctx.nodes.loans.entry(l).or_insert_with(|| Loan {
                excl,
                base: BTreeSet::new(),
                behind: BTreeSet::new(),
                path: path.clone(),
                via: BTreeSet::new(),
                past: Vec::new(),
                may: BTreeMap::new(),
                below: Vec::new(),
                what: result_text(e),
                span: e.span,
                lent: None,
                holder: false,
                repoint: None,
                recv: None,
                unplaced: false,
            });
            join_into(&mut loan.path, &path);
            loan.excl = excl;
            loan.below.clear();
            loan.base.insert(s);
        }
        if let Some(what) = own_name {
            let loan = ctx.nodes.loans.get_mut(&l).expect("a loan just taken");
            loan.what = what;
            loan.span = e.span;
            loan.recv = None;
        }
        // Somewhere below what one argument lends.
        let route = match &srcs[..] {
            [of] if state.is_none() && flow.origins.is_unheld(l) => {
                let of = *of;
                // Out of a local lent whole: in what that holds, or behind it.
                let mut lent = ctx.nodes.loans[&of].base.iter().copied();
                let holder = match (lent.next(), lent.next()) {
                    (Some(x), None) if matches!(ctx.locals[x].kind, LocalKind::Var(_)) => Some(x),
                    _ => None,
                };
                (flow.routes.get(&of).cloned()).or_else(|| self.way_behind(ctx, flow, holder?))
            }
            _ => None,
        };
        match route {
            Some(mut r) => {
                r.at.push(Step::Any);
                flow.routes.insert(l, r);
            }
            None => _ = flow.routes.remove(&l),
        }
        origins.insert(l);
    }

    /// R-Loan clause 16: an `&mut` operand of `args` whose loan the result `info` of call or
    /// perform `e` holds, or storage the call stored it in, is taken past the call, as a borrow of
    /// its place written there would be: shared where what holds it lends shared, else exclusive.
    /// While the call ran the loan was reserved, and its activation ends nothing where the
    /// callee's footprint writes nothing, so here it ends what that borrow would (clause 14), but
    /// what the result holds itself, and the shared borrows such storage held before.
    pub(super) fn kept_operands(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (e, args): (&Expr, &[Expr]),
        info: &ExprInfo,
    ) {
        let none = BTreeSet::new();
        let result = match self.carries_borrow(&info.ty) {
            true => &info.origins,
            false => &none,
        };
        // Storage holds the loan as the callee may have kept it, too (`kept_loan`).
        let kept: Vec<(usize, usize, Option<usize>, BTreeSet<usize>)> = (args.iter().enumerate())
            .filter_map(|(i, a)| {
                let at = LoanAt::Borrow(reserved_operand(a).id);
                let l = *ctx.nodes.loan_sites.get(&at)?;
                let excl = ctx.nodes.loans.get(&l).is_some_and(|loan| loan.excl);
                let below = ctx.nodes.loan_sites.get(&LoanAt::Kept(a.id)).copied();
                let stored: BTreeSet<usize> = ([l].into_iter().chain(below))
                    .flat_map(|l| flow.origins.holders_of(l))
                    .collect();
                let held = !stored.is_empty() || result.contains(&l);
                (excl && held).then_some((i, l, below, stored))
            })
            .collect();
        if kept.is_empty() {
            return;
        }
        let of_result = ctx.handed_loans(flow, std::slice::from_ref(result));
        for (i, l, below, stored) in kept {
            // Who may have stored it, for a report here and at a later use of the two.
            let by = (!stored.is_empty()).then(|| self.keeper(ctx, e, i));
            if let Some(by) = &by {
                for l in [l].into_iter().chain(below) {
                    ctx.nodes.kept_by.insert(l, by.clone());
                }
            }
            let mut own: BTreeSet<usize> = [l].into_iter().chain(below).collect();
            let mut shared = !result.contains(&l) || self.lends_shared(&info.ty);
            for h in stored {
                match ctx.stood_ty(h).is_some_and(|t| self.lends_shared(t)) {
                    true => own.extend(flow.origins(h).iter().copied()),
                    false => shared = false,
                }
            }
            let mut lp = ctx.nodes.loans[&l].place();
            lp.route = flow.routes.get(&l).cloned();
            let stored_by = by.is_some();
            let cause = match by {
                Some(by) => format!("the call of {by}"),
                None => format!("`{}`, which keeps the borrow it is given", result_text(e)),
            };
            if shared {
                let end = match stored_by {
                    true => LoanEnd::Write(cause),
                    false => LoanEnd::Shared {
                        borrow: result_text(e),
                        place: ctx.nodes.loans[&l].what.trim_start_matches("&mut ").into(),
                        call: None,
                        closure: false,
                    },
                };
                self.shared_ends_exclusive(ctx, flow, &lp, (l, &own), end, e.span);
            } else {
                let mut keep = ctx.gone_through(&lp.through);
                keep.extend(of_result.iter().chain(&own).copied());
                self.end_loans(ctx, flow, &lp, &keep, (cause, e.span));
            }
        }
    }

    /// Call or perform `e`, which may keep the borrow it is given as argument `i`: its callee,
    /// and the parameter where one is declared.
    fn keeper(&self, ctx: &Ctx, e: &Expr, i: usize) -> String {
        let (callee, param) = match &e.kind {
            ExprKind::Call { callee, .. } => (
                callee,
                (self
                    .idx
                    .callee(callee)
                    .filter(|_| ctx.lookup(callee).is_none()))
                .and_then(|f| f.params.get(i))
                .map(|p| &p.name),
            ),
            ExprKind::Perform { cap, op, .. } => (
                op,
                (match ctx.lookup(cap) {
                    Some(Binding::Cap(c)) => self.idx.effect_decl(&c.sig.effect),
                    _ => None,
                })
                .and_then(|d| d.ops.iter().find(|o| o.name == *op))
                .and_then(|o| o.params.get(i))
                .map(|p| &p.name),
            ),
            _ => unreachable!("only a call or a perform keeps an operand"),
        };
        match param {
            Some(p) => {
                format!("`{callee}`, which may keep the borrow its parameter `{p}` is given")
            }
            None => format!(
                "`{callee}`, which may keep the borrow of argument {}",
                i + 1
            ),
        }
    }

    /// Whether a value of type `ty` lends what its loans lend shared (`result_loan`): a shared
    /// borrow, or a value whose every borrow position (`borrow_positions`) is one, through
    /// none of which it writes (`Option<&&mut Int>`, a shared borrow of a handle holding an
    /// `&mut`); an `&mut`, a value holding one, or one whose borrows no position shows (a type
    /// parameter's value), lends exclusively.
    fn lends_shared(&self, ty: &Ty) -> bool {
        if let Ty::Borrow(m, ..) = ty {
            return !m.is_mut();
        }
        let mut positions = Vec::new();
        self.borrow_positions(ty, &mut positions);
        !positions.is_empty()
            && (positions.iter()).all(|p| matches!(p, Ty::Borrow(Mutability::Shared, ..)))
    }

    /// A call lending element range `e` (`-> &{v[lo..hi]} T`) gives its result a loan of that
    /// range, refining the loans of the argument it lends from, which `e` then no longer holds:
    /// a write to elements the facts keep apart from `e` ends neither. An exclusive range ends
    /// every loan of an overlapping place, as an `&mut` of it would; a shared one ends nothing
    /// the shared borrow it is lent through did not (decision 7340). A range of storage no loan
    /// lends takes its loan too when this code may write that storage through an `&mut`
    /// parameter, so a write of its elements ends it (R-Footprint clauses 6, 8); else `None`.
    pub(super) fn element_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: usize,
        excl: bool,
        what: String,
        span: Span,
    ) -> Option<usize> {
        let live = |x: &usize| ctx.locals[*x].kind == LocalKind::Loan;
        // The argument's own loans too: what it lends is read off its place (`&o.w`, `o` a
        // borrow), which holds only those it was taken through.
        let of = ctx.nodes.elements.get(&e).map(|r| &r.of);
        let via: BTreeSet<usize> = (flow.origins(e).iter().chain(of.into_iter().flatten()))
            .copied()
            .filter(live)
            .collect();
        let at = self.element_spots(ctx, e, &via);
        let starts = ctx.unplaced(&via);
        if let Some(r) = ctx.nodes.elements.get_mut(&e) {
            r.at = at.into();
            r.starts = starts;
        }
        // Without a loan to refine, only storage this code may write through an `&mut`
        // parameter needs one: a range of a shared parameter's referent lives as its node.
        let written = |pf: &ParamFoot| !pf.referents.is_disjoint(flow.origins(e));
        if via.is_empty() && !ctx.param_foots.iter().any(written) {
            return None;
        }
        let kept: BTreeSet<usize> = (flow.origins(e).iter().copied())
            .filter(|x| !live(x))
            .collect();
        flow.set_origins(&ctx.locals, e, kept);
        if let Some(r) = ctx.nodes.elements.get_mut(&e) {
            r.of.retain(|x| ctx.locals[*x].kind != LocalKind::Loan);
        }
        let l = ctx.locals.len();
        ctx.locals
            .push(LocalInfo::node(what.clone(), LocalKind::Loan, ctx.level));
        let base = BTreeSet::from([e]);
        // A shared one freezes what the `&mut`s its elements hold point to, as of any place
        // (clause 14).
        let behind = match excl {
            true => BTreeSet::new(),
            false => self.behind_mut(ctx, flow, &base),
        };
        // Somewhere below what the one loan it refines lends, as a call's result.
        let srcs = ctx.result_sources(&via.iter().copied().collect::<Vec<_>>());
        let route = match &srcs[..] {
            [of] => flow.routes.get(of).cloned().map(|mut r| {
                r.at.push(Step::Any);
                r
            }),
            _ => None,
        };
        let lp = LoanPlace {
            base,
            behind,
            path: Vec::new(),
            depth: None,
            may: ctx.given_whole(&via),
            below: Vec::new(),
            route: route.clone(),
            through: via,
            lent_by: Vec::new(),
        };
        if excl {
            let mut keep = ctx.gone_through(&lp.through);
            keep.insert(l);
            let cause = (format!("`{what}`"), span);
            self.end_loans(ctx, flow, &lp, &keep, cause);
        }
        if let Some(r) = route {
            flow.routes.insert(l, r);
        }
        ctx.nodes.loans.insert(l, lp.loan(excl, what, span, None));
        Some(l)
    }

    /// The range that call `e` lends by loan `l`, inside a loop that made node `site` for the
    /// call's result: `site` is the loan, of no place, that stands for the range where the pass
    /// forgets its bounds (`widen_iteration_elements`).
    fn forgets(&self, ctx: &mut Ctx, (l, site): (usize, Option<usize>), e: &Expr) {
        let Some(site) = site else { return };
        let of: Vec<usize> = (ctx.nodes.loans[&l].base.iter().copied())
            .filter(|&x| ctx.is_element(x))
            .collect();
        for x in of {
            ctx.nodes.elements.get_mut(&x).expect("an element").site = Some(site);
        }
        ctx.nodes.loans.entry(site).or_insert_with(|| Loan {
            unplaced: true,
            ..LoanPlace::default().loan(false, print::expr(e), e.span, None)
        });
    }

    /// `bytes_storage(&mut p)` lends place `p`, under a field of `self`, to the handler's own
    /// region for the instance's life (R-UnsafeScope clause 10): at the entry of each clause and
    /// `finally` the instance holds a shared loan of it, which every such operand (`operands`)
    /// takes again, so code there that ends it (a write or `&mut` of an overlapping place, an
    /// `&mut` handed on that the callee writes through) is R-Loan where it ends it.
    pub(super) fn lend_to_region(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        place: &Expr,
        operands: &[(ExprId, Span)],
    ) {
        let (Some(lp), Some(&(_, site))) = (self.loan_place(ctx, flow, place), operands.first())
        else {
            return;
        };
        let what = borrow_text(true, place);
        let l = ctx.locals.len();
        ctx.locals
            .push(LocalInfo::node(what.clone(), LocalKind::Loan, ctx.level));
        ctx.nodes
            .loans
            .insert(l, lp.loan(false, what, site, Some(site)));
        for &(id, _) in operands {
            ctx.nodes.loan_sites.insert(LoanAt::Borrow(id), l);
        }
        let holds = BTreeSet::from([l]);
        ctx.declare_node(flow, LocalKind::Instance, "region", OUTER, true, holds);
    }

    /// Where borrow operand `a`, whose value of type `ty` holds `origins`, points: `&p`'s
    /// place `p`, what the borrow held at place `a` lends, and for any other operand (a block,
    /// an `if`, a field of a temporary, a call's result) where its value's origins point. `None`
    /// past a handle, storage no loan lends.
    pub(super) fn lent_place(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        a: &Expr,
        (ty, origins): (&Ty, &BTreeSet<usize>),
    ) -> Option<LoanPlace> {
        let a = reserved_operand(a);
        let lp = match &a.kind {
            ExprKind::Borrow(_, place) => self.loan_place(ctx, flow, place)?,
            _ if a.is_place() => {
                let held = self.loan_place(ctx, flow, a)?;
                self.borrow_target(ctx, flow, a, held)
            }
            _ => self.target_of(ctx, flow, (origins, ty, &BTreeSet::new()), BTreeSet::new()),
        };
        Some(lp).filter(|lp| !lp.base.is_empty())
    }

    /// Ends every loan of a place overlapping `lp` but those in `keep` (`end_loan`). A shared
    /// loan also ends when the write goes through an `&mut` its place holds: a shared borrow
    /// freezes what it reaches (W-Type clause 15), so `let r = &m; *m = 5; **r` reads no later
    /// store. Every write ends loans here alone, however spelled (an assignment, an `&mut`
    /// made, a call's or built-in's `&mut` operand, code run or handed on), as does a copy's
    /// reborrow (`copy_reborrow`), named as the use it is.
    fn end_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        lp: &LoanPlace,
        keep: &BTreeSet<usize>,
        (cause, span): (String, Span),
    ) {
        self.end_loans_as(ctx, flow, lp, keep, (|| LoanEnd::Write(cause), span));
    }

    /// `end_loans`, the ended loans' end made by `end`.
    fn end_loans_as(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        lp: &LoanPlace,
        keep: &BTreeSet<usize>,
        (end, span): (impl FnOnce() -> LoanEnd, Span),
    ) {
        let ended = self.ended_by(ctx, flow, lp, keep);
        // A value written may lead elsewhere from here on.
        if !flow.routes.is_empty() {
            let written = ctx.may_lie_in(lp);
            (flow.routes).retain(|l, r| !written.contains(l) && !r.is_lost(&written));
        }
        if ended.is_empty() {
            return;
        }
        let end = end();
        for ended in ended {
            self.end_loan(ctx, flow, ended, &end, span);
        }
    }

    /// Loan `l` ends at `span`, as `end` says, met only at what loan `given` lends if one is
    /// said (`Loan::repoint`): it gets its dead generation, which what holds it now depends on,
    /// so a later use of what holds it is R-Loan there (`report_ended_loan`).
    /// Every loan ends here, whatever ends it (`end_loans`, a write; `shared_ends_exclusive`, a
    /// shared borrow; `moved_ends_reborrows`, a value use). A loan the instance holds for its
    /// life (`lend_to_region`) is used after every clause, where no use in this code reports
    /// it: its end is R-Loan here (R-Loan clause 16), so no ender drops one unreported (hole
    /// 7291: a value use of the field's `&mut` ended it, and the write after found it ended).
    fn end_loan(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (l, given): (usize, Option<usize>),
        end: &LoanEnd,
        span: Span,
    ) {
        if let Some(site) = ctx.nodes.loans[&l].lent {
            let msg = format!(
                "the loan `{}`, which `bytes_storage` makes for the instance's life, is ended by {}: the handler's own region holds those bytes across its clauses, and a write could replace them under the allocations there",
                ctx.nodes.loans[&l].what,
                end.cause()
            );
            let note = Note {
                span: site,
                msg: "the bytes are made storage of the region here".into(),
                surface: None,
            };
            self.err_noted(Rule::Loan, span, msg, vec![note]);
        }
        self.renew_node(ctx, flow, l);
        let given = given.map(|g| {
            let (capture, of) = match ctx.nodes.loans[&g].repoint {
                Some(Repoint::Past(of)) => (None, of),
                Some(Repoint::Given) => (Some(ctx.locals[g].label()), g),
                None => (None, g),
            };
            let loan = &ctx.nodes.loans[&of];
            Given {
                capture,
                borrow: loan.what.clone(),
                at: loan.span,
            }
        });
        let end = (end.clone(), span, given);
        ctx.nodes.loan_ends.insert(l, end);
    }

    /// The loans `end_loans(lp, keep)` ends in `flow`. One ended with nothing holding it ends
    /// nothing anyone can see. The write lands on `lp`'s storage but what only the shared
    /// loans it is reached through lend (`frozen_storage`), or where the `&mut` it goes through
    /// is a closure's re-pointed capture, on a place that may have been given (`Loan::repoint`):
    /// the loan of that one goes with each loan it alone ends.
    fn ended_by(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        lp: &LoanPlace,
        keep: &BTreeSet<usize>,
    ) -> Vec<(usize, Option<usize>)> {
        let frozen = ctx.frozen_storage(&lp.through);
        let unfrozen;
        let lp = match lp.base.is_disjoint(&frozen) {
            true => lp,
            false => {
                unfrozen = LoanPlace {
                    base: lp.base.difference(&frozen).copied().collect(),
                    ..lp.clone()
                };
                &unfrozen
            }
        };
        // The `&mut`s the write goes through, which a shared loan freezes where its storage
        // holds one: the exclusive loans it is reached through, and those from outside this
        // code, which no loan here stands for: held in a parameter's referent (or `*self`),
        // they stand for what they point to, the referent nodes the write lands on (`**x` of
        // `**x = v`, `x: &mut &mut Int`; decision 6724).
        let referent = |x: &usize| ctx.locals[*x].kind == LocalKind::Referent;
        let excl_through: BTreeSet<usize> = (ctx.gone_through(&lp.through).into_iter())
            .chain(lp.base.iter().copied().filter(referent))
            .collect();
        // Those an element range the write lands on lends from (R-Store clause 9, hole 9090:
        // `*e` of `e` a view's element of `*x`), judged by `holds_source`.
        let sources: BTreeSet<usize> = (lp.base.iter())
            .flat_map(|&x| ctx.element_ancestors(x))
            .flat_map(|e| ctx.nodes.elements[&e].of.iter().copied())
            .filter(|x| referent(x) && !excl_through.contains(x))
            .collect();
        // Only a loan some local holds can end: walk those, not every loan made so far, by
        // the index of the nodes held that may be loans, not every holder's set.
        let held: Vec<usize> = (flow.origins.held_loans())
            .filter(|&l| !keep.contains(&l))
            .filter(|l| (ctx.nodes.loans.get(l)).is_some_and(|loan| loan.repoint.is_none()))
            .collect();
        // Where it may lie instead, each asked what its own place is.
        let given: Vec<(usize, LoanPlace, BTreeSet<usize>)> = (instead(lp).into_iter())
            .map(|(g, at)| {
                let referents = at.base.iter().copied().filter(referent).collect();
                (g, at, referents)
            })
            .collect();
        (held.into_iter())
            .filter_map(|l| {
                let loan = &ctx.nodes.loans[&l];
                // Reached by two routes from one value they are apart wherever those lead, a
                // place it may have been given included.
                let apart = flow.parted(l, lp.route.as_ref());
                if (!apart && self.places_meet(ctx, flow, loan, lp))
                    || (!loan.excl && ctx.freezes(flow, loan, &excl_through))
                    || (!loan.excl && ctx.holds_source(flow, loan, &sources))
                {
                    return Some((l, None));
                }
                if apart {
                    return None;
                }
                let by = (given.iter())
                    .find(|(_, at, referents)| {
                        self.places_meet(ctx, flow, loan, at)
                            || (!loan.excl && ctx.freezes(flow, loan, referents))
                    })
                    .map(|&(g, ..)| g);
                let of = || {
                    (loan.excl)
                        .then(|| self.lends_instead(ctx, flow, loan, lp))
                        .flatten()
                };
                by.or_else(of).map(|g| (l, Some(g)))
            })
            .collect()
    }

    /// The node by which `loan` may lend another place than its own that `lp` meets
    /// (`Loan::may`), if one.
    fn lends_instead(&self, ctx: &Ctx, flow: &Flow, loan: &Loan, lp: &LoanPlace) -> Option<usize> {
        (loan.may.iter())
            .find(|(_, s)| {
                let at = Loan {
                    base: s.base.clone(),
                    path: s.path.clone(),
                    below: Vec::new(),
                    ..loan.clone()
                };
                self.places_meet(ctx, flow, &at, lp)
            })
            .map(|(&(g, _), _)| g)
    }

    /// Whether `loan`'s place and `lp` may share storage: the same storage node on paths one
    /// of which covers the other, or an element range and storage it lends from, whole or its
    /// element storage (`Step::Elems`, a callee's footprint). Below a range, its element
    /// storage is the range itself. Two places below one borrow are apart where their steps past
    /// it are, wherever it points (`apart_below`).
    fn places_meet(&self, ctx: &Ctx, flow: &Flow, loan: &Loan, lp: &LoanPlace) -> bool {
        !ctx.apart_below((&loan.below, &loan.path), (&lp.below, &lp.path))
            && self.spots_meet(ctx, flow, (&loan.base, &loan.path), (&lp.base, &lp.path))
    }

    /// `places_meet` of two places given by storage and path.
    fn spots_meet(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (a, p): (&BTreeSet<usize>, &[Step]),
        (b, q): (&BTreeSet<usize>, &[Step]),
    ) -> bool {
        let elementwise = |b: &BTreeSet<usize>| b.iter().any(|&x| ctx.is_element(x));
        let storage = |x: &&usize| ctx.locals[**x].kind != LocalKind::Frame;
        if a.intersection(b).any(|x| storage(&x)) {
            return match elementwise(b) {
                true => range_paths_meet(p, q),
                false => paths_meet(p, q),
            };
        }
        if ctx.nodes.elements.is_empty() || !self.atoms_meet(ctx, flow, a, b) {
            return false;
        }
        // An element range and the storage it lends from, or two ranges of one storage: the
        // elements lie below the storage's fields, so a path into those misses them, but not
        // one into the element storage they hold. Elements held inline (an array field's,
        // `array_view(&h.arr)`) lie at the path of the loan the range refines, or that a range
        // it is a range of refines, and below it at the fields the range names (`&{h.arr[i]}`,
        // `ElementRange::within`), which a write into that path meets; a call that chose the
        // path (`fn all(&self) -> &[T]`, `result_loan`) may have lent any field's. A reborrow's
        // place no path names (`&mut *s`, `target_of`) is that of the loans it goes through.
        // `element_spots` says where the elements `els` lie; `None`, nowhere in `base`.
        let lie_at = |els: &BTreeSet<usize>, base: &BTreeSet<usize>, p: &[Step]| {
            let mut at = (els.iter())
                .filter_map(|e| ctx.nodes.elements.get(e))
                .flat_map(|r| r.at.iter())
                .filter(|s| s.base.intersection(base).any(|x| storage(&x)))
                .peekable();
            at.peek()?;
            Some(at.any(|s| paths_meet(&s.path, p)))
        };
        // A range cut from one element alone, that of the other place: a field of the element
        // that it does not lie in is apart (`&l.y[..]` and `l.x` of `l = &mut v[i]`).
        let cut_from = |els: &BTreeSet<usize>, of: &BTreeSet<usize>| {
            (els.iter()).all(|e| ctx.nodes.elements.get(e).is_some_and(|r| r.of == *of))
                && of.len() == 1
        };
        match (elementwise(a), elementwise(b)) {
            (true, true) if cut_from(a, b) && !known(q).is_empty() => {
                lie_at(a, b, q).unwrap_or(true)
            }
            (true, true) if cut_from(b, a) && !known(p).is_empty() => {
                lie_at(b, a, p).unwrap_or(true)
            }
            (true, true) => range_paths_meet(p, q),
            (true, false) => {
                known(q).is_empty()
                    || lie_at(a, b, q).unwrap_or_else(|| known(q).contains(&Step::Elems))
            }
            // A borrow of a field freezes the elements the field holds too (`&c.b`, `c.b[0] = 9`).
            (false, true) => known(p).is_empty() || lie_at(b, a, p).unwrap_or(true),
            (false, false) => paths_meet(p, q),
        }
    }

    /// Where in the storage it lends from the elements of range `e` lie, which refines the loans
    /// `via` (`ElementRange::at`): at the place of each loan, or of each it may lend instead
    /// (`Loan::may`), below it at the fields the range names, in an element another call lent as
    /// in the storage that one lies in. A loan of storage whole says
    /// anywhere in it: a value holding several borrows (`pick(&a, &b)`) keeps each as it was
    /// taken, though the call chose a path in one, but for a buffer, whose elements lie in no
    /// field of it. An `&mut` another of them is taken through (`&mut c` under `&r.t`) says
    /// nothing; an `&` may be one the call chose from too (`pick(r, &r.n)`), and the place under
    /// it stays frozen for as long. Storage no loan lends is a parameter's.
    fn element_spots(&self, ctx: &Ctx, e: usize, via: &BTreeSet<usize>) -> Vec<Spot> {
        let Some(range) = ctx.nodes.elements.get(&e) else {
            return Vec::new();
        };
        let mut out: Vec<Spot> = Vec::new();
        let mut lent: BTreeSet<usize> = BTreeSet::new();
        let below = |base: BTreeSet<usize>, mut path: Vec<Step>, at: &[Step]| {
            if path.last() != Some(&Step::Any) {
                path.extend_from_slice(at);
            }
            let whole = path.is_empty() && !base.is_empty();
            if whole && base.iter().all(|&x| self.is_buffer(ctx.locals[x].ty())) {
                path.push(Step::Elems);
            }
            Spot { base, path }
        };
        let mut work: Vec<(usize, bool)> = (ctx.lent_from(via).into_iter())
            .map(|l| (l, true))
            .collect();
        let mut seen = BTreeSet::new();
        while let Some((v, own)) = work.pop() {
            let Some(l) = ctx.nodes.loans.get(&v).filter(|_| seen.insert((v, own))) else {
                continue;
            };
            lent.extend(ctx.gone_past(&[v]).iter().chain([&v]).flat_map(|x| {
                (ctx.nodes.loans.get(x).into_iter()).flat_map(|l| l.base.iter().copied())
            }));
            let named = (ctx.nodes.loan_sites.iter())
                .any(|(at, &l)| l == v && matches!(at, LoanAt::Borrow(_)));
            if l.path[..] == [Step::Any] && !l.via.is_empty() && named {
                work.extend(ctx.lent_from(&l.via).into_iter().map(|l| (l, false)));
                continue;
            }
            // Below a reborrow no path names, anywhere.
            let at = match own {
                true => &range.within[..],
                false => &[Step::Any],
            };
            let own = (&l.base, &l.path);
            for (base, path) in l.may.values().map(|s| (&s.base, &s.path)).chain([own]) {
                let (els, rest): (Vec<usize>, BTreeSet<usize>) = split_elements(ctx, base);
                out.extend(
                    els.iter()
                        .flat_map(|e| ctx.nodes.elements[e].at.iter().cloned()),
                );
                out.extend((els.iter()).map(|&e| below(BTreeSet::from([e]), path.clone(), at)));
                if !rest.is_empty() {
                    out.push(below(rest, path.clone(), at));
                }
            }
        }
        let unlent = |x: &&usize| !lent.contains(x) && ctx.locals[**x].kind != LocalKind::Loan;
        let of: BTreeSet<usize> = range.of.iter().filter(unlent).copied().collect();
        let (els, rest) = split_elements(ctx, &of);
        out.extend(
            els.iter()
                .flat_map(|e| ctx.nodes.elements[e].at.iter().cloned()),
        );
        if !rest.is_empty() {
            out.push(below(rest, Vec::new(), &range.within));
        }
        out
    }

    /// Whether the elements lent out of storage of type `t`, or out of what a borrow `t` points
    /// to, lie behind a raw pointer it holds itself, as a `Buf`'s do: in no field of it, each
    /// other being a plain value.
    fn is_buffer(&self, mut t: &Ty) -> bool {
        while let Ty::Borrow(_, i, _) = t {
            t = i;
        }
        let Ty::Named(n, ..) = t else { return false };
        self.idx.struct_decl(n).is_some_and(|s| {
            let ptr = |t: &Ty| matches!(t, Ty::Ptr(..));
            s.fields.iter().any(|f| ptr(&f.ty))
                && (s.fields.iter()).all(|f| ptr(&f.ty) || matches!(f.ty, plain_ty!()))
        })
    }

    /// Whether place `p` lies past a handle (`Ref`, `Rc`, `Gen`) on its way from its root:
    /// a field read through one (auto-dereferenced through borrows and boxes) or a dereference
    /// of one.
    fn handle_held(&self, ctx: &Ctx, p: &Expr) -> bool {
        let handle = |t: &Ty| matches!(t, Ty::RRef(..) | Ty::Rc(..) | Ty::Gen(..));
        let ty = |e: &Expr| self.pure_place(ctx, e).map(|p| p.ty.into_owned());
        match &p.kind {
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => {
                let mut t = ty(b);
                while let Some(Ty::Borrow(_, inner, _) | Ty::Boxed(_, inner)) = t {
                    t = Some(*inner);
                }
                t.is_some_and(|t| handle(&t)) || self.handle_held(ctx, b)
            }
            ExprKind::Deref(b, _) => ty(b).is_some_and(|t| handle(&t)) || self.handle_held(ctx, b),
            _ => false,
        }
    }

    /// In a generic handler's clause, where a handed borrow lends a whole local (`place`), the
    /// place that local's value lends (`handed_place`): all the borrow reaches past the local.
    pub(super) fn content_place(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        place: &LoanPlace,
    ) -> Option<LoanPlace> {
        let mut base = place.base.iter().copied();
        let (Some(y), None) = (base.next(), base.next()) else {
            return None;
        };
        let l = &ctx.locals[y];
        let generic = ctx.clause.is_some() && super::index::lends_its_place(l.ty());
        if !generic || !place.path.is_empty() || !matches!(l.kind, LocalKind::Var(_)) {
            return None;
        }
        ctx.handed_place(flow, l.ty(), flow.origins(y))
    }

    /// What code writing below a place in storage `base` may write past it: the storage the
    /// `&mut`s held there point to (`mut_reach`). Never `base` itself, a loan or a frame.
    pub(super) fn behind_mut(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        base: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let storage = |x: usize| !ctx.loan_marker(x) && ctx.locals[x].kind != LocalKind::Frame;
        let reached = self.mut_reach(ctx, flow, base.clone());
        (reached.into_iter())
            .filter(|&x| !base.contains(&x) && storage(x))
            .collect()
    }

    /// R-Spawn, R-Par: a write to the storage of region `r`, through a `Ref[r]`/`Gen[r]`, a
    /// pool or arena built-in, or a callee. Handles into `r` are copies, so no one local stands
    /// for that storage: every local whose type reaches `r`, and its owner, does. A write of
    /// `r`'s allocator state (an allocation through its owner) lands on the owner alone: a
    /// local that is or borrows an owner branded `r`, and `r`'s binder (R-Owner clause 5). A
    /// capability this code received may hand out values of a type naming type parameter `r`,
    /// so its instance reaches the storage behind them too (`cap_hands`), as does the state of
    /// the handler this code is in where a field's type names `r` (a field holding a handle
    /// keeps that state off other threads by its declaration, R-SharedState clause 4).
    pub(super) fn region_write(&mut self, ctx: &mut Ctx, flow: &Flow, r: Storage, span: Span) {
        let binder = (r.region()).and_then(|g| ctx.region_binder(g));
        // A closure's capture its body does not name (a dependency of one it does, a stand-in
        // for what a captured parameter received) is bound to no name, but holds its handles all
        // the same.
        let unbound = (ctx.locals.iter().enumerate())
            .filter(|(_, l)| l.captured_storage())
            .map(|(id, _)| id);
        let lenders: Vec<usize> = match &r {
            Storage::Param(t) => (ctx.caps())
                .filter(|(_, c)| c.handler.is_none() && self.cap_hands(c, t))
                .filter_map(|(_, c)| c.node)
                .collect(),
            Storage::Region(_) | Storage::Allocator(_) => Vec::new(),
        };
        let mut holders: BTreeSet<usize> = (ctx.bindings())
            .filter_map(|(_, b)| match b {
                Binding::Local(id) => Some(*id),
                Binding::Cap(_) | Binding::Region(_) => None,
            })
            .chain(unbound)
            .filter(|&id| {
                Some(id) == binder
                    || match &r {
                        Storage::Allocator(g) => ctx.locals[id].ty().owner_brand() == Some(g),
                        Storage::Region(_) | Storage::Param(_) => {
                            let mut regions = BTreeSet::new();
                            self.storage_regions(ctx.locals[id].ty(), &mut regions);
                            regions.contains(&r)
                        }
                    }
            })
            .collect();
        holders.extend(lenders);
        // The state, which a child reaching no field that names `r` holds nothing of.
        let mut behind = None;
        if let (Storage::Param(_), Some(s), Some(cl)) = (&r, ctx.self_state, &ctx.clause)
            && cl.fields.iter().any(|f| self.type_reaches(&f.ty, &r))
        {
            holders.insert(s);
            behind = Some((s, r.clone()));
            // A closure that writes there is no code several threads may run.
            ctx.cap_writes.insert(CapWrite::BehindSelf);
        }
        let msg = || {
            let what = match &r {
                Storage::Param(t) => format!("the storage behind `{t}`'s values"),
                Storage::Region(g) => format!("storage of region `{g}`"),
                Storage::Allocator(g) => format!("the allocator of region `{g}`"),
            };
            format!(
                "this writes {what}, which a cross-thread child reaches through a handle it captures"
            )
        };
        let alloc = matches!(r, Storage::Allocator(_));
        self.storage_write(ctx, flow, (&holders, alloc, behind), span, msg);
        if !alloc {
            // No loan holds the body off a region's storage, which a handle reaches.
            let around: Vec<(usize, Span)> = (ctx.beside.withs.iter())
                .filter(|&&(n, _, branched)| branched && flow.get(n))
                .filter(|&&(n, ..)| {
                    let mut c = ctx.scope_caps().map(|(_, c)| c);
                    c.find(|c| c.node == Some(n))
                        .is_some_and(|c| self.cap_reach(ctx, flow, c, &NO_NODES).contains(&r))
                })
                .map(|&(n, at, _)| (n, at))
                .collect();
            for with in around {
                self.written_around(ctx, with, span);
            }
            self.note_beside_tasks(ctx, flow, &[PutBy::Own(r.clone())], None);
        }
        ctx.region_writes.insert(r);
    }

    /// Whether an instance supplied for `c`, a capability this code received, may hand it
    /// values that reach the storage behind type parameter `t` (R-Spawn clause 25).
    fn cap_hands(&self, c: &CapInfo, t: &str) -> bool {
        let mut parts = Vec::new();
        let tps = self.scope.tparams.tps();
        self.cap_positions((&c.sig.effect, &c.sig.args), tps, false, &mut parts);
        let mut named = BTreeSet::new();
        for p in &parts {
            self.idx.named_storage(p, tps, &mut named);
        }
        named.contains(&Storage::Param(t.into()))
    }

    /// R-Spawn, R-Par: a write of storage that every local of `holders` stands for (region
    /// storage, which handles reach as copies; with `alloc`, an owner's allocator state, which
    /// is no place of theirs), one of them the state `behind` names, for the storage it names.
    fn storage_write(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (holders, alloc, behind): (&BTreeSet<usize>, bool, Option<(usize, Storage)>),
        span: Span,
        msg: impl Fn() -> String,
    ) {
        for &h in holders {
            let l = &ctx.locals[h];
            if l.captured_storage() {
                let w = if alloc {
                    CapWrite::Allocator(h)
                } else {
                    CapWrite::Region(h)
                };
                ctx.cap_writes.insert(w);
            }
        }
        self.write_beside_but(ctx, flow, ((holders, None), behind), span, msg);
    }

    /// Whether the storage `r` stands for is reached by a value of type `t`.
    fn type_reaches(&self, t: &Ty, r: &Storage) -> bool {
        let mut regions = BTreeSet::new();
        self.storage_regions(t, &mut regions);
        regions.contains(r)
    }

    /// Whether child `c` of handler code, though it depends on `self`, reaches nothing of `r`,
    /// the storage behind a type parameter: what its literal captures says so by its type, the
    /// fields of `self` it names, the locals and the capabilities, none whose instance reaches
    /// the state. A type holding code hides what that code captured, and a child with no literal
    /// in view what it is.
    fn child_apart(&self, ctx: &Ctx, flow: &Flow, c: usize, (s, r): (usize, &Storage)) -> bool {
        let (Some(sig), Some(cl)) = (&ctx.locals[c].closure, &ctx.clause) else {
            return false;
        };
        let apart = |t: &Ty| !self.idx.holds_code(t) && !self.type_reaches(t, r);
        let fields = (cl.fields.iter()).filter(|f| sig.self_fields.contains(&f.name));
        let used = |c: &CapInfo| sig.eff.caps.contains(&c.uid) || sig.eff.enters.contains(&c.uid);
        sig.opaque.is_empty()
            && (sig.captured.iter().map(|(_, t)| t))
                .chain(fields.map(|f| &f.ty))
                .all(apart)
            && (ctx.caps().filter(|(_, c)| used(c))).all(|(_, c)| {
                Some(c.uid) != ctx.own_cap
                    && c.node
                        .is_none_or(|n| !ctx.reach_atoms(flow, &BTreeSet::from([n])).contains(&s))
            })
    }

    /// R-Par, R-Spawn: code running here writes `targets`, which nothing running beside it may
    /// reach (R-Spawn clause 14), compared by the storage written, whichever local it goes
    /// through: the branches of an enclosing `par` share what it names from outside (R-Par
    /// clause 5), a live cross-thread child in scope reaches what its captures do, and the
    /// instance of an enclosing `with` reads beside its body what its fields borrow (clause 21;
    /// `Ctx::beside`). The one comparison of every write, whatever brought the code here: an
    /// assignment, a callee, a closure called or handed on, a capability's clauses, a pending
    /// child where it may start, drop glue, an allocation through an owner. `msg` says what
    /// writes, for a child. Beside `targets`, what the code reaches them by, where it may be a
    /// mutex that the other reaches them by too (`races`).
    pub(super) fn write_beside(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        targets: super::gates::Side<'_>,
        span: Span,
        msg: impl Fn() -> String,
    ) {
        self.write_beside_but(ctx, flow, (targets, None), span, msg);
    }

    /// `write_beside`, where one of `targets` is the state, `behind`, written behind the type
    /// parameter it names alone: no child apart from that storage meets it (`child_apart`).
    fn write_beside_but(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        ((targets, by), behind): (super::gates::Side<'_>, Option<(usize, Storage)>),
        span: Span,
        msg: impl Fn() -> String,
    ) {
        let mut shared = (targets.iter().copied())
            .filter(|&x| ctx.beside.shares(x))
            .peekable();
        if shared.peek().is_some() {
            let apart = match (by, &ctx.beside.par) {
                (Some(by), Some(Par::Branch { named, .. })) => {
                    let by = self.gates(ctx, flow, by);
                    shared.all(|x| self.one_lock(ctx, x, (&by, named)))
                }
                _ => false,
            };
            if !apart {
                self.err(Rule::Par, span, PAR_RACE);
            }
        }
        for c in ctx.in_scope() {
            let l = &ctx.locals[c];
            // A cross-thread child (a `held` task under a `cross` handler is one).
            let cross = l.kind.deferred() && l.elsewhere && flow.get(c);
            // Element ranges stand for their slots alone (R-Disjoint): a child holding one
            // races only writes that reach the same slots or the storage whole.
            if !cross {
                continue;
            }
            let mut reach = ctx.reach_atoms(flow, flow.origins(c));
            if let Some((s, r)) = &behind
                && reach.contains(s)
                && self.child_apart(ctx, flow, c, (*s, r))
            {
                reach.remove(s);
            }
            if self.races(ctx, flow, (targets, by), (&reach, Some(flow.origins(c)))) {
                self.err_noted(Rule::Spawn, span, msg(), LocalInfo::held_note(l));
            }
        }
        for &(node, at, branched) in &ctx.beside.withs {
            let read = ctx.reach_atoms(flow, flow.origins(node));
            if !branched && flow.get(node) && self.atoms_meet(ctx, flow, &read, targets) {
                self.written_around(ctx, (node, at), span);
            }
        }
    }

    /// R-Spawn clause 21's report of a write at `span` of what instance `node` reads at `at`.
    fn written_around(&mut self, ctx: &Ctx, (node, at): (usize, Span), span: Span) {
        let msg = format!(
            "this writes what the fields of `{}` borrow, which its clauses or `finally` read on another strand until its `with` ends: a data race (share it through `Atomic` or `Mutex`)",
            ctx.locals[node].name
        );
        let note = Note {
            span: at,
            msg: "read here while the `with` body runs".into(),
            surface: None,
        };
        self.err_noted(Rule::Spawn, span, msg, vec![note]);
    }
}

/// An R-Loan diagnostic `report_ended_loan` made (`Checker::loan_reports`): its index in
/// `diags`, what it notes of a later use of the loan it reports ended (none for a literal's
/// exit report, `EndedAtExit`), that loan's place, its storage by name and declaration
/// (`Ctx::declared`): a closure's code numbers its locals apart from the code around it, and
/// the uses of it in the body of the closure whose call is reported.
pub(super) struct LoanReport {
    pub(super) diag: usize,
    later: Option<String>,
    base: BTreeSet<Declared>,
    path: Vec<Step>,
    uses: Vec<Span>,
}

/// A local by its label (`*self` is not `self`) and where it is declared, the same in every
/// context that has it.
type Declared = (String, Option<Span>);

impl Ctx {
    /// The loans whose node the pass that ran loop body `b` made, past the loop's first `n0`
    /// locals, each with its node's name: the value reads whose copy of an `&mut` made one, and
    /// what a call kept of an operand, whose types `copy_sites` did not know, and what a join
    /// found a pointer may still hold (`held_past`) or a loop inside it an earlier pass to have
    /// taken (`last_pass`), of a loan the loop made ahead.
    pub(super) fn loan_sites_made(&self, b: &Block, n0: usize) -> Vec<(LoanAt, String)> {
        if !(self.locals[n0..].iter()).any(|l| l.kind == LocalKind::Loan) {
            return Vec::new();
        }
        let mut out: Vec<(LoanAt, String)> = (self.nodes.loan_sites.iter())
            .filter(|&(at, &l)| {
                l >= n0
                    && match at {
                        LoanAt::Kept(_) => true,
                        LoanAt::Past(of) | LoanAt::Last(of) => *of < n0,
                        _ => false,
                    }
            })
            .map(|(&at, &l)| (at, self.locals[l].name.clone()))
            .collect();
        walk::walk_block(b, &mut |e| {
            let read = matches!(
                e.kind,
                ExprKind::Var(_)
                    | ExprKind::Field(..)
                    | ExprKind::ReflectField(..)
                    | ExprKind::Deref(..)
            );
            let made = |at| (self.nodes.loan_sites.get(&at)).is_some_and(|&l| l >= n0);
            if read && made(LoanAt::Borrow(e.id)) {
                out.push((LoanAt::Borrow(e.id), LoanSite::Copy(true, e).name()));
                out.push((LoanAt::Kept(e.id), LoanSite::Result(e).name()));
            }
        });
        out
    }

    /// The loan nodes of the sites whose expressions are `body`, a loop's, and those a pointer
    /// may still hold of them (`Repoint::Past`).
    pub(super) fn body_loans(&self, body: &HashSet<ExprId>) -> BTreeSet<usize> {
        let sites = &self.nodes.loan_sites;
        let of = |at: &LoanAt| match at {
            LoanAt::Borrow(e)
            | LoanAt::Binder { expr: e, .. }
            | LoanAt::Result(e)
            | LoanAt::Behind(e)
            | LoanAt::Holder(e)
            | LoanAt::Kept(e) => body.contains(e),
            LoanAt::Repoint { .. } | LoanAt::Past(_) | LoanAt::Last(_) => false,
        };
        let mut out: BTreeSet<usize> = (sites.iter())
            .filter(|&(at, l)| {
                // The instance's own loan of `bytes_storage`'s operand is one for its life.
                of(at) && (self.nodes.loans.get(l)).is_none_or(|loan| loan.lent.is_none())
            })
            .map(|(_, &l)| l)
            .collect();
        let past: Vec<usize> = (sites.iter())
            .filter(|(at, _)| matches!(at, LoanAt::Past(l) if out.contains(l)))
            .map(|(_, &p)| p)
            .collect();
        out.extend(past);
        out
    }

    /// The loans among `sites` that `flow` holds at a loop's head, and those they name.
    fn carried_loans(&self, flow: &Flow, sites: &BTreeSet<usize>) -> BTreeSet<usize> {
        let loans = &self.nodes.loans;
        let mut work: Vec<usize> = (flow.origins.held_loans())
            .filter(|l| sites.contains(l) && loans.contains_key(l))
            .collect();
        let mut out: BTreeSet<usize> = work.iter().copied().collect();
        while let Some(l) = work.pop() {
            let loan = &loans[&l];
            let of = match loan.repoint {
                Some(Repoint::Past(of)) => Some(of),
                _ => None,
            };
            let ways = loan.may.keys().flat_map(|&(g, by)| [g, by]);
            for x in (loan.via.iter().copied()).chain(ways).chain(of) {
                if sites.contains(&x) && loans.contains_key(&x) && out.insert(x) {
                    work.push(x);
                }
            }
        }
        out
    }

    /// The nodes `last_pass` needs at a head holding `flow` that are not made yet, for the loop
    /// to make before it runs.
    pub(super) fn last_pass_wanted(
        &self,
        flow: &Flow,
        sites: &BTreeSet<usize>,
    ) -> Vec<(LoanAt, String)> {
        (self.carried_loans(flow, sites).into_iter())
            .filter(|&l| !self.nodes.loan_sites.contains_key(&LoanAt::Last(l)))
            .map(|l| (LoanAt::Last(l), self.locals[l].name.clone()))
            .collect()
    }

    /// The node of loan `l` as a loop's earlier pass took it.
    pub(super) fn last_node(&mut self, l: usize) -> usize {
        let name = self.locals[l].name.clone();
        self.loan_node(LoanAt::Last(l), || name)
    }

    /// A loop's pass starts holding the loans the passes before it took at `sites`, its body's,
    /// each as a loan of its own (`LoanAt::Last`): this pass takes its site's anew, through
    /// them or beside them. Taken as one node, `k = &mut *r; r = &mut *k` is two loans each
    /// taken through the other, and a use of either's holder spares both.
    pub(super) fn last_pass(&mut self, flow: &mut Flow, sites: &BTreeSet<usize>) {
        let held = self.carried_loans(flow, sites);
        let last: BTreeMap<usize, usize> = (held.iter())
            .map(|&l| (l, self.nodes.loan_sites[&LoanAt::Last(l)]))
            .collect();
        let named = |x: usize| last.get(&x).copied().unwrap_or(x);
        for (&l, &p) in &last {
            let now = &self.nodes.loans[&l];
            let mut then = Loan {
                via: (now.via.iter().map(|&v| named(v)))
                    .filter(|&v| v != p)
                    .collect(),
                below: (now.below.iter())
                    .map(|b| Below {
                        of: named(b.of),
                        ..*b
                    })
                    .collect(),
                may: BTreeMap::new(),
                repoint: now.repoint.map(|r| match r {
                    Repoint::Past(of) => Repoint::Past(named(of)),
                    Repoint::Given => Repoint::Given,
                }),
                ..now.clone()
            };
            for (&(g, by), s) in &now.may {
                join_spot(&mut then.may, (named(g), named(by)), s.clone());
            }
            match self.nodes.loans.get_mut(&p) {
                None => _ = self.nodes.loans.insert(p, then),
                Some(loan) => {
                    loan.base.extend(then.base);
                    loan.behind.extend(then.behind);
                    loan.via.extend(then.via);
                    loan.also_below(&then.below);
                    loan.unplaced |= then.unplaced;
                    join_into(&mut loan.path, &then.path);
                    for (way, s) in then.may {
                        join_spot(&mut loan.may, way, s);
                    }
                }
            }
            flow.rename_into(&self.locals, l, &BTreeSet::from([p]), &[]);
        }
    }

    /// `tp`, where a write through `&mut`s held in storage no loan freezes lands, cut to what
    /// an `&mut` made outside a handle points to (`held_mut_target`): an
    /// exclusive loan's the write goes through, or a stand-in for what an `&mut` the unit
    /// received points to. One made past a handle into its storage holds no loan
    /// (`loan_place`), and what it points to is the handle's, which every copy of it may write
    /// (clause 17). `None` where nothing is left.
    fn made_outside(&self, mut tp: LoanPlace) -> Option<LoanPlace> {
        let lent: BTreeSet<usize> = (self.gone_through(&tp.through).iter())
            .flat_map(|l| self.nodes.loans[l].base.iter().copied())
            .collect();
        tp.base
            .retain(|x| lent.contains(x) || self.locals[*x].kind == LocalKind::Referent);
        Some(tp).filter(|tp| !tp.base.is_empty())
    }

    /// The loans a loan `l` of place `lp` is taken through, which it never ends: those `lp` is
    /// reached through (`m`'s under `&*m`, the scrutinee's under a payload binder, the
    /// argument's under a call result), those `l` refines, and `l` itself.
    fn reached_through(&self, lp: &LoanPlace, l: usize) -> BTreeSet<usize> {
        let mut keep = lp.through.clone();
        keep.insert(l);
        keep.extend((self.nodes.loans.get(&l).into_iter()).flat_map(|x| x.via.iter().copied()));
        keep
    }

    /// R-Loan clause 16 (two-phase): the loans of the `&mut p` operands of the calls and
    /// built-ins still checking their operands, footed or reserved (`Ctx::call_args`), and of
    /// their place operands, whose copy of an `&mut` is the reborrow `&mut *p` (clause 14); a
    /// shared borrow among them ends none, as the call has not yet used it (`v.push(v.len())`,
    /// `buf.set(j, buf[k])`). Every entry there is such an operand: a call marks each `&mut p`
    /// it takes `footed`, a built-in `reserved`, and an entry marked otherwise only (a shared
    /// receiver, an operand that is no borrow) holds no exclusive loan of its own (decision
    /// 7344). The call activates each where its loan points (`operand_target`), not where its
    /// source place points by then (decision 8080).
    fn two_phase_loans(&self) -> impl Iterator<Item = usize> + '_ {
        (self.call_args.keys())
            .filter_map(|x| self.nodes.loan_sites.get(&LoanAt::Borrow(*x)).copied())
    }

    /// Whether `lp` is handler state a clause under a `shared` receiver borrows, which no
    /// clause there writes and so no shared borrow freezes against an `&mut` (R-Loan clause 4).
    fn unfrozen_state(&self, lp: &LoanPlace) -> bool {
        (self.clause.as_ref()).is_some_and(|c| c.recv == Recv::Shared)
            && ([self.self_state, self.self_deps].iter().flatten()).any(|s| lp.base.contains(s))
    }

    /// Whether node `x` is storage an `&mut` the unit received may point to (R-Loan clause
    /// 11): a stand-in (a parameter's referent, `*self`, one below them) not reached through
    /// `&` alone. No loan here lends it, yet a write through that `&mut` lands there.
    pub(super) fn received_mut(&self, x: usize) -> bool {
        let l = &self.locals[x];
        l.kind == LocalKind::Referent && !matches!(l.ty(), Ty::Borrow(Mutability::Shared, ..))
    }

    /// Whether the copy at place operand `e` is reserved: a call or built-in still checks its
    /// operands (`reserve_operands`), or the call foots it (clause 16).
    fn copy_reserved(&self, e: &Expr) -> bool {
        (self.call_args.get(&e.id)).is_some_and(|u| u.footed || u.reserved)
    }

    /// Marks the borrow operands (`&p`, `&mut p`) of a built-in's `args` (`Ctx::builtin_operands`)
    /// while it checks them: an `&mut p` is written and handed back, so `p` may lie in storage a
    /// handle reaches (W-Type clause 15), and neither lends `p` past the built-in unless its
    /// result may hold a borrow, which `check_builtin` judges after it (R-SharedState clause 8).
    /// Returns the marks made here, which `unmark_builtin` clears.
    pub(super) fn mark_builtin(&mut self, args: &[Expr]) -> Vec<ExprId> {
        (args.iter())
            .filter(|a| matches!(a.kind, ExprKind::Borrow(..)))
            .filter_map(|a| self.builtin_operands.insert(a.id).then_some(a.id))
            .collect()
    }

    /// Clears the marks `mark_builtin` made.
    pub(super) fn unmark_builtin(&mut self, made: Vec<ExprId>) {
        for id in made {
            self.builtin_operands.remove(&id);
        }
    }

    /// Marks the `&mut p` operands of `args`, and their place operands, whose copy of an `&mut`
    /// is the reborrow `&mut *p` (R-Loan clause 14), reserved (`ArgUse::reserved`) while the
    /// call or built-in checks them, each seen through its explicit view (`reserved_operand`);
    /// returns the marks `unreserve` clears, `true` where the entry was made here. One an
    /// enclosing call reserved already stays its (the view's own operand).
    pub(super) fn reserve_operands(&mut self, args: &[Expr]) -> Vec<(ExprId, bool)> {
        (args.iter())
            .map(reserved_operand)
            .filter(|a| matches!(a.kind, ExprKind::Borrow(Mutability::Mut, _)) || a.is_place())
            .filter_map(|a| {
                let u = self.call_args.get(&a.id);
                if u.is_some_and(|u| u.reserved) {
                    return None;
                }
                let made = u.is_none();
                self.call_args.entry(a.id).or_default().reserved = true;
                Some((a.id, made))
            })
            .collect()
    }

    /// Clears the marks `reserve_operands` made.
    pub(super) fn unreserve(&mut self, marks: Vec<(ExprId, bool)>) {
        for (id, made) in marks {
            if made {
                self.call_args.remove(&id);
            } else if let Some(u) = self.call_args.get_mut(&id) {
                u.reserved = false;
            }
        }
    }

    /// What is held of `origins` being `held`, the loans among them that lend no place, which no
    /// type tells to be held: each says where a slice beside it starts (`Loan::unplaced`).
    pub(super) fn keep_starts(&self, origins: &BTreeSet<usize>, held: &mut BTreeSet<usize>) {
        if held.is_empty() {
            return;
        }
        let starts =
            |l: &&usize| (self.nodes.loans.get(l)).is_some_and(|l| l.unplaced && l.base.is_empty());
        held.extend(origins.iter().filter(starts));
    }

    /// Those of `loans` that say that what holds them may start anywhere in the place lent.
    pub(super) fn unplaced(&self, loans: &BTreeSet<usize>) -> BTreeSet<usize> {
        (loans.iter().copied())
            .filter(|l| self.nodes.loans.get(l).is_some_and(|l| l.unplaced))
            .collect()
    }

    /// The loans a result holding own loans `own` refines (`result_loan`): the one no other of
    /// them is taken through (`direct_loan`); where several are, each exclusive one, whose
    /// places the result's loan lends at once (R-Loan clause 14, decision 1311): a write
    /// through another value holding them goes through those `&mut`s and ends none of them,
    /// so only the result's own loan meets it (`f(&mut q, &d)` reborrowing through `q`), one a
    /// loop's pass cut to no storage (`direct_loan`) among them adding no place. A shared one
    /// lends no place of the result's own: a write there ends it, and a shared borrow there
    /// ends nothing the result writes through (`S { r: &mut n, c: &k }` beside `&k`).
    fn result_sources(&self, own: &[usize]) -> Vec<usize> {
        if let Some(l) = self.direct_loan(own) {
            return vec![l];
        }
        let refined = |l: &usize| own.iter().any(|o| self.nodes.loans[o].via.contains(l));
        let top: Vec<usize> = own.iter().copied().filter(|l| !refined(l)).collect();
        if top.len() < 2 {
            return Vec::new();
        }
        top.into_iter()
            .filter(|l| self.nodes.loans[l].excl)
            .collect()
    }

    /// The loan what a callee stores through `&mut` operand `a`, holding `origins`, holds
    /// (R-Store clause 4): a borrow taken through the operand lends too what the `&mut`s held at
    /// its place point to (R-Loan clause 14), as a result handed back through it does
    /// (`Checker::result_loan`). The operand's own loan names its place alone, which a holder
    /// that can borrow only what lies behind it would drop. Where nothing lies behind, it lends no
    /// place, and says that what is stored may start anywhere in the operand's (`Loan::unplaced`).
    /// `None` of one that holds no loan, and where no other argument (`beside`) is one a borrow
    /// may be stored through.
    pub(super) fn kept_loan(
        &mut self,
        flow: &Flow,
        a: &Expr,
        origins: &BTreeSet<usize>,
        (behind_mut, beside): (
            impl Fn(&Self, &BTreeSet<usize>) -> BTreeSet<usize>,
            impl Fn(&Self) -> bool,
        ),
    ) -> Option<usize> {
        let mut own = self.own_loans(flow, origins);
        if own.is_empty() {
            return None;
        }
        own.retain(|l| self.nodes.loans[l].excl);
        let behinds: Vec<_> = (own.iter())
            .map(|l| behind_mut(self, &self.nodes.loans[l].base))
            .collect();
        if !beside(self) {
            return None;
        }
        let l = self.loan_node(LoanAt::Kept(a.id), || print::expr(a));
        if behinds.iter().any(|b| !b.is_empty()) {
            for (of, behind) in own.into_iter().zip(behinds) {
                self.refining_loan((l, of), vec![Step::Any]);
                self.lends_behind(flow, (l, of), behind);
            }
        }
        let loan = self
            .nodes
            .loans
            .entry(l)
            .or_insert_with(|| LoanPlace::default().loan(false, print::expr(a), a.span, None));
        loan.unplaced = true;
        Some(l)
    }

    /// Loan `l`, whose path below loan `of`'s place the callee chose, lends the storage `behind`
    /// the `&mut`s held there besides, and was taken through the loans held there now: what is
    /// stored there later it did not go through.
    fn lends_behind(&mut self, flow: &Flow, (l, of): (usize, usize), behind: BTreeSet<usize>) {
        if behind.is_empty() {
            return;
        }
        let held: BTreeSet<usize> = (self.nodes.loans[&of].base.union(&behind))
            .flat_map(|&x| flow.origins(x).iter().copied())
            .filter(|x| *x != l && self.nodes.loans.get(x).is_some_and(|v| v.excl))
            .collect();
        let loan = self.nodes.loans.get_mut(&l).expect("a loan just taken");
        loan.via.extend(held);
        loan.base.extend(behind.iter().copied());
        loan.behind.extend(behind);
    }

    /// Loan node `l` takes a loan of a place on `path` below loan `of`'s, refining it: taken
    /// with `of`, as `of`'s borrow was written, it ends nothing `of` left. A shared one ends no
    /// exclusive loan (R-Loan clause 14) either: `of`'s borrow ended each one of its place it is
    /// not taken through when it was taken, and an `&mut` taken since ended `of` (decision 7340).
    fn refining_loan(&mut self, (l, of): (usize, usize), path: Vec<Step>) -> usize {
        let src = self.nodes.loans[&of].clone();
        // What lies there is some steps, unknown, past `of`'s place: where `of`'s path ends in
        // unknown ones already, `path` has no room for them, and the borrows whose own end there
        // say nothing of it.
        let depth = src.path.len();
        let lies_below = match path.strip_prefix(&src.path[..]) {
            Some([]) => (src.below.iter().filter(|b| b.depth < depth).copied()).collect(),
            Some(_) => src.under(of),
            None => Vec::new(),
        };
        // Below what `of` lends instead, the same steps.
        let below = match path.strip_prefix(&src.path[..]) {
            Some([]) | None => &[Step::Any],
            Some(below) => below,
        };
        let may: Vec<(Way, Spot)> = (src.may.into_iter())
            .map(|(g, mut s)| {
                if below != [Step::Any] || s.path.last() != Some(&Step::Any) {
                    s.path.extend_from_slice(below);
                }
                (g, s)
            })
            .collect();
        let loan = self.nodes.loans.entry(l).or_insert_with(|| Loan {
            excl: src.excl,
            base: BTreeSet::new(),
            behind: BTreeSet::new(),
            path: path.clone(),
            via: BTreeSet::new(),
            past: Vec::new(),
            may: BTreeMap::new(),
            below: lies_below.clone(),
            what: src.what,
            span: src.span,
            lent: None,
            holder: false,
            repoint: None,
            recv: src.recv,
            unplaced: false,
        });
        join_into(&mut loan.path, &path);
        loan.also_below(&lies_below);
        loan.base.extend(src.base);
        loan.behind.extend(src.behind);
        loan.via
            .extend(src.via.into_iter().chain([of]).filter(|&x| x != l));
        for (g, s) in may {
            join_spot(&mut loan.may, g, s);
        }
        l
    }

    /// The holder loans (K5) a writer's frontier write of `written`, whole, leaves live: those
    /// whose storage there is locals (`LocalKind::Var`) it does not assign (`direct`). Such a
    /// write goes through `&mut`s the writer holds; one pointing at a local's own place is an
    /// exclusive loan made here, whose place that writer writes as such (its live loans,
    /// `writer_ends_loans`; one a holder loan's borrow ended is dead), so a frontier naming the
    /// local whole names it for an `&mut` held past a handle in its payload, which never writes
    /// the handle the holder loan lends. Storage an `&mut` from outside may point at (a
    /// parameter's referent, handler state) ends them as before.
    fn frontier_holders(
        &self,
        flow: &Flow,
        written: &BTreeSet<usize>,
        direct: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let local =
            |x: &usize| matches!(self.locals[*x].kind, LocalKind::Var(_)) && !direct.contains(x);
        (flow.origins.held_loans())
            .filter(|l| {
                (self.nodes.loans.get(l))
                    .is_some_and(|loan| loan.holder && loan.base.intersection(written).all(local))
            })
            .collect()
    }

    /// The exclusive loans a value holding `own` reaches: the `&mut`s it holds, through which
    /// its code writes.
    pub(super) fn exclusive_loans(&self, flow: &Flow, own: &BTreeSet<usize>) -> BTreeSet<usize> {
        (self
            .handed_loans(flow, std::slice::from_ref(own))
            .into_iter())
        .filter(|l| self.nodes.loans[l].excl)
        .collect()
    }

    /// The loans the values `per_arg` hold: a call's own operands, which the handing check
    /// (`handed`) judges against each other.
    pub(super) fn handed_loans(&self, flow: &Flow, per_arg: &[BTreeSet<usize>]) -> BTreeSet<usize> {
        if self.nodes.loans.is_empty() {
            return BTreeSet::new();
        }
        (per_arg.iter())
            .flat_map(|o| flow.reach(o))
            .filter(|&x| self.locals[x].kind == LocalKind::Loan)
            .collect()
    }

    /// The loans that say where the values `per_arg`, a use's operands, point, which the handing
    /// check (`handed`) judges: those a value holds but not what another it holds was taken
    /// through. That check compares the place `&z.b` lends and spares `z`'s loan for it, so a
    /// write there of the rest of what `z` lends ends `z`'s loan like any other (R-Loan clause 15).
    pub(super) fn operand_loans(
        &self,
        flow: &Flow,
        per_arg: &[BTreeSet<usize>],
    ) -> BTreeSet<usize> {
        if self.nodes.loans.is_empty() {
            return BTreeSet::new();
        }
        (per_arg.iter())
            .flat_map(|o| {
                let held = self.handed_loans(flow, std::slice::from_ref(o));
                self.outermost(held.into_iter().collect())
            })
            .collect()
    }

    /// The storage only the shared loans among `loans` lend, and none of their exclusive ones:
    /// frozen while those live (W-Type clause 15), so no write through a value holding them
    /// lands there (`S { a: &k, m: &mut n }`: a write through `m` lands on `n`, never `k`).
    /// Never storage an `&mut` the unit received may point to (`received_mut`), which no
    /// exclusive loan here lends though a write through that `&mut` lands there. A holder loan
    /// (K5) freezes the handle's place, not the payload past it: none.
    ///
    /// It rests on this: an `&mut` into storage with a type is an exclusive loan taken here
    /// (R-Loan clause 14), one a closure's re-pointed capture may have been given
    /// (W-ClosureBorrow clause 7), or one received (`received_mut`). A rule that makes an `&mut`
    /// into such storage in another way gives it a loan, or a write through it is lost here.
    pub(super) fn frozen_storage(&self, loans: &BTreeSet<usize>) -> BTreeSet<usize> {
        let of = |excl: bool| {
            (loans.iter())
                .filter_map(|x| self.nodes.loans.get(x))
                .filter(move |l| l.excl == excl && !l.holder)
        };
        // An exclusive one may lend elsewhere than its place (`Loan::may`).
        let lent: BTreeSet<usize> = of(true)
            .flat_map(|l| l.base.iter().chain(l.may.values().flat_map(|s| &s.base)))
            .copied()
            .collect();
        (of(false).flat_map(|l| l.base.iter().copied()))
            .filter(|x| !lent.contains(x) && !self.received_mut(*x))
            .collect()
    }

    /// The loans a write reached through `through` (a `LoanPlace`'s) goes through, which it
    /// never ends: the exclusive ones (R-Loan clause 15). No write goes through a shared loan,
    /// which freezes what it lends (W-Type clause 15): a shared loan a write's place is reached
    /// through ends as any other where its place meets or holds what the write lands on. Every
    /// write's keep set starts here (assignments, `&mut`, operands, built-ins, handed values,
    /// code run).
    pub(super) fn gone_through(&self, through: &BTreeSet<usize>) -> BTreeSet<usize> {
        (through.iter().copied())
            .filter(|x| self.nodes.loans.get(x).is_some_and(|l| l.excl))
            .collect()
    }

    /// Whether the storage shared `loan` lends holds an `&mut` from outside pointing to one of
    /// `sources`, the referent nodes a write's element range lends from (R-Store clause 9): a
    /// chain of stand-ins from that storage reaches one (`r` of `&r`, `*r`'s). Not past an
    /// element range or a loan: a range of `*r`, or a borrow into one (`&*k` of a payload
    /// binder `k` of `*e`), meets the write's range only where `places_meet` says, and a loan
    /// made here is judged by the exclusive loans the write goes through (`freezes`).
    fn holds_source(&self, flow: &Flow, loan: &Loan, sources: &BTreeSet<usize>) -> bool {
        if sources.is_empty() || loan.holder {
            return false;
        }
        let stop = |x: usize| self.is_element(x) || self.nodes.loans.contains_key(&x);
        let mut work: Vec<usize> = (loan.base.iter().copied())
            .filter(|&b| self.locals[b].kind != LocalKind::Frame && !stop(b))
            .collect();
        let mut seen: BTreeSet<usize> = work.iter().copied().collect();
        while let Some(o) = work.pop() {
            for &x in flow.origins(o) {
                if sources.contains(&x) {
                    return true;
                }
                if !stop(x) && seen.insert(x) {
                    work.push(x);
                }
            }
        }
        false
    }

    /// Whether the storage shared `loan` lends holds one of the `&mut`s `through`: an exclusive
    /// loan, or a referent node an `&mut` from outside points to (`ended_by`). What an element
    /// range holds is what the storage it lends from holds (`contents`), never that storage,
    /// so a write landing on that storage freezes no range of it: `places_meet` judges those.
    /// A holder loan (K5) freezes nothing past the handle it lends.
    fn freezes(&self, flow: &Flow, loan: &Loan, through: &BTreeSet<usize>) -> bool {
        if through.is_empty() || loan.holder {
            return false;
        }
        let storage: BTreeSet<usize> = (loan.base.iter().copied())
            .filter(|&b| self.locals[b].kind != LocalKind::Frame)
            .collect();
        (self.contents(flow, &storage).iter()).any(|x| through.contains(x))
    }

    /// The exclusive loans of `held`, a holder's origins, held in the storage of no other: the
    /// `&mut`s it holds. A shared loan among them is none a write goes through (W-Type clause
    /// 15), so what the storage it lends holds is still the holder's.
    pub(super) fn own_exclusive(&self, flow: &Flow, held: &BTreeSet<usize>) -> Vec<usize> {
        let excl: Vec<usize> = (held.iter().copied())
            .filter(|x| self.nodes.loans.get(x).is_some_and(|l| l.excl))
            .collect();
        let lent: BTreeSet<usize> = (excl.iter())
            .flat_map(|l| self.nodes.loans[l].base.iter().copied())
            .collect();
        let below = self.contents(flow, &lent);
        excl.into_iter().filter(|x| !below.contains(x)).collect()
    }

    /// Whether two places, each with the borrows it lies below, are apart by their steps past
    /// one of those (R-Loan clause 30): distinct fields of what one value points to, though no
    /// path says where that is. A loan node stands for each time its site ran. Of two pointers
    /// one site gave, places lent at once overlap only where the later pointer was reached
    /// through the earlier place, which then lies on the way to the borrow: such a borrow says
    /// nothing.
    pub(super) fn apart_below(
        &self,
        (a, at): (&[Below], &[Step]),
        (b, bt): (&[Below], &[Step]),
    ) -> bool {
        (a.iter().filter(|x| b.contains(x))).any(|x| {
            let (Some(p), Some(q)) = (at.get(x.depth..), bt.get(x.depth..)) else {
                return false;
            };
            let again = |v: &usize| {
                let loan = self.nodes.loans.get(v);
                *v == x.of || loan.is_some_and(|l| l.below.iter().any(|y| y.of == x.of))
            };
            !range_paths_meet(p, q) && !self.gone_past(&[x.of]).iter().any(again)
        })
    }

    /// What two handed borrows lending places `a` and `b` share only as those places, where
    /// their paths are apart (R-Loan *Handing*, as *Exclusivity* compares loans): the storage
    /// both lie in, its variant nodes, and the loans both are taken through. What that storage
    /// holds borrows of is no part of either place: it is still compared by node.
    pub(super) fn places_apart(
        &self,
        flow: &Flow,
        a: &LoanPlace,
        b: &LoanPlace,
    ) -> BTreeSet<usize> {
        let bases = |ss: &[Spot]| -> BTreeSet<usize> {
            ss.iter().flat_map(|s| s.base.iter().copied()).collect()
        };
        // Two places of one storage, an element range among it, are apart by their paths there;
        // one below a range and another elsewhere, by where the range lies.
        let (ab, bb) = match a.base.is_disjoint(&b.base) {
            false
                if paths_meet(&a.path, &b.path)
                    && !self.apart_below((&a.below, &a.path), (&b.below, &b.path))
                    && !(a.route.as_ref().zip(b.route.as_ref()))
                        .is_some_and(|(a, b)| a.parts(b)) =>
            {
                return BTreeSet::new();
            }
            false => (a.base.clone(), b.base.clone()),
            true => {
                let (at, bt) = (self.place_spots(a), self.place_spots(b));
                let (ab, bb) = (bases(&at), bases(&bt));
                if !(ab.intersection(&bb)).all(|&x| spots_apart(&at, &bt, Some(x))) {
                    return BTreeSet::new();
                }
                (ab, bb)
            }
        };
        let shared: Vec<usize> = (ab.intersection(&bb).copied())
            .filter(|&x| self.locals[x].kind != LocalKind::Frame)
            .collect();
        let behind = self.contents(flow, &ab.union(&bb).copied().collect());
        let storage: Vec<usize> = (shared.into_iter())
            .filter(|x| !behind.contains(x))
            .collect();
        if storage.is_empty() {
            return BTreeSet::new();
        }
        let variants = storage
            .iter()
            .filter_map(|s| self.nodes.variants.get(s).copied());
        let loans = (a.through.intersection(&b.through)).filter(|x| !behind.contains(x));
        (storage.iter().copied())
            .chain(variants)
            .chain(loans.copied())
            .collect()
    }

    /// Of `reached`, what lies outside the storage of place `p`; nothing where elements lie on the
    /// way to it, whose range says more than their storage does (R-Disjoint), or a field of
    /// `self`, whose borrows lend at no known place, nor where a loan among them ended, whose
    /// place `p` no longer names.
    pub(super) fn past_place<'a>(
        &self,
        p: &LoanPlace,
        reached: impl Iterator<Item = &'a usize> + Clone,
    ) -> BTreeSet<usize> {
        if (reached.clone()).any(|x| self.ended_loan(*x).is_some()) {
            return BTreeSet::new();
        }
        let to: BTreeSet<usize> = (self.place_spots(p).iter())
            .flat_map(|s| s.base.iter().copied())
            .collect();
        // The places themselves name the ranges, which `to` holds the storage of instead.
        let vague = |x: &usize| self.is_element(*x) || self.self_deps == Some(*x);
        let may = p.may.values().flat_map(|s| &s.base);
        let lent = (p.through.iter())
            .filter_map(|l| self.nodes.loans.get(l))
            .flat_map(|l| &l.base);
        let named = (p.base.iter()).chain(may).chain(lent);
        if to.is_empty() || named.chain(&to).any(vague) || p.path.iter().any(path::is_elements) {
            return BTreeSet::new();
        }
        reached.filter(|x| !to.contains(x)).copied().collect()
    }

    /// Of `both`, what a value holding `origins` and no `&mut` reaches and other code writes
    /// (an `&mut` of place `p`, if one), the storage it does not reach where that is written
    /// (R-Loan *Handing*). A borrow of storage this code may write is a loan wherever it is
    /// held, or no write would end it (R-Loan clause 14), and none but this code borrows what an
    /// `&mut` it received points to (clause 11). So the value gets there by its loans alone:
    /// each lends a part apart from `p`, or, of an `&mut`'s referent, there is none. What a
    /// received `&` points to nothing writes where its type is `frozen` (W-Type clause 15).
    pub(super) fn held_apart(
        &self,
        flow: &Flow,
        p: Option<&LoanPlace>,
        both: &BTreeSet<usize>,
        origins: &BTreeSet<usize>,
        frozen: impl Fn(&Ty) -> bool,
    ) -> BTreeSet<usize> {
        let held = self.handed_loans(flow, std::slice::from_ref(origins));
        let lent: Vec<(&Loan, Vec<Spot>)> = (self.lent_from(&held).iter())
            .map(|l| &self.nodes.loans[l])
            .map(|l| (l, self.spots_of((&l.base, &l.path), l.may.values())))
            .collect();
        let written = p.map_or_else(Vec::new, |p| self.place_spots(p));
        let bases: BTreeSet<usize> = (written.iter()).flat_map(|s| s.base.clone()).collect();
        let behind = self.contents(flow, &bases);
        // A borrow through a field of `self` lends in what its fields borrow, at no known place
        // (`state_target`).
        let below_self = |x: usize| self.self_deps.filter(|_| self.self_stands.contains(&x));
        let received = |x: usize| match self.locals[x].kind {
            LocalKind::Referent => match self.locals[x].ty() {
                Ty::Borrow(m, ..) => Some(*m),
                _ => None,
            },
            _ => None,
        };
        let apart = |x: usize| {
            if received(x) == Some(Mutability::Shared) {
                return frozen(self.locals[x].ty());
            }
            let (mut any, mut meets) = (false, false);
            for (l, at) in &lent {
                let whole = l.behind.contains(&x)
                    || (below_self(x)).is_some_and(|d| at.iter().any(|s| s.base.contains(&d)));
                if whole || at.iter().any(|s| s.base.contains(&x)) {
                    any = true;
                    meets |= whole || !spots_apart(&written, at, Some(x));
                }
            }
            match any {
                true => !meets && !behind.contains(&x),
                false => received(x).is_some() && !flow.reach(flow.origins(x)).contains(&x),
            }
        };
        // An element range the value reaches stands for the storage it lends from.
        let storage: Vec<usize> = (both.union(&bases).copied())
            .filter(|&x| apart(x))
            .collect();
        if storage.is_empty() {
            return BTreeSet::new();
        }
        let variants = (storage.iter()).filter_map(|s| self.nodes.variants.get(s).copied());
        let through = p.into_iter().flat_map(|p| p.through.intersection(&held));
        (storage.iter().copied())
            .chain(variants)
            .chain(through.copied().filter(|l| !behind.contains(l)))
            .collect()
    }

    /// Argument `a` of the call at `call`, the `i`th (from 1), as a report names it: a method's
    /// receiver as the receiver, with the place it names (`user_place`), else as written (an
    /// indexed one, `v[i]`); any other as its call's author reads it (`syntax::call_arg`).
    pub(super) fn arg_name(&self, a: &Expr, i: usize, call: Span) -> String {
        if !self.call_args.get(&a.id).is_some_and(|u| u.receiver) {
            return crate::syntax::call_arg(call, i);
        }
        let place = (super::facts::user_place(a))
            .unwrap_or_else(|| crate::syntax::written(a.span, &print::expr(a)));
        format!("the receiver `{place}`")
    }
}

/// The element ranges among `base`, and the storage.
fn split_elements(ctx: &Ctx, base: &BTreeSet<usize>) -> (Vec<usize>, BTreeSet<usize>) {
    let mut els = Vec::new();
    let mut rest = base.clone();
    rest.retain(|&x| {
        let e = ctx.is_element(x);
        if e {
            els.push(x);
        }
        !e
    });
    (els, rest)
}

impl Ctx {
    /// Those of the loans `held` that say where what holds them points: not an `&mut` another
    /// of them is taken through.
    pub(super) fn lent_from(&self, held: &BTreeSet<usize>) -> Vec<usize> {
        let loan = |l: &usize| self.nodes.loans.get(l);
        let through = |l: &usize| held.iter().filter_map(loan).any(|o| o.via.contains(l));
        (held.iter().copied())
            .filter(|l| !(loan(l).is_some_and(|x| x.excl) && through(l)))
            .collect()
    }

    /// Where in storage what place `base` at `path`, or one of `may`, names lies: an element
    /// range's elements where that range does.
    pub(super) fn spots_of<'a>(
        &self,
        (base, path): (&BTreeSet<usize>, &[Step]),
        may: impl Iterator<Item = &'a Spot>,
    ) -> Vec<Spot> {
        let mut out = Vec::new();
        let mut add = |base: &BTreeSet<usize>, path: &[Step]| {
            let (els, base) = split_elements(self, base);
            out.extend(
                els.iter()
                    .flat_map(|e| self.nodes.elements[e].at.iter().cloned()),
            );
            if !base.is_empty() {
                let path = path.to_vec();
                out.push(Spot { base, path });
            }
        };
        add(base, path);
        may.for_each(|s| add(&s.base, &s.path));
        out
    }

    /// `spots_of` a place, which what `depth` steps past is written below.
    pub(super) fn place_spots(&self, lp: &LoanPlace) -> Vec<Spot> {
        let may: Vec<Spot> = lp.spots().map(|(_, s)| s).collect();
        self.spots_of((&lp.base, &lp.path), may.iter())
    }

    /// Those of `loans` a pointer may hold, or not (`Loan::repoint`), each with the loan whose
    /// place it is: what an `&mut` taken through them may lend, beside the place its own names.
    pub(super) fn given<'a>(
        &'a self,
        loans: &'a BTreeSet<usize>,
    ) -> impl Iterator<Item = (usize, &'a Loan)> {
        (loans.iter()).filter_map(|&l| {
            let loan = self.nodes.loans.get(&l)?;
            match loan.repoint? {
                Repoint::Given => Some((l, loan)),
                Repoint::Past(of) => Some((l, self.nodes.loans.get(&of)?)),
            }
        })
    }

    /// The places of those of `loans` a pointer may hold (`given`), each whole: what code going
    /// through them at no path it says may reach (`LoanPlace::may`).
    pub(super) fn given_whole(&self, loans: &BTreeSet<usize>) -> BTreeMap<Way, Spot> {
        (self.given(loans))
            .map(|(g, l)| ((g, g), l.spot()))
            .collect()
    }

    /// Of a borrow holding `origins` that just took loan `l`: where the pointer it was taken
    /// through may point, `l` says, at the place borrowed there (`Loan::may`), and what that
    /// pointer may hold is none of the borrow's.
    fn told_by(&self, l: usize, origins: &mut BTreeSet<usize>) {
        for &(g, _) in self.nodes.loans[&l].may.keys() {
            origins.remove(&g);
        }
    }

    /// The exclusive loans each holder may still hold where paths `a` and `b` join: one it holds
    /// itself on a path, taken through no other it holds there, where it holds one taken
    /// through it on the other. Read off the joined origins, a loan taken through another
    /// stands for it (`direct_loan`), as in a reborrow, which holds them all; a pointer
    /// re-pointed on one path only (`match &mut at.next { Some(n) => at = &mut **n, None => ()
    /// }`) is on the other still where it was.
    pub(super) fn held_past(&self, a: &Flow, b: &Flow) -> Vec<(usize, usize)> {
        let loans = &self.nodes.loans;
        let mut holders = BTreeSet::new();
        for (x, y) in [(a, b), (b, a)] {
            for (l, hs) in x.origins.loans_apart(&y.origins) {
                let Some(loan) = loans.get(&l).filter(|l| l.excl && l.repoint.is_none()) else {
                    continue;
                };
                holders.extend((hs.iter().copied()).filter(|&h| {
                    let other = y.origins(h);
                    !other.contains(&l) && loan.via.iter().any(|v| other.contains(v))
                }));
            }
        }
        let mut out = Vec::new();
        for h in holders {
            for (x, y) in [(a, b), (b, a)] {
                let still = self.held_still(x, x.origins(h), (y, y.origins(h)));
                out.extend(still.into_iter().map(|l| (h, l)));
            }
        }
        out
    }

    /// The exclusive loans a pointer holding `origins` in `flow` holds itself, taken through no
    /// other it holds there, that one of what it holds in the other flow was taken through.
    pub(super) fn held_still(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        (other, theirs): (&Flow, &BTreeSet<usize>),
    ) -> Vec<usize> {
        let loans = &self.nodes.loans;
        let own = |f, origins| {
            let mut own = self.own_loans(f, origins);
            own.retain(|l| loans[l].excl);
            own
        };
        let theirs = own(other, theirs);
        if theirs.iter().all(|o| loans[o].via.is_disjoint(origins)) {
            return Vec::new();
        }
        (self.top_loans(&own(flow, origins)))
            .filter(|l| theirs.iter().any(|o| loans[o].via.contains(l)))
            .collect()
    }

    /// Where in `storage` the `&mut`s that the exclusive `loans` lent may lead: the steps that all
    /// of these have in common, and some unknown ones; unknown from the first where some of it is
    /// lent by none, or by one that lends another place instead.
    fn shared_path<'a>(
        &self,
        loans: impl Iterator<Item = &'a usize>,
        storage: &BTreeSet<usize>,
    ) -> Vec<Step> {
        let mut path: Option<Vec<Step>> = None;
        let mut left = storage.clone();
        for loan in loans.filter_map(|l| self.nodes.loans.get(l)) {
            if loan.base.is_disjoint(storage) {
                continue;
            }
            if loan.holder || loan.repoint.is_some() || !loan.may.is_empty() {
                return vec![Step::Any];
            }
            left.retain(|x| !loan.base.contains(x) || loan.behind.contains(x));
            match &mut path {
                Some(p) => _ = join_into(p, &loan.path),
                None => path = Some(loan.path.clone()),
            }
        }
        let mut path = path.filter(|_| left.is_empty()).unwrap_or_default();
        if path.last() != Some(&Step::Any) {
            path.push(Step::Any);
        }
        path
    }

    /// The node a pointer that may still hold exclusive loan `l` holds (`Repoint::Past`), made
    /// where a join first finds one.
    pub(super) fn past_node(&mut self, l: usize) -> usize {
        let p = self.loan_node(LoanAt::Past(l), String::new);
        self.nodes.loans.entry(p).or_insert_with(|| Loan {
            repoint: Some(Repoint::Past(l)),
            ..LoanPlace::default().loan(true, String::new(), Span::default(), None)
        });
        p
    }

    /// The loan of the `&mut` that capture `nid` of the closure this context is the body of,
    /// labelled `holder`, may have been given before the body runs, of its `nth` place: `path`
    /// below storage `of` (`Loan::repoint`), which the code borrows at `span`. It lies outside
    /// the closure, as its captures do.
    pub(super) fn repoint_loan(
        &mut self,
        (nid, nth): (usize, usize),
        (of, path): (usize, Vec<Step>),
        holder: &str,
        span: Span,
    ) -> usize {
        let mut what = format!("&mut {}", self.locals[of].label());
        for s in &path {
            if let Step::Field(f) = s {
                what.push('.');
                what.push_str(f);
            }
        }
        let at = LoanAt::Repoint { capture: nid, nth };
        let l = self.loan_node(at, || holder.to_string());
        self.locals[l].captured = true;
        let at = LoanPlace {
            base: BTreeSet::from([of]),
            path,
            ..LoanPlace::default()
        };
        let loan = Loan {
            repoint: Some(Repoint::Given),
            ..at.loan(true, what, span, None)
        };
        self.nodes.loans.insert(l, loan);
        l
    }

    /// The loan node of `at`, made on its first check and named by its borrow as written
    /// (`name`), as R-Loan's diagnostics name a loan: a diagnostic naming the node or its dead
    /// generation names that borrow, never the node kind (decision 7320).
    pub(super) fn loan_node(&mut self, at: LoanAt, name: impl FnOnce() -> String) -> usize {
        if let Some(&l) = self.nodes.loan_sites.get(&at) {
            return l;
        }
        let l = self.locals.len();
        self.locals
            .push(LocalInfo::node(name(), LocalKind::Loan, self.level));
        self.nodes.loan_sites.insert(at, l);
        l
    }

    /// The place a borrow of type `ty` holding `origins` lends as *Handing* compares it: its
    /// own loan's place (`target_of`), `through` every loan that one refines. `None` for any
    /// other value, or a borrow lending no one loan's place. In a generic handler's clause a
    /// value of a type naming a type parameter, such as an item a nested trait op returned, is
    /// compared so too: whatever borrows it holds come from that one loan (generic handlers
    /// are outside Kernel W).
    pub(super) fn handed_place(
        &self,
        flow: &Flow,
        ty: &Ty,
        origins: &BTreeSet<usize>,
    ) -> Option<LoanPlace> {
        let generic = self.clause.is_some() && super::index::names_param(ty);
        if !(matches!(ty, Ty::Borrow(..)) || generic) || self.nodes.loans.is_empty() {
            return None;
        }
        let l = self.direct_loan(&self.own_loans(flow, origins))?;
        let loan = &self.nodes.loans[&l];
        let mut through = BTreeSet::new();
        let mut work: Vec<usize> = loan.via.iter().copied().collect();
        while let Some(v) = work.pop() {
            if through.insert(v) {
                work.extend(self.nodes.loans.get(&v).into_iter().flat_map(|x| &x.via));
            }
        }
        Some(LoanPlace {
            base: loan.base.clone(),
            behind: loan.behind.clone(),
            path: loan.path.clone(),
            depth: None,
            through,
            may: loan.may.clone(),
            below: loan.below.clone(),
            route: flow.routes.get(&l).cloned(),
            lent_by: Vec::new(),
        })
    }
}

impl Loan {
    /// The place it lends, with the loans it was taken through.
    fn place(&self) -> LoanPlace {
        LoanPlace {
            base: self.base.clone(),
            behind: self.behind.clone(),
            path: self.path.clone(),
            depth: None,
            through: self.via.clone(),
            may: self.may.clone(),
            below: self.below.clone(),
            route: None,
            lent_by: Vec::new(),
        }
    }

    /// The place it lends, without what lies behind.
    pub(super) fn spot(&self) -> Spot {
        Spot {
            base: self.base.clone(),
            path: self.path.clone(),
        }
    }

    /// Taken at `lp`, it lends instead what `lp` may be instead.
    fn lend_instead(&mut self, lp: &LoanPlace) {
        for (g, s) in lp.spots() {
            join_spot(&mut self.may, g, s);
        }
    }
}

/// The places `lp` may be instead (`LoanPlace::spots`), each as a place of its own.
fn instead(lp: &LoanPlace) -> Vec<(usize, LoanPlace)> {
    (lp.spots())
        .map(|((g, _), s)| {
            let at = LoanPlace {
                base: s.base,
                path: s.path,
                ..LoanPlace::default()
            };
            (g, at)
        })
        .collect()
}

pub(super) const PAR_RACE: &str = "this writes storage the branches of `par` share: a data race";

/// The receiver and the expressions that lend its place. Follow the array operand of
/// `array_ref(&v, i)` or `array_mut(&mut v, i)`, never the index or another call's arguments.
pub(super) fn receiver_spine(a: &Expr) -> impl Iterator<Item = ExprId> {
    std::iter::successors(Some(a), |e| match &e.kind {
        ExprKind::Borrow(_, p) | ExprKind::Deref(p, _) | ExprKind::Field(p, _) => Some(p.as_ref()),
        ExprKind::Call { callee, args, .. }
            if callee == ArrayOp::Ref.name() || callee == ArrayOp::Mut.name() =>
        {
            args.first()
        }
        _ => None,
    })
    .map(|e| e.id)
}

/// The operand of `a` a call reserves and activates (R-Loan clause 16): `x` for an explicit
/// view `array_view_mut(x)` of an `&mut p` or a place holding one, which lends exactly what `x`
/// does (R-Array *Views*), so that `byte_set(array_view_mut(&mut b), i, byte_at(array_view(&b),
/// j))` is `&mut b`'s two-phase borrow; `a` itself otherwise.
pub(super) fn reserved_operand(a: &Expr) -> &Expr {
    if let ExprKind::Call { callee, args, .. } = &a.kind
        && callee == ArrayOp::ViewMut.name()
        && let [x] = &args[..]
        && (matches!(x.kind, ExprKind::Borrow(Mutability::Mut, _)) || x.is_place())
    {
        return x;
    }
    a
}
