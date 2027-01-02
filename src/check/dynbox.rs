//! First-class closures (R-Dyn): `dyn[c] |…| { … }` boxes a closure literal with its captures by
//! value, and a call of a `Box[r] dyn fn[c̄](τ̄) -> τ` reads only that type: it takes what the
//! type admits (`dyn_call`), and the literal holds its body within that (`dyn_within_type`).

use super::*;

/// The names a boxed closure's body takes from where it is boxed (`free_names`, its own
/// parameters and capabilities in scope): those bound to locals there are its captures, copied
/// or moved into the box (R-Dyn clause 3). The interpreter and native code box the same set the
/// checker judged.
pub fn dyn_capture_names<'e>(
    caps: &'e [CapParam],
    params: &'e [Param],
    body: &'e Block,
) -> Vec<&'e str> {
    let binders =
        (caps.iter().map(|c| c.name.as_str())).chain(params.iter().map(|p| p.name.as_str()));
    let mut names: Vec<&str> = free_names(binders, body).into_iter().collect();
    names.sort_unstable();
    names
}

impl<'p> Checker<'p> {
    /// R-Dyn clauses 1–4 and 6: the closure literal `closure` boxed through allocator `cap`.
    pub(super) fn check_dyn(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        cap: &CapArg,
        (mutability, holds): (Mutability, DynHolds),
        closure: &Expr,
        span: Span,
    ) -> ExprInfo {
        let ExprKind::Closure {
            rparams,
            caps,
            params,
            ret,
            body,
            moves,
        } = &closure.kind
        else {
            unreachable!("the parser boxes only closure literals")
        };
        // A box takes its captures by value already; a `move(…)` list is a task's (R-Held).
        _ = self.moved_captures(ctx, flow, moves, closure.id);
        let Some(got) = self.alloc_cap(ctx, flow, "dyn", cap) else {
            return ExprInfo::of(Ty::Error);
        };
        let region = super::builtins::alloc_region(&got[0]);
        // Clause 6: its `for<…>` binders are its type's, each call's instantiation; the body is
        // checked with each its own region, as a closure literal's.
        let mut fty = self.closure_ty(ctx, rparams, caps, params, (ret, span));
        // Its captures are the names `dyn_capture_names` gives, the set a run boxes: a name its
        // own parameter or capability shadows is none (W-Move would take a box it leaves).
        let names = dyn_capture_names(caps, params, body);
        let used = names.iter().copied().collect();
        let sig = self.check_closure(
            ctx,
            flow,
            (rparams, &fty),
            params,
            (body, &used),
            span,
            closure.id.item,
            true,
            (closure.id, &[]),
        );
        self.dyn_within_type(ctx, &sig, (caps, mutability, &fty), body, span);
        // Clause 3: what the box holds. A portable copy that reaches no region handle and
        // writes through no borrow, or another `dyn` box in the same region, which it owns: so
        // a box is portable whatever it captured. Only a box whose type says `&` may hold a
        // borrow among them.
        let mut origins = BTreeSet::new();
        let mut moved = Vec::new();
        for (n, t) in &sig.captured {
            let boxed_here = matches!(t, Ty::Dyn(r, ..) if *r == region);
            let mut handles = BTreeSet::new();
            self.idx.ref_regions(t, &mut handles);
            let plain = self.is_copy(t)
                && self.portable(t)
                && !self.has_mut_borrow(t)
                && handles.is_empty()
                && !matches!(t, Ty::Fn(..));
            if !(plain || boxed_here) {
                let msg = format!(
                    "the boxed closure captures `{n}: {t}`; a `dyn` closure's environment holds portable copies that reach no region handle and write through no borrow, and `dyn` boxes in its own region `{region}`"
                );
                self.err(Rule::Dyn, span, msg);
                continue;
            }
            if holds == DynHolds::Owned && self.carries_borrow(t) {
                let msg = format!(
                    "the boxed closure captures `{n}: {t}`, which may hold a borrow, into a `dyn` box whose type holds none (Rust's `'static` default): mark the box's type as one that may hold borrows, `Box<dyn Fn(…) + &>`, or capture what the borrow points to by value"
                );
                self.err(Rule::Dyn, span, msg);
                continue;
            }
            let Some(&Binding::Local(id)) = ctx.lookup(n) else {
                continue;
            };
            origins.extend(flow.reach(flow.origins(id)));
            if boxed_here {
                moved.push(id);
            }
        }
        // What the box holds, for a run to lay it out as native code does (`Index::dyn_layout`):
        // each capture the interpreter and lowering copy in, at its type here.
        let held = (names.into_iter())
            .filter_map(|n| match ctx.lookup(n) {
                Some(&Binding::Local(id)) => Some(ctx.locals[id].ty().clone()),
                _ => None,
            })
            .collect();
        self.literals.dyns.insert(closure.id, held);
        // The moved boxes are the new box's now (W-Move on a later use).
        for id in moved {
            self.consume_local(ctx, flow, id);
        }
        // A box's type shows no `portable`: what it may hold is clause 3's, not its `fn` shape's.
        fty.portable = false;
        let ty = Ty::Dyn(region, mutability, holds, Box::new(fty));
        let v = ExprInfo::of(ty).with_origins(origins);
        // Its capability is used once the closure is checked, as `new`'s once its operands are
        // (R-Owner, R-Escape; an owner's writes, `recheck_caps`).
        if !self.recheck_caps(ctx, flow, std::slice::from_ref(cap), &got) {
            return v;
        }
        // Clause 1: the environment is allocated as `new[c]` allocates.
        let here = self.check_allocation(ctx, flow, &got, &v, &format!("dyn[{cap}]"), span);
        let mut v = v;
        v.eff.join(here);
        v
    }

    /// R-Dyn clauses 2 and 4: a call reads only the type, so the body's summary must be within
    /// what `dyn_call` takes from it (clause 8). Both summaries are destructured whole: a
    /// component either gains is a build error here until it says how a `dyn` type bounds it.
    fn dyn_within_type(
        &mut self,
        ctx: &Ctx,
        sig: &ClosureSig,
        (row, mutability, fty): (&[CapParam], Mutability, &FnTy),
        body: &Block,
        span: Span,
    ) {
        let ClosureSig {
            // Its effect where a call runs it, but for its capability parameters', which a call
            // supplies and takes (R-Call).
            eff: at_call,
            // What the box holds is clause 3's (`check_dyn`), which rejects a captured `fn`
            // value, and with it the enclosing callbacks the body could call, their envelopes
            // and what it holds across them.
            captured: _,
            self_fields: _,
            opaque: _,
            unseen: _,
            callbacks: _,
            pins: _,
            // The enclosing capabilities it uses: `outer`, below, from `at_call`'s instances.
            cap_sigs: _,
            cap_tokens: _,
            // A box's captures are its own copies.
            read_only: _,
            writes,
            // A call writes what its parameter types name, and with `mut` the box; captures
            // hold no handle (clause 3), so what else the body writes it allocated itself.
            puts: _,
            captured_puts: _,
            holds_params,
            // Among those.
            moves_params: _,
            cap_param_uids,
            // Its own parameters' (`loans_params`): it captures no capability.
            param_backs: _,
            own_backs: _,
            own_given: _,
            borrows_out,
            // A box's captures are its own copies (clause 3), so it writes no shape outside it.
            keeps_shapes: _,
            // Clause 4: called later, anywhere, by code that cannot see what its exit left in
            // what it received (`leave_unit`): reported here.
            ended,
            // And may be called again: what its body ended in what it captured.
            captures_ended,
            // A move list is written only on a `held` argument (R-Held clause 4), never a box's.
            moved: _,
            // Only a literal's body leaves held tasks for the code it is written in, never a
            // box's (`check_closure`'s `by_value`).
            held: _,
            // Clause 2, below: the glue of the enclosing code's type parameters it destroys.
            destroys,
            // A box's call runs no literal by name: what it may do is the rest of this.
            site: _,
        } = sig;
        let Eff {
            // The supplied capabilities', which a call takes (R-Call); another instance's are
            // an enclosing capability's, found by `outer`.
            aborts: _,
            raises: _,
            susp: _,
            // Judged by `strict_why`, `names` and `unjudged` below.
            strict: _,
            atoms: _,
            loans: _,
            // A call reads every region its arguments reach (`dyn_call`); captures hold no
            // handle, so the rest is storage the body allocated itself, fresh at each call.
            gets: _,
            // Instances it enters, suspends on or runs as a backing: its capability
            // parameters', which a call supplies, its own `with`s', or an enclosing
            // capability's, which it uses (`caps`).
            resumes: _,
            enters: _,
            backs: _,
            susp_on: _,
            cleanup_on: _,
            cleanup_handed: _,
            cleanup_calls: _,
            // Its capability parameters' edges are its call's (R-Call). A record's two
            // capabilities are both parameters, which `unjudged` refuses below: the box
            // captures no capability and no callback, and a `with` of its body is judged there.
            takes: _,
            kept: _,
            caps,
            // A supplied capability's, which a call takes (R-Call), or the enclosing clause's
            // receiver loan, which the body does not run under: each call is a scheduling point
            // where it runs.
            held: _,
            // Every call's.
            diverge: _,
            sched: _,
            // A callback it calls is a captured `fn` value (clause 3).
            calls: _,
            given: _,
            // Diagnostics only.
            sites: _,
            why: _,
        } = at_call;
        // Clause 2: its capabilities are its parameters, supplied per call; one of the code it
        // is written in is none a call supplies.
        let outer: Vec<(&str, &CapInfo)> = (ctx.scope_caps())
            .filter(|(_, c)| caps.contains(&c.uid))
            .collect();
        for (n, _) in &outer {
            let msg = format!(
                "the boxed closure uses capability `{n}` of the code it is written in; a `dyn` closure holds no capability: name `{n}` in its type's row, and each call supplies one"
            );
            self.err(Rule::Dyn, span, msg);
        }
        // Clause 2: a caller reads only the type's row, the effects of `c̄`, so the body runs
        // nothing else: the bound `names only {c̄'s effects} ground {diverge}`, `diverge` being
        // every call's (clause 8); a wildcard is only a capability's row, and an enclosing
        // capability's atoms are reported above.
        let reported =
            |a: &Atom| (outer.iter()).any(|(_, c)| c.sig.atom() == *a || c.sig.row.contains(a));
        let bound = Bound {
            names: Names::only(row.iter().map(|c| c.effect.as_str()), &self.idx),
            ground: Ground::of(&[GroundAtom::Diverge]),
            edges: Edges::ALL,
        };
        let declared = |a: &Atom| match a {
            Atom::Rest { .. } => true,
            Atom::Ground(_) | Atom::Named(_) => reported(a) || bound_admits(&bound, a, &self.idx),
        };
        let undeclared: Vec<Atom> = (sig.eff.names().into_iter())
            .filter(|a| !declared(a))
            .collect();
        if !undeclared.is_empty() {
            let shown: Vec<String> = undeclared.iter().map(|a| format!("`{a}`")).collect();
            let msg = format!(
                "the boxed closure runs {}, outside its type's row (the effects of its capability parameters)",
                shown.join(", ")
            );
            let notes = (undeclared.iter())
                .filter_map(|a| sig.eff.site_of(a).map(|span| (a, span)))
                .map(|(a, span)| Note {
                    span,
                    msg: format!("it runs `{a}` here"),
                    surface: None,
                })
                .collect();
            self.err_noted(Rule::Dyn, span, msg, notes);
        }
        // Clause 2: the glue of a value of the enclosing code's type parameter runs wherever the
        // box is called, though its reach is charged where that code is instantiated (R-NoAmbient
        // clause 3): nothing its type's row says.
        let glue: Vec<String> = (destroys.iter())
            .filter(|n| self.needs_drop(&Ty::Param((*n).clone())))
            .cloned()
            .collect();
        for n in glue {
            let msg = format!(
                "the boxed closure destroys values of `{n}`, whose drop glue runs wherever the box is called and is charged where this code is instantiated, outside its type's row"
            );
            self.err(Rule::Dyn, span, msg);
        }
        if walk::self_named(body).is_some() {
            let msg = "the boxed closure names `self`; a `dyn` closure captures only locals";
            self.err(Rule::Dyn, span, msg);
        }
        if walk::any_expr(body, |e| matches!(e.kind, ExprKind::Abort(_))) {
            let msg = "the boxed closure leaves its clause with `abort`; a `dyn` closure may run after the clause has returned";
            self.err(Rule::Dyn, span, msg);
        }
        // Clause 4: only a `dyn mut` closure writes its environment, which its calls then need
        // exclusively (Rust's `FnMut`).
        if !mutability.is_mut() && !writes.is_empty() {
            let msg = "the boxed closure writes its captures (or calls a captured `dyn mut` box); write `dyn[…] mut` for a closure whose calls write its environment";
            self.err(Rule::Dyn, span, msg);
        }
        // Clause 4: called later, anywhere: it returns no borrow and stores none.
        if self.idx.carries_borrow(&fty.ret) {
            let msg = format!(
                "the boxed closure's result `{}` carries a borrow, which a `dyn` closure's never does: its type cannot say what the result borrows; return the element by value (a `copy` type) or its index",
                fty.ret
            );
            self.err(Rule::Dyn, span, msg);
        } else if *borrows_out {
            let msg = "the boxed closure stores a borrow where it outlives the call; a `dyn` closure stores none, its parameters' referents included: copy out what it keeps";
            self.err(Rule::Dyn, span, msg);
        }
        for e in ended.iter().chain(captures_ended) {
            self.report_ended(e);
        }
        // Clause 4: the call cannot check what it holds of its arguments across a migration.
        if !holds_params.is_empty() {
            let msg = "the boxed closure holds an argument's referent across a point that may move the task; its calls cannot check that";
            self.err(Rule::Dyn, span, msg);
        }
        // Clause 4: a call takes the migrations of the capabilities it supplies, and no other:
        // the body is unseen there (`Unseen::Opaque`, R-Unseen), so what it does by itself (a
        // migrating handler it installs, a callee that may move the task) is held to that view:
        // every call is a scheduling point, but none moves the task the type does not show.
        let param = |c: &Cause| match c {
            Cause::Cap(u, _) | Cause::Moves(u, _) => cap_param_uids.contains(u),
            Cause::Iface(_) | Cause::Fixed => false,
        };
        let own: Fact = (at_call.strict_why().iter())
            .filter(|c| !param(c))
            .cloned()
            .collect();
        let acts = Acts {
            sched: at_call.sched,
            moves: at_call.migrates() && !own.is_empty(),
        };
        if acts.beyond(Unseen::Opaque.view()).is_some() {
            let msg = "the boxed closure may move the task to another thread other than through a capability parameter (a migrating handler it installs, or a callee that may move the task); its type does not show that, so no call can check what it holds across it";
            self.err_blamed(Rule::Dyn, span, msg, Vec::new(), vec![own]);
        }
        // Clause 4: a borrow of a capability parameter's state live where another, or a pending
        // child, may enter it is its call's to check against what it supplies, and a call reads
        // only the type.
        if sig.lends_own() {
            let msg = "the boxed closure holds a borrow of a capability parameter's state where another capability parameter may enter that instance; its type does not show that, so no call can check what it supplies";
            self.err(Rule::Dyn, span, msg);
        }
        // Nor one held where the backing of an owner it is handed runs.
        if sig.loans_params() {
            let msg = "the boxed closure holds a loan of a capability parameter where the backing of an owner it is handed runs; its type does not show that, so no call can check what it supplies";
            self.err(Rule::Dyn, span, msg);
        }
        // Nor that it hands an op of one capability parameter code entering another.
        if sig.pairs_own(true) {
            let msg = "the boxed closure hands an op of one of its capability parameters a closure that may enter another: its type does not show that, so no call can check that it supplies two instances (R-NoReentry)";
            self.err(Rule::Dyn, span, msg);
        }
    }

    /// R-Dyn clause 8: what a call of a box takes from its type alone, its body being unknown
    /// here; the literal held the body within this (`dyn_within_type`). Besides, as every call
    /// of a body unknown here, the supplied capabilities' edges (R-Call) and the backings of the
    /// owners its arguments hand (R-Owner clause 9).
    pub(super) fn dyn_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (callee, pts, span): (&str, &[Ty], Span),
        row: &[CapParam],
        a: &super::calls::Args,
        here: &mut Eff,
    ) {
        // It may write what its parameter types name and read the region storage of what it is
        // handed, as a perform's clause may (R-Spawn, R-RegionRef).
        self.unseen_body_writes(ctx, flow, pts, span);
        for t in &a.tys {
            self.idx.ref_regions(t, &mut here.gets);
        }
        // A box may reach itself through a store, with no call-graph cycle; and its body is
        // unseen code no type says reaches no scheduling point (R-Unseen).
        here.may_diverge(fixed());
        Unseen::Opaque.run(here);
        // A suspending call's frame comes from the `Alloc` it is supplied (R-FrameAlloc).
        let names_alloc = self.idx.frame_cap(row).is_some();
        if !here.susp.is_empty() && !names_alloc {
            let msg = format!(
                "this call of `{callee}` may suspend, and a boxed closure's frame is not static: its type takes an `Alloc` capability parameter, from which each call's frame comes"
            );
            let why = vec![here.susp_why(|_| true)];
            self.err_blamed(Rule::FrameAlloc, span, msg, Vec::new(), why);
        }
    }
}
