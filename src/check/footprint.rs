//! Footprints (design §5.1, core.md R-Footprint): which fields behind an `&mut` parameter a
//! function may write, whether it may write the element storage they hold, and whether it may
//! change a shape there, inferred from its body and published in its summary, so a call
//! forgets only the facts, ends only the loans and retires only the shapes its footprint
//! covers.

use super::*;

impl Checker<'_> {
    /// The footprint, empty so far, of `local`, a parameter of the body or a capture of the
    /// closure to be checked: an `&mut`, or a borrow of a mutex whose payload holds one, written
    /// through that payload's `&mut`s alone, under the lock (clause 11).
    pub(super) fn param_foot(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (index, local): (usize, usize),
    ) -> Option<ParamFoot> {
        let entry = flow.origins(local);
        let written =
            |from: &BTreeSet<usize>| self.mut_reach(ctx, flow, from.clone(), Grain::Nodes);
        let (referents, written) = match ctx.locals[local].ty() {
            Ty::Borrow(Mutability::Mut, ..) => {
                let w = written(entry);
                (w.clone(), w)
            }
            t @ Ty::Borrow(Mutability::Shared, ..) if self.locks_mut(t) => {
                let holders = self.lock_holders(ctx, flow, entry);
                (
                    entry | &self.behind_mut(ctx, flow, &holders),
                    written(entry),
                )
            }
            _ => return None,
        };
        Some(ParamFoot {
            index,
            local,
            referents,
            written,
            foot: Footprint::NONE.clone(),
            moves: false,
        })
    }

    /// Records that the body may write `place`, and every field below it, for each `&mut`
    /// parameter whose referent the place's storage includes: the path after `*p` when the
    /// place reads through `p` itself, else (through an alias) everything. A place in raw
    /// storage is a raw write.
    pub(super) fn note_write(&self, ctx: &mut Ctx, flow: &Flow, place: &Expr, foot: &Footprint) {
        if !ctx.records_writes() {
            return;
        }
        let storage = self.place_storage(ctx, flow, place);
        if !matches!(place.kind, ExprKind::Var(_)) && ctx.raw_storage(&storage) {
            if foot != Footprint::NONE {
                self.note_raw_write(ctx);
            }
            return;
        }
        let path = self.param_path(ctx, place);
        for pf in &mut ctx.param_foots {
            if pf.foot.is_all() || pf.referents.is_disjoint(&storage) {
                continue;
            }
            match &path {
                Some((root, p)) if *root == pf.local => pf.foot.add_under(p, foot),
                _ => pf.foot = Footprint::All,
            }
        }
    }

    /// `note_write` of a place lent to code that may write `foot` of it: it writes past the
    /// `&mut`s the place holds too, which a parameter's own path covers and no name of the way
    /// there has said (`let q = p.r; let m = &mut q; w(&mut m)`, clause 12).
    pub(super) fn note_lent(&self, ctx: &mut Ctx, flow: &Flow, place: &Expr, foot: &Footprint) {
        self.note_write(ctx, flow, place, foot);
        if !ctx.records_writes()
            || foot == Footprint::NONE
            || ctx.param_foots.iter().all(|pf| pf.foot.is_all())
        {
            return;
        }
        let storage = self.place_storage(ctx, flow, place);
        let past = self.mut_reach(ctx, flow, storage, Grain::Nodes);
        let root = self.param_path(ctx, place).map(|(root, _)| root);
        for pf in &mut ctx.param_foots {
            if root != Some(pf.local) && !pf.referents.is_disjoint(&past) {
                pf.foot = Footprint::All;
            }
        }
    }

    /// R-Footprint clause 7: the body writes raw storage, which no node stands for (a `Ptr`
    /// built-in writing a slot, or a write through a borrow `ptr_mut` or `ptr_slice_mut`
    /// made): it may be the element storage behind each `&mut` parameter whose pointee holds
    /// some, and in a closure, the enclosing code's (`Ctx::raw_writes`).
    pub(super) fn note_raw_write(&self, ctx: &mut Ctx) {
        ctx.raw_writes = true;
        let elems = Footprint::Paths(BTreeSet::from([vec![Step::Elems]]));
        for pf in &mut ctx.param_foots {
            if let Ty::Borrow(Mutability::Mut, p, _) = ctx.locals[pf.local].ty()
                && self.idx.holds_elements(p)
            {
                pf.foot.add_under(&[], &elems);
            }
        }
    }

    /// R-Footprint clause 7: a raw built-in writes the one slot `ptr` points to. When that is
    /// `ptr_offset(p.f…, i)`, for `&mut` parameter `p` and a parameter `i` the body never
    /// writes (`Ctx::fixed_params`), it is slot `[i]` of the element storage held below `p`'s
    /// fields before the `Ptr` one; any other pointer is a raw write (`note_raw_write`).
    pub(super) fn note_slot_write(&self, ctx: &mut Ctx, ptr: &Expr) {
        if let Some((root, path)) = self.slot_written(ctx, ptr)
            && let Some(pf) = ctx.param_foots.iter_mut().find(|pf| pf.local == root)
        {
            ctx.raw_writes = true;
            pf.foot
                .add_under(&[], &Footprint::Paths(BTreeSet::from([path])));
            return;
        }
        self.note_raw_write(ctx)
    }

    /// The `&mut` parameter and the footprint path of the slot `ptr_offset(p.f…, i)` points
    /// to, `i` a parameter holding its entry value (`note_slot_write`).
    fn slot_written(&self, ctx: &Ctx, ptr: &Expr) -> Option<(usize, Vec<Step>)> {
        let ExprKind::Call { callee, args, .. } = &ptr.kind else {
            return None;
        };
        let [base, at] = &args[..] else {
            return None;
        };
        if Builtin::from_name(callee) != Some(Builtin::Raw(RawOp::PtrOffset)) {
            return None;
        }
        let (index, name) = ctx.fixed_params.get(&ctx.var_local(at)?)?;
        let (root, mut path) = self.param_path(ctx, base)?;
        let Some(Step::Field(_)) = path.pop() else {
            return None;
        };
        path.push(Step::Slot(*index, name.clone()));
        Some((root, path))
    }

    /// The local `place` reads through, with the field path after its first dereference, when
    /// the place is that local's pointee and fields of it.
    fn param_path(&self, ctx: &Ctx, place: &Expr) -> Option<(usize, Vec<Step>)> {
        match &place.kind {
            ExprKind::Deref(b, _) => Some((ctx.var_local(b)?, Vec::new())),
            ExprKind::Field(b, f) => {
                if let Some(id) = ctx.var_local(b)
                    && matches!(ctx.locals[id].ty(), Ty::Borrow(..))
                {
                    return Some((id, vec![Step::field(f)]));
                }
                let (root, mut p) = self.param_path(ctx, b)?;
                p.push(Step::field(f));
                Some((root, p))
            }
            // A write through `x.[f]` may write any field of `x` (W-FieldLoop clause 4).
            ExprKind::ReflectField(b, _) => self.param_path(ctx, b),
            _ => None,
        }
    }

    /// R-Footprint clause 2: an `&mut` read out of a local or a place (`x`, `*r`, `h.f`), a
    /// copy, may write anything it reaches unless it is a call's argument, which the callee's
    /// footprint judges (`footed`), or named by a `let`, whose uses each say what they write.
    pub(super) fn note_mut_read(&self, ctx: &mut Ctx, flow: &Flow, e: &Expr, info: &ExprInfo) {
        let footed = ctx.call_args.get(&e.id).is_some_and(|u| u.footed);
        if matches!(info.ty, Ty::Borrow(Mutability::Mut, ..)) && !footed && ctx.named != Some(e.id)
        {
            self.note_handed(ctx, flow, (e, &info.ty, &info.origins), &Footprint::All);
        }
    }

    /// R-Footprint clause 2: an operand `a` of what publishes no footprint (a built-in, an op, a
    /// closure, a handler's field), an `&mut` that a call or a block answered
    /// (`store_le(&mut b[0..4], …)`): it may write anything `a` reaches. A read or a borrow of a
    /// place noted its own.
    pub(super) fn note_operand(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        (a, ty, origins): (&Expr, &Ty, &BTreeSet<usize>),
    ) {
        if matches!(ty, Ty::Borrow(Mutability::Mut, ..)) && lent(a, ty).is_none() {
            self.note_handed(ctx, flow, (a, ty, origins), &Footprint::All);
        }
    }

    /// Records what a value handed on may write: through an `&mut` place or a borrow local
    /// whose callee footprint is `foot`, below the place handed; through anything else it
    /// reaches that code may write, everything.
    pub(super) fn note_handed(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        (arg, ty, origins): (&Expr, &Ty, &BTreeSet<usize>),
        foot: &Footprint,
    ) {
        // A borrow the callee writes nothing through, its summary says.
        let read = matches!(ty, Ty::Borrow(..)) && foot == Footprint::NONE;
        if !ctx.records_writes() || read || !self.idx.writes_through(ty) {
            return;
        }
        match lent(arg, ty) {
            Some(l) => self.note_lent(ctx, flow, &l.place(), foot),
            None => {
                let reached = flow.reach(origins);
                if matches!(ty, Ty::Borrow(Mutability::Mut, ..)) && ctx.raw_storage(&reached) {
                    return self.note_raw_write(ctx);
                }
                ctx.note_reaches_all(&reached)
            }
        }
    }
}

impl Ctx {
    /// Whether `storage`, what a written place lies in, names no storage node, only element
    /// ranges, loans and shapes: raw storage a borrow made by `ptr_mut` or `ptr_slice_mut`
    /// lies in, which no node of this code stands for.
    fn raw_storage(&self, storage: &BTreeSet<usize>) -> bool {
        storage
            .iter()
            .all(|&o| self.is_element(o) || self.loan_marker(o) || self.shape_node(o))
    }

    /// Whether this code records what it writes: a function body with `&mut` parameters, for
    /// its footprints, or a closure's, for its raw writes (`Ctx::raw_writes`).
    fn records_writes(&self) -> bool {
        !self.param_foots.is_empty() || self.closure_stores.is_some()
    }

    /// Code given a writer that reaches `reached` may write anything behind each `&mut`
    /// parameter whose referent it reaches.
    pub(super) fn note_reaches_all(&mut self, reached: &BTreeSet<usize>) {
        for pf in &mut self.param_foots {
            if !pf.referents.is_disjoint(reached) {
                pf.foot = Footprint::All;
            }
        }
    }
}
