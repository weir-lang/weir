//! Holder positions (R-Store clause 14): where a store may land past a value of a type, found by
//! one walk over the type (`holder_positions`), and a capability's, those of what its ops hand
//! out (`op_handouts`). Every landing reads them: a call's, a lock's, a capability's state.

use super::*;

/// What kind of storage a position is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum PosKind {
    /// The pointee of an `&mut` reached on no shared path.
    Mut,
    /// A `Mutex` payload, written whole under its lock wherever the mutex is reached.
    Lock,
    /// An `Rc`, `Arc`, `Ref` or `Gen` payload: storage every copy of the handle reaches.
    Cell,
}

/// One holder position: its kind, the type of what it holds, whether a borrow was crossed to
/// reach it (`lent`: storage the value does not own) and the nearest handle crossed (`handle`,
/// whose cell the position lies in).
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Position {
    pub kind: PosKind,
    pub ty: Ty,
    pub lent: bool,
    pub handle: Option<Ty>,
}

/// The holder positions of a type, and whether a type parameter's or an answer's value lies in
/// place in it (`opaque`): code it is opaque to sees no position inside it (R-OverflowFact
/// clause 7), though a trait method of its bound can hand one out (decision 14888).
#[derive(Default, Debug)]
pub(super) struct Positions {
    pub list: Vec<Position>,
    pub opaque: bool,
}

impl Positions {
    /// The payloads of the mutexes the value holds in place: crossing no borrow and no handle.
    pub(super) fn locks_in_place(&self) -> impl Iterator<Item = &Ty> {
        (self.list.iter())
            .filter(|p| p.kind == PosKind::Lock && !p.lent && p.handle.is_none())
            .map(|p| &p.ty)
    }

    /// Whether the value holds a mutex in place, or may as a type parameter's or answer's value.
    pub(super) fn holds_lock(&self) -> bool {
        self.opaque || self.locks_in_place().next().is_some()
    }
}

impl<'p> Checker<'p> {
    /// The holder positions of type `t` (R-Store clause 14), one walk: through fields (a homed
    /// struct's in its home), variant payloads, boxes, arrays, slices, raw pointers, borrows and
    /// handles. Past a shared borrow or an `Arc` storage is frozen (W-Type clause 15): an `&mut`
    /// there is read as an `&`, and only a `Mutex` payload or a plain handle's payload is still
    /// written. A closure's or `dyn` box's captures are written by its body, judged where it is
    /// written; an owner, a `Slots` table, a continuation and an atomic cell hold no position.
    pub(super) fn holder_positions(&self, t: &Ty) -> Arc<Positions> {
        self.idx.holders(t, |t| self.holder_walk(t))
    }

    /// `holder_positions`' walk.
    fn holder_walk(&self, t: &Ty) -> Positions {
        let mut out = Positions::default();
        let key = |t: &Ty| self.idx.once(t);
        let mut seen: FxSet<(Ty, bool, bool, Option<Ty>)> = FxSet::default();
        // (type, frozen, lent, nearest handle)
        let mut work: Vec<(Ty, bool, bool, Option<Ty>)> = vec![(t.clone(), false, false, None)];
        let push = |out: &mut Positions, kind: PosKind, ty: &Ty, lent, handle: &Option<Ty>| {
            let p = Position {
                kind,
                ty: ty.clone(),
                lent,
                handle: handle.clone(),
            };
            if !out.list.contains(&p) {
                out.list.push(p);
            }
        };
        while let Some((t, frozen, lent, handle)) = work.pop() {
            match &t {
                Ty::Boxed(_, i) | Ty::Ptr(_, i) | Ty::Array(_, i) | Ty::Slice(i) => {
                    work.push(((**i).clone(), frozen, lent, handle));
                }
                Ty::Borrow(m, i, _) => {
                    let frozen = frozen || *m == Mutability::Shared;
                    if !frozen {
                        push(&mut out, PosKind::Mut, i, true, &handle);
                    }
                    work.push(((**i).clone(), frozen, true, handle));
                }
                Ty::Mutex(i) => {
                    push(&mut out, PosKind::Lock, i, lent, &handle);
                    work.push(((**i).clone(), false, lent, handle));
                }
                Ty::Rc(count, _, i) => {
                    push(&mut out, PosKind::Cell, i, lent, &Some(t.clone()));
                    if seen.insert((key(&t), frozen, lent, Some(key(&t)))) {
                        let frozen = *count == Count::Atomic;
                        work.push(((**i).clone(), frozen, lent, Some(t.clone())));
                    }
                }
                Ty::RRef(_, i) | Ty::Gen(_, i) => {
                    push(&mut out, PosKind::Cell, i, lent, &Some(t.clone()));
                    if seen.insert((key(&t), frozen, lent, Some(key(&t)))) {
                        work.push(((**i).clone(), false, lent, Some(t.clone())));
                    }
                }
                Ty::Named(n, home, args) => {
                    if seen.insert((key(&t), frozen, lent, handle.as_ref().map(key))) {
                        let fields = self.idx.fields_at(n, args).unwrap_or_default();
                        work.extend(fields.into_iter().map(|f| {
                            let f = match home {
                                Some(h) => f.subst_region(HOME, h),
                                None => f,
                            };
                            (f, frozen, lent, handle.clone())
                        }));
                    }
                }
                Ty::Param(_) | Ty::Answer(_) => out.opaque |= !lent && handle.is_none(),
                Ty::Fn(_)
                | Ty::Dyn(..)
                | Ty::Owner(..)
                | Ty::Slots(..)
                | Ty::NewSlots
                | Ty::Cont(..)
                | Ty::Queue(..)
                | Ty::NewQueue
                | Ty::Atomic(_)
                | Ty::Fd
                | Ty::Group
                | Ty::Mem(_)
                | plain_ty!() => {}
            }
        }
        out
    }

    /// Whether a value of type `t` handed out lends storage a borrow may be stored into: a
    /// `Mut` position, or a `Lock` one past a borrow, whose type can hold a borrow. A handle's
    /// payload is judged at its cell, by its region (R-Store clauses 2, 3), and a value's own
    /// mutex moves with it.
    fn lends_position(&self, t: &Ty) -> bool {
        (self.holder_positions(t).list.iter()).any(|p| {
            (p.kind == PosKind::Mut || p.kind == PosKind::Lock && p.lent)
                && self.carries_borrow(&p.ty)
        })
    }

    /// Whether code handed a value of type `t` may, under a lock, write through an `&mut` a
    /// `Mutex` payload there holds: what a shared borrow of the mutex writes (R-Loan clause 17).
    pub(super) fn locks_mut(&self, t: &Ty) -> bool {
        let at = self.holder_positions(t);
        (at.list.iter()).any(|p| p.kind == PosKind::Lock && self.has_mut_borrow(&p.ty))
    }

    /// Whether some storage a value of type `t` is or reaches holds two borrows side by side, so
    /// that code may store in one part of the value a borrow another part brings (R-Store clause
    /// 18). Where each holds at most one (`&mut S`, `S { r: &mut Int }`), what a part may take is
    /// what it holds already. A part no type shows counts as two; a collection's elements as one
    /// (`&mut [&Int]`), being one storage, but where each leads to storage of its own that holds a
    /// borrow (`&mut [&mut &Int]`); a region owner's as none (clause 3).
    pub(super) fn borrows_beside(&self, t: &Ty) -> bool {
        let mut seen: FxSet<Ty> = FxSet::default();
        let mut levels = vec![t.clone()];
        while let Some(level) = levels.pop() {
            if !seen.insert(self.idx.once(&level)) {
                continue;
            }
            let mut borrows = 0;
            let mut inside: FxSet<Ty> = FxSet::default();
            // Each type held by value, with whether it is one of a collection's elements.
            let mut work = vec![(level, false)];
            while let Some((t, many)) = work.pop() {
                match &t {
                    Ty::Borrow(_, i, _) | Ty::Rc(_, _, i) | Ty::RRef(_, i) | Ty::Gen(_, i)
                        if many && self.carries_borrow(i) =>
                    {
                        return true;
                    }
                    Ty::Borrow(_, i, _) => {
                        borrows += 1;
                        levels.push((**i).clone());
                    }
                    Ty::Ptr(_, i) | Ty::Array(_, i) | Ty::Slice(i) => {
                        work.push(((**i).clone(), true))
                    }
                    Ty::Boxed(_, i)
                    | Ty::Mutex(i)
                    | Ty::Atomic(i)
                    | Ty::Rc(_, _, i)
                    | Ty::RRef(_, i)
                    | Ty::Gen(_, i) => work.push(((**i).clone(), many)),
                    Ty::Named(n, _, args) => {
                        let Some(fields) = self.idx.fields_at(n, args) else {
                            return true;
                        };
                        if inside.insert(self.idx.once(&t)) {
                            work.extend(fields.into_iter().map(|f| (f, many)));
                        } else if self.carries_borrow(&t) {
                            // A type met twice by value holds its borrows twice.
                            borrows += 1;
                        }
                    }
                    Ty::Fn(_) | Ty::Owner(..) | Ty::Fd | Ty::Group | plain_ty!() => {}
                    Ty::Param(_)
                    | Ty::Answer(_)
                    | Ty::Dyn(..)
                    | Ty::Slots(..)
                    | Ty::NewSlots
                    | Ty::Cont(..)
                    | Ty::Queue(..)
                    | Ty::NewQueue
                    | Ty::Mem(_) => return true,
                }
                if borrows > 1 {
                    return true;
                }
            }
        }
        false
    }

    /// Per op of capability `c`, as its effect's arguments fix it, each type it hands out that
    /// lends storage (`lends_position`): its result, and the pointee of each `&mut` parameter
    /// and the payload of each mutex one borrows, which its clause may store through (an
    /// out-parameter; R-HandOut clause 4). Its positions are
    /// the capability's (R-Store clauses 14, 15), which its state stands for. A value of a type
    /// parameter is opaque to this code and to the code it is handed (R-OverflowFact clause
    /// 7), so nothing is stored through it.
    pub(super) fn op_handouts(&self, c: &CapInfo) -> Vec<(OpDecl, Ty)> {
        let Some(e) = self.idx.effect_decl(&c.sig.effect) else {
            return Vec::new();
        };
        let shown = |t: &Ty| {
            let mut named = Vec::new();
            super::tywalk::ty_params(t, &mut named);
            let sub: Vec<(String, Ty)> = named.into_iter().map(|n| (n, Ty::Unit)).collect();
            self.lends_position(&t.subst_ty(&sub))
        };
        // A trait effect's op without declared origins lends only what its borrow-carrying
        // parameters reach, which the perform's own arguments land, and the Δ_inst states
        // where the clause row names an effect with a lending op (R-HandOut clause 7): where
        // the handler is unknown here, the state stands for those only if the bound's row
        // lends.
        let row_lends = || {
            (self.idx.trait_row(&c.sig.effect).iter())
                .any(|x| self.effect_lends(x, &self.effect_args(x, Vec::new())))
        };
        let elided = |d: &OpDecl| {
            c.results.is_none()
                && self.idx.is_trait_effect(&c.sig.effect)
                && d.ret.declared_origins().is_none()
                && !row_lends()
        };
        let mut out = Vec::new();
        for d in (e.ops.iter()).filter_map(|op| self.op_subst(&c.sig.effect, &c.sig.args, &op.name))
        {
            if elided(&d) {
                continue;
            }
            let outs = d.params.iter().flat_map(|p| {
                let past = match &p.ty {
                    Ty::Borrow(Mutability::Mut, t, _) => Some((**t).clone()),
                    _ => None,
                };
                let at = self.holder_positions(&p.ty);
                let locks = (at.list.iter()).filter(|h| h.kind == PosKind::Lock && h.lent);
                let payloads: Vec<Ty> = locks.map(|h| h.ty.clone()).collect();
                past.into_iter().chain(payloads)
            });
            let handed: Vec<Ty> = (std::iter::once(d.ret.clone()).chain(outs))
                .filter(|t| shown(t))
                .collect();
            out.extend(handed.into_iter().map(|t| (d.clone(), t)));
        }
        out
    }

    /// The `Mutex` payloads each trait op of capability `c` without declared origins hands out
    /// (`Lock` positions of its result), where a borrow-carrying parameter of it names a type
    /// parameter `held` holds in place, as `c`'s arguments fix the op: such an op lends what its
    /// borrow-carrying parameters reach (R-HandOut clause 7), so a value of that type
    /// parameter lends them to code handed `c`.
    pub(super) fn elided_locks(&self, c: &CapInfo, held: &Ty) -> Vec<Ty> {
        let Some(e) = self.idx.effect_decl(&c.sig.effect) else {
            return Vec::new();
        };
        if !self.idx.is_trait_effect(&c.sig.effect) {
            return Vec::new();
        }
        let mut opened = Vec::new();
        super::tywalk::ty_params(held, &mut opened);
        let names = |t: &Ty| {
            let mut named = Vec::new();
            super::tywalk::ty_params(t, &mut named);
            named.iter().any(|n| opened.contains(n))
        };
        let mut out = Vec::new();
        for d in (e.ops.iter()).filter_map(|op| self.op_subst(&c.sig.effect, &c.sig.args, &op.name))
        {
            let lends = (d.params.iter()).any(|p| self.carries_borrow(&p.ty) && names(&p.ty));
            if !lends || d.ret.declared_origins().is_some() {
                continue;
            }
            for p in &self.holder_positions(&d.ret).list {
                if p.kind == PosKind::Lock && !out.contains(&p.ty) {
                    out.push(p.ty.clone());
                }
            }
        }
        out
    }

    /// The types of the storage capability `c`'s ops lend borrows of (R-HandOut clause 3's
    /// summary): per op whose result may borrow the instance, the referent of every borrow,
    /// shared or `&mut`, the types it hands out (its result, its `&mut` parameters' pointees)
    /// hold, through fields, variants, boxes, elements and handles (`borrow_referents`). A
    /// position may come to hold the instance's state only where its type can hold a borrow of
    /// one of them (`may_borrow_into`). `None` where a type parameter leaves one unknown: any
    /// position may.
    pub(super) fn lent_referents(&self, c: &CapInfo) -> Option<Vec<Ty>> {
        let e = self.idx.effect_decl(&c.sig.effect)?;
        let mut out = Vec::new();
        for d in (e.ops.iter()).filter_map(|op| self.op_subst(&c.sig.effect, &c.sig.args, &op.name))
        {
            let r = self.declared_result(OpProvider::Any(None), &c.sig.effect, &d);
            if !(r.state || r.deps || r.inst) {
                continue;
            }
            let outs = (d.params.iter()).filter_map(|p| match &p.ty {
                Ty::Borrow(Mutability::Mut, t, _) => Some(&**t),
                _ => None,
            });
            for t in std::iter::once(&d.ret).chain(outs) {
                self.borrow_referents(t, &mut out)?;
            }
        }
        Some(out)
    }

    /// The referent of every borrow a value of type `t` holds, through fields, variants, boxes,
    /// elements and handles but not past a borrow, pushed onto `out`; `None` at a type
    /// parameter's or an answer's value, which may hold any.
    fn borrow_referents(&self, t: &Ty, out: &mut Vec<Ty>) -> Option<()> {
        let mut seen: FxSet<Ty> = FxSet::default();
        let mut work = vec![t.clone()];
        while let Some(t) = work.pop() {
            match &t {
                // What a borrow points to is the state's storage; a borrow held there is
                // another node's, which what the lent storage reaches already names.
                Ty::Borrow(_, i, _) => {
                    if !out.contains(&**i) {
                        out.push((**i).clone());
                    }
                }
                Ty::Boxed(_, i)
                | Ty::Ptr(_, i)
                | Ty::Array(_, i)
                | Ty::Slice(i)
                | Ty::Mutex(i)
                | Ty::Rc(_, _, i)
                | Ty::RRef(_, i)
                | Ty::Gen(_, i) => work.push((**i).clone()),
                Ty::Named(n, home, args) => {
                    if seen.insert(self.idx.once(&t)) {
                        let fields = self.idx.fields_at(n, args).unwrap_or_default();
                        work.extend(fields.into_iter().map(|f| match home {
                            Some(h) => f.subst_region(HOME, h),
                            None => f,
                        }));
                    }
                }
                Ty::Param(_) | Ty::Answer(_) => return None,
                Ty::Fn(_)
                | Ty::Dyn(..)
                | Ty::Owner(..)
                | Ty::Slots(..)
                | Ty::NewSlots
                | Ty::Cont(..)
                | Ty::Queue(..)
                | Ty::NewQueue
                | Ty::Atomic(_)
                | Ty::Fd
                | Ty::Group
                | Ty::Mem(_)
                | plain_ty!() => {}
            }
        }
        Some(())
    }

    /// Whether capability `c` has a holder position: an op hands out storage a borrow may be
    /// stored into (`op_handouts`), which its state stands for.
    pub(super) fn cap_holds(&self, c: &CapInfo) -> bool {
        !self.op_handouts(c).is_empty()
    }
}
