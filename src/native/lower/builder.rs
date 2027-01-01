//! The builder's core: `FnBuilder`'s construction and finish, locals, blocks and statements,
//! variable and capability scopes, places, and the emission every layer above calls over
//! operands (`rt`, `write_variant`, `field_of`, `drop_place`, `destroy_runs`, `trap_at`). It
//! takes no syntax to lower; the unwind edge (`check_unw`) and the unit builders are the
//! parent's, which owns those recursions.

use super::*;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    pub(super) fn new(
        cx: &'c mut LowerCtx<'a, 'p>,
        name: String,
        ret: MirTy,
        shape: FnShape,
    ) -> Self {
        let mut b = FnBuilder {
            cx,
            tmpl_scope: name.clone(),
            name,
            params: Vec::new(),
            ret,
            shape,
            inline: Inline::Auto,
            locals: Vec::new(),
            blocks: Vec::new(),
            cur: None,
            scopes: vec![Vec::new()],
            var_at: HashMap::new(),
            cap_scopes: vec![Vec::new()],
            arena_places: HashMap::new(),
            pool_places: HashMap::new(),
            pool_envs: Vec::new(),
            pool_temps: HashSet::new(),
            pools_boxed: HashSet::new(),
            gen_checks: None,
            extra_free_caps: BTreeMap::new(),
            glue_free_caps: BTreeMap::new(),
            glue_fields: false,
            site_frees: Vec::new(),
            ty_subst: Vec::new(),
            reg_subst: HashMap::new(),
            checker_regions: HashMap::new(),
            clause_self: None,
            drop_self: None,
            field_flags: Vec::new(),
            guards: Vec::new(),
            loops: Vec::new(),
            outer_loops: Vec::new(),
            ret_exit: None,
            with_exit_slots: Vec::new(),
            cancel_local: None,
            tail_drives: HashSet::new(),
            in_place: None,
            hand_cont: None,
            held_capture: None,
            in_clause: false,
            in_shield: false,
            covered: None,
            clause_suspends: false,
            drive_site: None,
            par_branch: false,
            refl: Vec::new(),
            frame_cap: None,
            inherited_caps: 0,
            shields: Vec::new(),
            at: Span::default(),
            elided: false,
            block_at: Vec::new(),
            features: 0,
        };
        let entry = b.new_block();
        b.cur = Some(entry);
        b
    }

    /// The builder of unit `name` of user code, in environment `env`.
    pub(super) fn for_unit(
        cx: &'c mut LowerCtx<'a, 'p>,
        name: String,
        ret: MirTy,
        shape: FnShape,
        env: UnitEnv,
    ) -> Self {
        let mut b = Self::new(cx, name, ret, shape);
        let UnitEnv {
            at,
            tmpl_scope,
            features,
            inline,
            ty_subst,
            reg_subst,
            checker_regions,
            refl,
            frame_cap,
        } = env;
        b.at = at;
        if let Some(scope) = tmpl_scope {
            b.tmpl_scope = scope;
        }
        b.features = features;
        b.inline = inline;
        b.ty_subst = ty_subst;
        b.reg_subst = reg_subst;
        b.checker_regions = checker_regions;
        b.refl = refl;
        b.frame_cap = frame_cap;
        b
    }

    /// This unit's environment, for a unit of its own code made here (a `with` body).
    pub(super) fn child_env(&self) -> UnitEnv {
        UnitEnv {
            at: self.at,
            tmpl_scope: Some(self.tmpl_scope.clone()),
            features: self.features,
            inline: self.inline,
            ty_subst: self.ty_subst.clone(),
            reg_subst: self.reg_subst.clone(),
            checker_regions: self.checker_regions.clone(),
            refl: self.refl.clone(),
            frame_cap: self.frame_cap.clone(),
        }
    }

    /// Enters a clause or `finally` of handler `decl` (its answer's MIR type `ans`), whose
    /// `with` frame of layout `frame` is behind `self_lid`, of the installation `site` drives.
    pub(super) fn enter_clause(
        &mut self,
        self_lid: LocalId,
        (frame, decl, ans): (LayoutId, &'p HandlerDecl, Option<MirTy>),
        site: Option<String>,
    ) {
        self.clause_self = Some((self_lid, frame, decl, ans));
        self.drive_site = site;
    }

    /// Enters the glue (or code made inside it) of struct `decl[targs]` behind `self_lid`, its
    /// region written `home`.
    pub(super) fn enter_glue(
        &mut self,
        self_lid: LocalId,
        decl: &'p StructDecl,
        targs: Vec<Ty>,
        home: Option<String>,
    ) {
        self.drop_self = Some((self_lid, decl, targs, home));
    }

    /// Notes what the code being lowered at `self.cur` costs, for `weir build --cost-report`:
    /// nothing unless the report was asked for, and nothing where no block is current (the code
    /// is unreachable and emits nothing).
    pub(super) fn note_cost(&mut self, note: impl FnOnce() -> crate::native::cost::Note) {
        if self.cur.is_none() {
            return;
        }
        if let Some(c) = &mut self.cx.cost {
            c.notes.entry(self.name.clone()).or_default().push(note());
        }
    }

    /// `note_cost` of a suspending perform of `op` (`E.op` as the program names it) handled by
    /// handler instance `inst`: the clause its drive runs is named once lowering is done
    /// (`LowerCtx::cost_lowered`).
    pub(super) fn note_perform(&mut self, inst: &Inst, op: &str, shown: impl FnOnce() -> String) {
        if self.cur.is_none() {
            return;
        }
        let Some(c) = &mut self.cx.cost else {
            return;
        };
        let notes = c.notes.entry(self.name.clone()).or_default();
        let at = notes.len();
        notes.push(crate::native::cost::Note::Perform {
            op: shown(),
            clause: None,
        });
        (c.performs).push((self.name.clone(), at, inst.clone(), op.to_string()));
    }

    /// `note_cost` of an index or slice bound at `at`, tested at run time if `retained`.
    pub(super) fn note_bounds(&mut self, retained: bool, at: Span) {
        self.note_cost(|| crate::native::cost::Note::Bounds { retained, at });
    }

    /// `note_cost` of `Alloc` op `op` through allocator `cid` at `at`.
    pub(super) fn note_alloc(&mut self, op: &'static str, cid: &CapId, at: Span) {
        if self.cx.cost.is_none() {
            return;
        }
        let by = self.cx.allocator(cid);
        self.note_cost(|| crate::native::cost::Note::Alloc { op, by, at });
    }

    pub(super) fn finish(self) -> MirFn {
        MirFn {
            name: self.name,
            params: self.params,
            ret: self.ret,
            shape: self.shape,
            inline: self.inline,
            roles: FnRoles::default(),
            cancel: self.cancel_local,
            locals: self.locals,
            blocks: self.blocks,
            step: None,
            claims: None,
            features: self.features,
        }
    }

    pub(super) fn new_local(&mut self, ty: MirTy) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(ty);
        id
    }

    /// A fresh local of type `ty`, assigned `rv`.
    pub(super) fn temp_local(&mut self, ty: MirTy, rv: Rvalue) -> LocalId {
        let id = self.new_local(ty);
        self.assign(Place::local(id, ty), rv);
        id
    }

    /// `temp_local`, read as an operand.
    pub(super) fn temp(&mut self, ty: MirTy, rv: Rvalue) -> Operand {
        let id = self.temp_local(ty, rv);
        Operand::local(id, ty)
    }

    pub(super) fn add_param(&mut self, ty: MirTy) -> LocalId {
        self.add_param_with(ty, Alias::May)
    }

    pub(super) fn add_param_with(&mut self, ty: MirTy, alias: Alias) -> LocalId {
        let local = self.new_local(ty);
        self.params.push(MirParam { local, alias });
        local
    }

    pub(super) fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            stmts: Vec::new(),
            term: Terminator::Unreachable,
        });
        self.block_at.push(None);
        id
    }

    /// Records the current source position in block `bb` before code lowered there now.
    fn mark_at(&mut self, bb: BlockId) {
        let i = bb.0 as usize;
        if self.at != Span::default() && self.block_at[i] != Some(self.at) {
            self.block_at[i] = Some(self.at);
            self.blocks[i].stmts.push(MirStmt::Loc(self.at));
        }
    }

    pub(super) fn push_stmt(&mut self, stmt: MirStmt) {
        if let Some(bb) = self.cur {
            self.mark_at(bb);
            self.blocks[bb.0 as usize].stmts.push(stmt);
        }
    }

    pub(super) fn terminate(&mut self, term: Terminator) {
        if let Some(bb) = self.cur.take() {
            self.mark_at(bb);
            self.blocks[bb.0 as usize].term = term;
        }
    }

    /// Ends the current block on `cond`.
    pub(super) fn branch(&mut self, cond: Operand, then_bb: BlockId, else_bb: BlockId) {
        self.branch_hint(cond, then_bb, else_bb, BranchHint::None);
    }

    /// `branch` to a cold `then_bb`: an unwind, a trap, a cancellation.
    pub(super) fn branch_cold(&mut self, cond: Operand, then_bb: BlockId, else_bb: BlockId) {
        self.branch_hint(cond, then_bb, else_bb, BranchHint::ThenCold);
    }

    pub(super) fn branch_hint(
        &mut self,
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
        hint: BranchHint,
    ) {
        self.terminate(Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            hint,
        });
    }

    pub(super) fn assign(&mut self, place: Place, rv: Rvalue) {
        self.push_stmt(MirStmt::Assign(place, rv));
    }

    /// A fallible call of `callee` whose value lands in a fresh local of type `ty`: that local
    /// and the one its unwind lands in.
    pub(super) fn call_fallible(
        &mut self,
        ty: MirTy,
        callee: Callee,
        args: Vec<Operand>,
    ) -> (LocalId, LocalId) {
        let dst = self.new_local(ty);
        let unw = self.new_local(MirTy::Ptr);
        self.push_stmt(MirStmt::Call {
            dst: Place::local(dst, ty),
            callee,
            ret: RetShape::Fallible { unw },
            args,
        });
        (dst, unw)
    }

    pub(super) fn emit_return_ok(&mut self, val: Operand) {
        let exit_code = (self.shape == FnShape::WithBody).then_some(Operand::Int(0));
        let unw = (self.shape != FnShape::Plain).then_some(Operand::NullPtr);
        self.terminate(Terminator::Return {
            exit_code,
            unw,
            val: Some(val),
        });
    }

    pub(super) fn emit_return_err(&mut self, unw: Operand) {
        if self.shape == FnShape::Plain {
            self.terminate(Terminator::Unreachable);
            return;
        }
        let exit_code = (self.shape == FnShape::WithBody).then_some(Operand::Int(1));
        self.terminate(Terminator::Return {
            exit_code,
            unw: Some(unw),
            val: None,
        });
    }

    pub(super) fn emit_return_exit(&mut self, code: i64) {
        self.terminate(Terminator::Return {
            exit_code: Some(Operand::Int(code)),
            unw: Some(Operand::NullPtr),
            val: None,
        });
    }

    pub(super) fn emit_unreachable(&mut self) {
        self.terminate(Terminator::Unreachable);
    }

    /// A region identity unique in the program: per-function names would let two functions'
    /// tracked owners share one `tracked_regs` entry.
    pub(super) fn fresh_region(&mut self, base: &str) -> String {
        self.cx.next_region += 1;
        format!("{base}#{}", self.cx.next_region)
    }

    pub(super) fn bind_var(
        &mut self,
        name: &str,
        local: LocalId,
        ty: Ty,
        region_id: Option<String>,
        closure: Option<ClosureInfo>,
    ) {
        // No value of an uninhabited type exists, so the point that binds one is unreachable.
        if self.cur.is_some() && self.cx.uninhabited(&ty) {
            self.emit_unreachable();
        }
        if let Some(r) = &region_id {
            // A `pool[c]()` temporary bound to a name is named from here.
            self.pool_temps.remove(&local);
            // The owner `ty` is or borrows, one pointer per borrow (`&mut &Tracked[r; …]`); an
            // owner a pointer local reaches is one.
            let mut derefs = 0;
            let mut owner = &ty;
            while let Ty::Borrow(_, t, _) = owner {
                derefs += 1;
                owner = t;
            }
            let lty = self.locals[local.0 as usize];
            if derefs == 0 && lty == MirTy::Ptr {
                derefs = 1;
            }
            let pool = matches!(owner, Ty::Owner(RegionClass::Pool, ..));
            let (places, mty) = self.owner_places(owner);
            let mut place = Place::local(local, if derefs == 0 { mty } else { lty });
            for i in 1..=derefs {
                let t = if i == derefs { mty } else { MirTy::Ptr };
                place.proj.push(PlaceElem::Deref(t));
                place.ty = t;
            }
            // A pool bound by value where its region's pool already is elsewhere was copied
            // here (an owned struct's owner field taken out); a borrow only names it.
            if pool && derefs == 0 {
                self.relocate_pool(r.clone(), place, true);
            } else {
                places.insert(r.clone(), place);
            }
        }
        self.note_held_owners(&ty, local);
        let vb = VarBinding {
            local,
            drops: self.cx.drops_arena(&ty),
            ty,
            region_id,
            closure,
            by_ref: false,
        };
        self.push_var(name.to_string(), vb);
    }

    /// Binds `name` to `vb` in the innermost scope.
    fn push_var(&mut self, name: String, vb: VarBinding) {
        let depth = self.scopes.len() - 1;
        let scope = &mut self.scopes[depth];
        let at = (depth, scope.len());
        match self.var_at.get_mut(&name) {
            Some(ats) => ats.push(at),
            None => _ = self.var_at.insert(name.clone(), vec![at]),
        }
        scope.push((name, vb));
    }

    /// Opens a scope of the bindings `pop_scope` returned.
    pub(super) fn push_scope(&mut self, scope: Vec<(String, VarBinding)>) {
        self.scopes.push(Vec::with_capacity(scope.len()));
        for (name, vb) in scope {
            self.push_var(name, vb);
        }
    }

    /// Leaves the innermost scope's bindings, which it returns.
    pub(super) fn pop_scope(&mut self) -> Option<Vec<(String, VarBinding)>> {
        let scope = self.scopes.pop()?;
        for (name, _) in &scope {
            self.var_at.get_mut(name).and_then(Vec::pop);
        }
        Some(scope)
    }

    /// Where a region owner of type `owner`, held or borrowed through any number of borrows, is
    /// recorded by region, and its MIR type: a pool's, or an arena's (tracked arenas included).
    fn owner_places(&mut self, owner: &Ty) -> (&mut HashMap<String, Place>, MirTy) {
        match under_borrows(owner) {
            Ty::Owner(RegionClass::Pool, ..) => (&mut self.pool_places, MirTy::Pool),
            _ => (&mut self.arena_places, MirTy::Arena),
        }
    }

    /// Whether region `reg` has a place for an owner of `owner`'s class here (a pool's, or an
    /// arena's): an owner of `reg` is bound, so a value of `owner`'s type in `reg` is that
    /// owner moved (R-Owner clause 1: a move hands its region on), not a new one.
    pub(super) fn owner_bound(&self, owner: &Ty, reg: &str) -> bool {
        match under_borrows(owner) {
            Ty::Owner(RegionClass::Pool, ..) => self.pool_places.contains_key(reg),
            Ty::Owner(..) => self.arena_places.contains_key(reg),
            _ => false,
        }
    }

    /// Records that region `r`'s pool is at `place` from here, which every closure
    /// environment made here holding its old address learns (`pool_envs`). `copied`: its
    /// header was copied to `place` (a struct's field, a `with`'s state, a parameter), so the
    /// header left behind is poisoned (`weir_rt_pool_moved`): a handle any other route still
    /// checks through it halts "stale pool handle", and its release frees nothing.
    pub(super) fn relocate_pool(&mut self, r: String, place: Place, copied: bool) {
        let Some(old) = self.pool_places.insert(r.clone(), place.clone()) else {
            return;
        };
        if old == place {
            return;
        }
        self.repoint_pool_envs(&r, place.clone());
        if copied {
            // A `pool[c]()` temporary is named by nothing but the value it moves into.
            if old.proj.is_empty() && self.pool_temps.contains(&old.local)
                || self.pools_boxed.contains(&r)
            {
                return;
            }
            // Through a pointer the two may be one header (a borrow of the variable a moved
            // value stays in): a spare one is poisoned then.
            let pointed = |p: &Place| p.proj.iter().any(|e| matches!(e, PlaceElem::Deref(_)));
            let maybe_one = pointed(&old) || pointed(&place);
            let at = self.addr_of_place(old);
            let at = match maybe_one {
                true => {
                    let to = self.addr_of_place(place);
                    let usize_ty = MirTy::Fixed(IntTy::Usize);
                    let [from, to] =
                        [at.clone(), to].map(|p| self.temp(usize_ty, Rvalue::PtrAddr(p)));
                    let one = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, from, to));
                    let spare = self.new_local(MirTy::Pool);
                    let spare = self.addr_of_place(Place::local(spare, MirTy::Pool));
                    self.temp(MirTy::Ptr, Rvalue::SelectUnpredictable(one, spare, at))
                }
                false => at,
            };
            self.rt(None, RtFn::PoolMoved, vec![at]);
        }
    }

    /// Stores `place`'s address into every closure environment word made here that holds
    /// region `r`'s pool.
    fn repoint_pool_envs(&mut self, r: &str, place: Place) {
        let words: Vec<Place> = (self.pool_envs.iter())
            .filter(|(er, _)| er == r)
            .map(|(_, w)| w.clone())
            .collect();
        if words.is_empty() {
            return;
        }
        let addr = self.addr_of_place(place);
        for w in words {
            self.assign(w, Rvalue::Use(addr.clone()));
        }
    }

    /// The owner places before a branch, for `restore_moved_owners`.
    pub(super) fn owners_mark(&self) -> OwnerMark {
        (self.pool_places.clone(), self.arena_places.clone())
    }

    /// Puts back every region a branch re-pointed at a place of its own (an owner it moved
    /// there, a borrow of the value holding it): a later branch, and the code past the join,
    /// run on paths where the owner did not move, or where it moved and is no longer used
    /// (R-Escape), so each finds the owner where it was before the branch, which is its live
    /// place while every copy of a value holding it relocates it (`note_held_owner_fields`).
    /// Regions the branch bound afresh stay.
    pub(super) fn restore_moved_owners(&mut self, mark: &OwnerMark) {
        let (pools, arenas) = mark;
        (self.pool_places).extend(pools.iter().map(|(r, p)| (r.clone(), p.clone())));
        (self.arena_places).extend(arenas.iter().map(|(r, p)| (r.clone(), p.clone())));
    }

    /// Binds `name` to the outer binding `vb`, which this function (a closure's or a `with`
    /// body's) reaches through the pointer in `local`.
    pub(super) fn bind_by_ref(&mut self, name: String, vb: VarBinding, local: LocalId) {
        if let Some(r) = &vb.region_id {
            let (places, mty) = self.owner_places(&vb.ty);
            places.insert(r.clone(), Place::deref(local, mty));
        }
        if self.reaches_home_owner(&vb.ty)
            && let Ok(mty) = self.cx.mir_ty(&vb.ty, Span::default())
        {
            self.note_held_owner_fields(&vb.ty, Place::deref(local, mty), false);
        }
        let closure = vb.closure.and_then(|c| {
            if c.suspends || c.template.is_some() {
                Some(ClosureInfo {
                    env_local: None,
                    ..c
                })
            } else {
                self.cx.mark_fn(&c.func, FnRoles::ESCAPED);
                None
            }
        });
        let vb = VarBinding {
            local,
            closure,
            by_ref: true,
            drops: false,
            ..vb
        };
        self.push_var(name, vb);
    }

    /// The region an owner of type `ty` that the `let` initialised by `init` binds already
    /// has here: the owner moved into the binding (from a call's result, a block's or a
    /// branch's value, a handler's field in `finally`), so its region's owner is now this
    /// binding. The checker's binder region keeps the moved owner's (R-Owner clause 1), read
    /// as this function bound it, else as the region the value's type names when that is the
    /// checker's region; `None` for a new owner.
    pub(super) fn moved_owner_region(&self, init: &Expr, ty: &Ty) -> Option<String> {
        if !matches!(ty, Ty::Owner(..)) {
            return None;
        }
        let c = self.cx.idx.binder_region(init)?;
        if let Some(r) = self.checker_regions.get(c)
            && self.owner_bound(ty, r)
        {
            return Some(r.clone());
        }
        let b = ty.owner_brand()?;
        let named = b == c || self.region_of(c) == b;
        (named && self.owner_bound(ty, b)).then(|| b.to_string())
    }

    /// Where a `let` initialised by `init` keeps the moved pool it binds, of type `ty` and
    /// region `rid`: the cell its region's pool already has here, or, for a value holding
    /// its home's pool moved out of a variable, that variable's storage. The pool stays where
    /// every address taken of it before the move (a closure's environment, a callee's pool
    /// pointer, a frame) points, so no copy of it goes stale when the moved one grows. `None`
    /// for a new owner; for a copy (a borrow of such a value), which moves nothing; and for a
    /// value out of a variable its unit assigns again, whose slot the next value takes: this
    /// one is copied to a slot of its own, and `relocate_pool` tells every environment made
    /// here where its pool went.
    pub(super) fn moved_pool_cell(
        &mut self,
        init: &Expr,
        ty: &Ty,
        rid: Option<&str>,
    ) -> Option<Place> {
        if matches!(ty, Ty::Owner(RegionClass::Pool, ..)) {
            return self.pool_places.get(rid?).cloned();
        }
        let ExprKind::Var(x) = &init.kind else {
            return None;
        };
        if !self.holds_home_owner(ty)
            || self.cx.has_arena_owner(ty)
            || self.cx.idx.is_copy_with(ty, TParams::NONE)
            || self.cx.refilled.contains(&init.id)
        {
            return None;
        }
        let vb = self.lookup_var(x)?.clone();
        self.var_place(&vb).ok()
    }

    /// Binds `name`, of type `ty` and region `rid`, to `cell`, where value `op` is stored
    /// unless `op` reads it (`moved_pool_cell`). A pool stored back into its cell is read
    /// there again by every closure made here, wherever it went meanwhile (a `with`'s state
    /// that its `finally` gave back).
    pub(super) fn bind_in_cell(
        &mut self,
        name: &str,
        cell: Place,
        op: Operand,
        ty: Ty,
        rid: Option<String>,
    ) {
        if !matches!(&op, Operand::Place(p) if *p == cell) {
            self.assign(cell.clone(), Rvalue::Use(op));
            if let Some(r) = rid.as_deref()
                && matches!(ty, Ty::Owner(RegionClass::Pool, ..))
            {
                self.repoint_pool_envs(r, cell.clone());
            }
        }
        self.bind_at(name, cell, ty, rid);
    }

    /// Binds `name`, of type `ty` and region `rid`, to the value at `cell`.
    pub(super) fn bind_at(&mut self, name: &str, cell: Place, ty: Ty, rid: Option<String>) {
        if cell.proj.is_empty() {
            self.bind_var(name, cell.local, ty, rid, None);
        } else {
            let ptr = self.temp_local(MirTy::Ptr, Rvalue::AddrOf(cell));
            let vb = VarBinding {
                local: ptr,
                ty,
                region_id: rid,
                closure: None,
                by_ref: true,
                drops: false,
            };
            self.bind_by_ref(name.to_string(), vb, ptr);
        }
    }

    /// Records where the owners a local `local` of type `ty` holds live (R-Home clause 15): a
    /// struct, or a borrow of one, whose fields hold its home's owner, or a value holding such a
    /// struct at a place of its own (`reaches_home_owner`).
    fn note_held_owners(&mut self, ty: &Ty, local: LocalId) {
        if !self.reaches_home_owner(ty) {
            return;
        }
        let Ok(mty) = self.cx.mir_ty(ty, Span::default()) else {
            return;
        };
        let place = if self.locals[local.0 as usize] == MirTy::Ptr && mty != MirTy::Ptr {
            Place::deref(local, mty)
        } else {
            Place::local(local, mty)
        };
        // A value bound here (not a borrow) holds a copy of the owners it holds.
        let copied = !matches!(ty, Ty::Borrow(..));
        self.note_held_owner_fields(ty, place, copied);
    }

    /// Whether `ty`, through borrows and arrays, is a homed struct a field of which, or a
    /// homed enum a variant's payload of which, may hold its home's owner: an owner, or a
    /// struct, enum or array of them in the same home.
    pub(super) fn holds_home_owner(&self, mut ty: &Ty) -> bool {
        while let Ty::Borrow(_, t, _) | Ty::Array(_, t) = ty {
            ty = t;
        }
        let Ty::Named(sname, Some(_), _) = ty else {
            return false;
        };
        let idx = self.cx.idx;
        // A box's payload carries the box's region (`box_payload`) whether or not it is homed.
        if !idx.homed(sname) {
            return false;
        }
        match idx.struct_decl(sname) {
            Some(s) => s.fields.iter().any(|f| home_owner_field(&f.ty)),
            None => (idx.enum_decl(sname)).is_some_and(|e| {
                (e.variants.iter()).any(|v| v.fields.iter().any(|(t, _)| home_owner_field(t)))
            }),
        }
    }

    /// Whether a value of type `ty` holds a home's owner at a place its type alone says: one
    /// `holds_home_owner` accepts, or one holding such a value in a field, a box or an `Rc`
    /// cell. In an enum's payload the arm that names it finds it. A type holding itself with no
    /// enum between has no value, so nothing is found in one.
    pub(super) fn reaches_home_owner(&self, ty: &Ty) -> bool {
        self.home_owner_in(ty, &mut Vec::new()).unwrap_or(false)
    }

    /// `reaches_home_owner` inside the structs `path`; `None` where the type holds itself.
    fn home_owner_in(&self, mut ty: &Ty, path: &mut Vec<Ty>) -> Option<bool> {
        while let Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::Rc(_, _, t) = ty {
            ty = t;
        }
        if self.holds_home_owner(ty) {
            return Some(true);
        }
        let Ty::Named(n, home, args) = ty else {
            return Some(false);
        };
        let Some(s) = (self.cx.idx.struct_decl(n)).filter(|_| !args.is_empty() || home.is_some())
        else {
            return Some(false);
        };
        if path.contains(ty) {
            return None;
        }
        path.push(ty.clone());
        let sub = subst_for(&s.tparams, args);
        let mut found = false;
        for f in &s.fields {
            found |= self.home_owner_in(&homed(&f.ty, home.as_deref()).subst_ty(&sub), path)?;
        }
        path.pop();
        Some(found)
    }

    /// Whether a value of type `t` (one `holds_home_owner` accepts, or a field's declared
    /// type) may hold its home's owner where only the value says: in an enum's payload, or in
    /// an array's element.
    fn home_owner_unfixed(&self, t: &Ty) -> bool {
        let idx = self.cx.idx;
        match t {
            Ty::Array(..) => true,
            Ty::Named(n, Some(_), _) => match idx.enum_decl(n) {
                Some(e) => {
                    (e.variants.iter()).any(|v| v.fields.iter().any(|(t, _)| home_owner_field(t)))
                }
                None => (idx.struct_decl(n)).is_some_and(|s| {
                    (s.fields.iter())
                        .any(|f| home_owner_field(&f.ty) && self.home_owner_unfixed(&f.ty))
                }),
            },
            _ => false,
        }
    }

    /// The address of region `home`'s pool in the value of type `ty` at `place`, or
    /// `fallback` where the value does not hold it: a pool owner's own; a struct's, its
    /// fields' in order; an array's, its elements' in order; an enum's, that of the variant
    /// it is in, chosen by its tag, so an enum in a variant holding no pool leaves `fallback`.
    fn held_pool_addr(&mut self, ty: &Ty, place: Place, home: &str, fallback: Operand) -> Operand {
        let idx = self.cx.idx;
        let (name, h, targs) = match ty {
            Ty::Owner(RegionClass::Pool, ..) => return self.addr_of_place(place),
            Ty::Array(n, t) => {
                let Ok(emty) = self.cx.mir_ty(t, Span::default()) else {
                    return fallback;
                };
                let base = self.addr_of_place(place);
                let mut acc = fallback;
                for i in 0..n.known() {
                    let index = Operand::Int(i as i64);
                    let at = Rvalue::PtrIndex {
                        ty: emty,
                        ptr: base.clone(),
                        index,
                        inbounds: true,
                    };
                    let elem = self.temp_local(MirTy::Ptr, at);
                    acc = self.held_pool_addr(t, Place::deref(elem, emty), home, acc);
                }
                return acc;
            }
            Ty::Named(name, Some(h), targs) if h == home => (name, h, targs),
            _ => return fallback,
        };
        if let Some(s) = idx.struct_decl(name) {
            let mut acc = fallback;
            for f in s.fields.iter().filter(|f| home_owner_field(&f.ty)) {
                let Ok((_, i, fty)) = self.field_of(name, Some(h), targs, &f.name) else {
                    continue;
                };
                let Ok(fmty) = self.cx.mir_ty(&fty, Span::default()) else {
                    continue;
                };
                let fplace = place.clone().project(PlaceElem::Field(i, fmty));
                acc = self.held_pool_addr(&fty, fplace, home, acc);
            }
            return acc;
        }
        let Some(e) = idx.enum_decl(name) else {
            return fallback;
        };
        let Ok(mname) = self.cx.ensure_enum_layout(e, targs) else {
            return fallback;
        };
        let sub = subst_for(&e.tparams, targs);
        let tag = self.read_tag(place.clone(), mname);
        let mut acc = fallback;
        for v in &e.variants {
            if !v.fields.iter().any(|(t, _)| home_owner_field(t)) {
                continue;
            }
            let Some(vl) = self.cx.variant_layout(mname, &v.name).cloned() else {
                continue;
            };
            let mut addr = acc.clone();
            for (i, (t, _)) in v.fields.iter().enumerate() {
                if home_owner_field(t) {
                    let (fp, ft) = super::walk::payload_place(&place, (v, &vl), &sub, Some(h), i);
                    addr = self.held_pool_addr(&ft, fp, home, addr);
                }
            }
            let case = self.cx.layouts[mname].tag_operand(&vl);
            let is = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, tag.clone(), case));
            acc = self.temp(MirTy::Ptr, Rvalue::SelectUnpredictable(is, addr, acc));
        }
        acc
    }

    /// `note_held_owners` for a value of type `ty` at `place`: each field holding the home's
    /// owner, directly or through an owned struct in the same home, is that region's owner;
    /// `copied`: the value at `place` is a copy (`relocate_pool`).
    pub(super) fn note_held_owner_fields(&mut self, ty: &Ty, mut place: Place, copied: bool) {
        let (mut ty, mut boxed) = (ty, false);
        while let Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::Rc(_, _, t) = ty {
            let Ok(mty) = self.cx.mir_ty(t, Span::default()) else {
                return;
            };
            boxed |= !matches!(ty, Ty::Borrow(..));
            place.proj.push(PlaceElem::Deref(mty));
            place.ty = mty;
            ty = t;
        }
        if !self.holds_home_owner(ty) {
            self.note_deep_owners(ty, place, copied);
            return;
        }
        if boxed && let Ty::Named(_, Some(home), _) = ty {
            self.pools_boxed.insert(home.to_string());
        }
        // An owner in an enum's payload or an array's element is where the value puts it:
        // found through a pointer chosen by tag and element, the place before kept for a value
        // without it. The header left behind is not poisoned: for a value without the pool,
        // the place before is the pool's live one.
        if self.home_owner_unfixed(ty) {
            let mut elem = ty;
            while let Ty::Array(_, t) = elem {
                elem = t;
            }
            let Ty::Named(_, Some(home), _) = elem else {
                return;
            };
            let Some(old) = self.pool_places.get(home.as_str()).cloned() else {
                return;
            };
            let before = self.addr_of_place(old);
            let at = self.held_pool_addr(ty, place, home, before);
            let ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(at));
            self.relocate_pool(home.to_string(), Place::deref(ptr, MirTy::Pool), false);
            return;
        }
        let Ty::Named(sname, Some(home), stargs) = ty else {
            return;
        };
        let Some(sdecl) = self.cx.idx.struct_decl(sname) else {
            return;
        };
        let fields: Vec<String> = (sdecl.fields.iter())
            .filter(|f| home_owner_field(&f.ty))
            .map(|f| f.name.clone())
            .collect();
        for fname in fields {
            let Ok((_, idx, fty)) = self.field_of(sname, Some(home), stargs, &fname) else {
                continue;
            };
            let Ok(fmty) = self.cx.mir_ty(&fty, Span::default()) else {
                continue;
            };
            let mut fplace = place.clone();
            fplace.proj.push(PlaceElem::Field(idx, fmty));
            fplace.ty = fmty;
            if matches!(fty, Ty::Owner(RegionClass::Pool, ..)) {
                self.relocate_pool(home.to_string(), fplace, copied);
            } else if matches!(fty, Ty::Owner(..)) {
                let (places, _) = self.owner_places(&fty);
                places.insert(home.to_string(), fplace);
            } else if matches!(&fty, Ty::Named(_, Some(h), _) if h == home) {
                self.note_held_owner_fields(&fty, fplace, copied);
            }
        }
    }

    /// `note_held_owner_fields` for a struct whose own home holds no owner, at `place`: each
    /// field that holds one of another home.
    fn note_deep_owners(&mut self, ty: &Ty, place: Place, copied: bool) {
        let Ty::Named(sname, home, args) = ty else {
            return;
        };
        let Some(sdecl) = self.cx.idx.struct_decl(sname) else {
            return;
        };
        let names: Vec<String> = sdecl.fields.iter().map(|f| f.name.clone()).collect();
        for f in names {
            let Ok((_, i, fty)) = self.field_of(sname, home.as_deref(), args, &f) else {
                continue;
            };
            if !self.reaches_home_owner(&fty) {
                continue;
            }
            let Ok(fmty) = self.cx.mir_ty(&fty, Span::default()) else {
                continue;
            };
            let fplace = place.clone().project(PlaceElem::Field(i, fmty));
            self.note_held_owner_fields(&fty, fplace, copied);
        }
    }

    /// Binds capability `name`; `shielded`: a `shield` lies between its `with` and the code
    /// that runs here (`CapBinding::shielded`).
    pub(super) fn bind_cap(&mut self, name: &str, id: CapId, ptr: Operand, shielded: bool) {
        let b = CapBinding {
            id,
            ptr,
            shielded,
            pruned: false,
            hidden: false,
        };
        self.cap_scopes
            .last_mut()
            .unwrap()
            .push((Rc::from(name), b));
    }

    /// Binds capability `name` as its maker had it bound (`b`, a `with` body's or closure's),
    /// at `ptr` unless pruned: one of the `inherited_caps`.
    pub(super) fn bind_inherited(
        &mut self,
        name: Rc<str>,
        mut b: CapBinding,
        ptr: Option<Operand>,
    ) {
        if let Some(ptr) = ptr {
            b.ptr = ptr;
        }
        self.cap_scopes.last_mut().unwrap().push((name, b));
    }

    pub(super) fn lookup_var(&self, name: &str) -> Option<&VarBinding> {
        let &(depth, at) = self.var_at.get(name)?.last()?;
        Some(&self.scopes[depth][at].1)
    }

    pub(super) fn lookup_cap(&self, name: &str) -> Option<&CapBinding> {
        self.cap_scopes
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
            .find(|(n, _)| **n == *name)
            .map(|(_, b)| b)
    }

    /// The innermost capability that is one of `effect` (`EffectKey::is_one_of`): of it, or of
    /// one including it, as the checker resolves a glue or canonical consumer parameter.
    pub(super) fn lookup_cap_by_effect(&self, effect: &EffectKey) -> Option<CapBinding> {
        self.cap_scopes
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
            .find(|(_, b)| b.id.effect().is_one_of(self.cx.idx, effect))
            .map(|(_, b)| b.reached().clone())
    }

    /// The `Free` capability serving `region`; `_` is this unit's ambient region, which its
    /// ambient-region capability parameters or its caller fix (`reg_subst`).
    fn lookup_free_cap(&self, region: &str) -> Option<(CapId, Operand)> {
        let region = match region {
            AMBIENT => self.reg_subst.get(AMBIENT)?.as_str(),
            r => r,
        };
        for (_, b) in self.cap_scopes.iter().rev().flat_map(|s| s.iter().rev()) {
            if b.id.serves_free() && b.id.region().as_deref() == Some(region) {
                return Some((b.id.clone(), b.reached().ptr.clone()));
            }
        }
        if self.owner_frees(region) {
            return Some((CapId::ArenaFree(region.to_string()), Operand::NullPtr));
        }
        self.extra_free_caps.get(region).cloned()
    }

    /// Whether `region` is an arena's or pool's, which its owner frees: one in scope, one this
    /// glue's or callee's caller passed as such, or one a capability in scope reaches (a glue's
    /// or callee's `Free` handler over an arena's `free`, which a box there never performs).
    pub(super) fn owner_frees(&self, region: &str) -> bool {
        let region = match region {
            AMBIENT => match self.reg_subst.get(AMBIENT) {
                Some(r) => r.as_str(),
                None => return false,
            },
            r => r,
        };
        self.arena_places.contains_key(region)
            || self.pool_places.contains_key(region)
            || matches!(
                self.extra_free_caps.get(region),
                Some((CapId::ArenaFree(_), _))
            )
            || (self.cap_scopes.iter().flatten()).any(|(_, b)| b.id.owner_cap_of(region))
    }

    /// The regions the type arguments `targs` of an instance made here name that their owner
    /// frees: a `free` there is the owner's, whatever capability the instance is given.
    pub(super) fn arena_regs(&self, targs: &[Ty]) -> Vec<String> {
        let mut regs = Vec::new();
        for t in targs {
            t.regions(&mut regs);
        }
        let mut owned: Vec<String> = Vec::new();
        for r in regs {
            if self.owner_frees(&r) && !owned.contains(&r) {
                owned.push(r);
            }
        }
        owned
    }

    /// Binds the `free` of each region of `regs` (`arena_regs`) in an instance's unit.
    pub(super) fn bind_arena_regs(&mut self, regs: impl IntoIterator<Item = String>) {
        for r in regs {
            let free = (CapId::ArenaFree(r.clone()), Operand::NullPtr);
            self.extra_free_caps.entry(r).or_insert(free);
        }
    }

    /// What reclaims a box or `Rc` cell in `region` (`free⟨r⟩`): its owner, performing no op,
    /// whatever `Free` serving it is in scope (core.md §4, the interpreter's `reclaim`), else
    /// the `Free` serving it (`lookup_free_cap`).
    pub(super) fn lookup_reclaim_cap(&self, region: &str) -> Option<(CapId, Operand)> {
        let region = match region {
            AMBIENT => self.reg_subst.get(AMBIENT)?.as_str(),
            r => r,
        };
        if self.owner_frees(region) {
            return Some((CapId::ArenaFree(region.to_string()), Operand::NullPtr));
        }
        if let Some(f) = self.site_free(region) {
            return Some(f);
        }
        if self.glue_fields
            && let Some(f) = self.extra_free_caps.get(region)
        {
            return Some(f.clone());
        }
        self.lookup_free_cap(region)
    }

    /// The `Free` a glue parameter serving `region` takes here: the destroy site's own
    /// (`site_free`); for a glue's fields, what its destroy site resolved (`glue_fields`); else
    /// the innermost serving it (`lookup_free_cap`), and in a `drop` block, for a raw slot's
    /// value no capability in scope serves, the site's.
    pub(super) fn lookup_glue_free(&self, region: &str) -> Option<(CapId, Operand)> {
        if let Some(f) = self.site_free(region) {
            return Some(f);
        }
        let site = || self.glue_free_caps.get(region).cloned();
        if self.glue_fields {
            site().or_else(|| self.lookup_free_cap(region))
        } else {
            self.lookup_free_cap(region).or_else(site)
        }
    }

    /// The first capability of the `destroy[caps]` being lowered that serves `region`'s `Free`.
    fn site_free(&self, region: &str) -> Option<(CapId, Operand)> {
        (self.site_frees.iter())
            .find(|(c, _)| c.serves_free() && c.region().as_deref() == Some(region))
            .cloned()
    }

    /// The region the capability for glue parameter `cp` serves, for a value whose `home` is
    /// `home`: the one `cp` names (`home` the value's, `_` this unit's), if it names one.
    pub(super) fn glue_region(&self, cp: &CapParam, home: Option<&str>) -> Option<String> {
        let r = match cp.region.as_deref() {
            Some(HOME) => home?,
            Some(AMBIENT) | None => return None,
            Some(r) => r,
        };
        match r {
            AMBIENT => self.reg_subst.get(AMBIENT).cloned(),
            r => Some(r.to_string()),
        }
    }

    /// The capability glue parameter `cp`, of instance `want`, takes lexically for a value whose
    /// `home` is `home`, as the checker's `glue_cap` resolves it: one serving the region `cp`
    /// names (`glue_region`), an arena's or pool's `free` being the owner's
    /// (`lookup_free_cap`); any of `want` where `cp` names none.
    pub(super) fn lookup_glue_cap(
        &self,
        cp: &CapParam,
        want: &EffectKey,
        home: Option<&str>,
    ) -> Option<(CapId, Operand)> {
        let Some(r) = self.glue_region(cp, home) else {
            return self.lookup_cap_by_effect(want).map(|b| (b.id, b.ptr));
        };
        if *want == EffectKey::Root(RootEffect::Free) {
            return self.lookup_glue_free(&r);
        }
        (self.cap_scopes.iter().rev().flat_map(|s| s.iter().rev()))
            .find(|(_, b)| *b.id.effect() == *want && b.id.region().as_deref() == Some(&r))
            .map(|(_, b)| (b.id.clone(), b.reached().ptr.clone()))
    }

    pub(super) fn resolve_cap_arg(&mut self, arg: &CapArg) -> Res<(CapId, Operand)> {
        match &arg.kind {
            CapArgKind::Name(n) => {
                let b = self
                    .lookup_cap(n)
                    .ok_or_else(|| format!("unknown capability `{n}`"))?;
                Ok((b.id.clone(), b.reached().ptr.clone()))
            }
            CapArgKind::Region(owner, which) => {
                let vb = self
                    .lookup_var(owner)
                    .ok_or_else(|| format!("unknown region owner `{owner}`"))?
                    .clone();
                let reg = vb.region_id.clone().unwrap_or_else(|| owner.to_string());
                match which {
                    RegionCap::Alloc if matches!(vb.ty, Ty::Owner(RegionClass::Pool, ..)) => {
                        let addr = self.pool_addr(&reg, arg.span)?;
                        Ok((CapId::PoolAlloc(reg), addr))
                    }
                    RegionCap::Alloc => {
                        let place = self.var_place(&vb)?;
                        let addr = self.addr_of_place(place);
                        Ok((CapId::ArenaAlloc(reg), addr))
                    }
                    RegionCap::Free => Ok((CapId::ArenaFree(reg), Operand::NullPtr)),
                }
            }
        }
    }

    /// Capability argument `arg` of the transfer at `span` (a call, a `with`, a `destroy`): a
    /// root `Panic` or `Fatal` the user's code passes carries `span`'s site as its pointer,
    /// which library code passes on unchanged and a halt under it names (`trap_at`, decision
    /// 4441). The pointer is otherwise unused, so the site costs a constant argument.
    pub(super) fn site_cap(&mut self, arg: &CapArg, span: Span) -> Res<(CapId, Operand)> {
        let (cid, cptr) = self.resolve_cap_arg(arg)?;
        let ptr = match cid {
            CapId::Root(RootEffect::Panic | RootEffect::Fatal) => self.trap_at(&cptr, span),
            _ => cptr,
        };
        Ok((cid, ptr))
    }

    pub(super) fn addr_of_place(&mut self, p: Place) -> Operand {
        self.temp(MirTy::Ptr, Rvalue::AddrOf(p))
    }

    pub(super) fn var_place(&mut self, vb: &VarBinding) -> Res<Place> {
        let mty = self.cx.mir_ty(&vb.ty, Span::default())?;
        if vb.by_ref {
            Ok(Place::deref(vb.local, mty))
        } else {
            Ok(Place::local(vb.local, mty))
        }
    }

    /// `vb`'s type; a tracked owner or pool also lists every type stored in its region since it
    /// was bound (`tracked_regs`).
    pub(super) fn var_ty(&self, vb: &VarBinding) -> Ty {
        let mut ty = vb.ty.clone();
        if let Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) = &mut ty
            && let Some(rid) = &vb.region_id
            && let Some(more) = self.cx.tracked_regs.get(rid)
        {
            for t in more {
                if !ts.contains(t) {
                    ts.push(t.clone());
                }
            }
        }
        ty
    }

    /// Records that region `reg` stores a value of `vty`, so its owner's release runs that
    /// type's glue (`var_ty`); returns the stored type, with `reg` written `home`.
    pub(super) fn note_stored(&mut self, reg: &str, vty: &Ty) -> Ty {
        let stored = vty.subst_region(reg, crate::syntax::HOME);
        let list = self.cx.tracked_regs.entry(reg.to_string()).or_default();
        if !list.contains(&stored) {
            list.push(stored.clone());
        }
        stored
    }

    /// The checker's type of `e`, a `with` or a `loop`, in this instance's terms; `None` when
    /// it is an enclosing clause's abstract answer, which only lowering the body gives a type.
    pub(super) fn checked_ty(&self, e: &Expr) -> Res<Option<Ty>> {
        let ty = (self.cx.idx.checked_ty(e))
            .ok_or_else(|| outside("an unchecked expression", e.span))?;
        Ok((!mentions_answer(ty)).then(|| self.checker_ty(ty)))
    }

    /// A type the checker recorded, in this instance's terms: a region binder the checker named
    /// is the region this function bound for it, any other name reads as `subst_ty` reads it.
    pub(super) fn checker_ty(&self, ty: &Ty) -> Ty {
        ty.map_regions(&|r| match self.checker_regions.get(r) {
            Some(rid) => rid.clone(),
            None => self.region_of(r),
        })
        .subst_ty(&self.ty_subst)
    }

    pub(super) fn subst_ty(&self, ty: &Ty) -> Ty {
        ty.map_regions(&|r| self.region_of(r))
            .subst_ty(&self.ty_subst)
    }

    /// The region a written region name `r` denotes here.
    pub(super) fn region_of(&self, r: &str) -> String {
        if let Some(s) = self.reg_subst.get(r) {
            return s.clone();
        }
        if let Some(vb) = self.lookup_var(r)
            && let Some(rid) = &vb.region_id
        {
            return rid.clone();
        }
        if let Some(cb) = self.lookup_cap(r)
            && let Some(rid) = cb.id.region()
        {
            return rid;
        }
        r.to_string()
    }

    /// A `with` of a handler whose clauses or `finally` hold a `par`: several threads drive its
    /// frame, so each has its own copy of the per-drive fields (`frame_field_place`).
    ///
    /// The frames of the handlers installed outside it need none, whatever the branches reach of
    /// them. A per-drive field is written as the `with` drives its body, on the thread that has
    /// the `with`, which waits below the `par`; or as a suspension or an abort of the body passes
    /// to the `with`, and none leaves a branch through a capability bound outside it, that of a
    /// continuation resumed there included (R-Par clauses 8 and 9). Where the checkers miss one (a
    /// callback called in the `par` whose type admits it), the runtime halts as it would leave.
    pub(super) fn note_par_handler(&mut self, hdecl: &HandlerDecl, frame: LayoutId) {
        let is_par = |e: &Expr| matches!(e.kind, ExprKind::Par { .. });
        let has_par = hdecl
            .clauses
            .iter()
            .any(|c| crate::check::any_expr(&c.body, is_par))
            || (hdecl.finally.as_ref()).is_some_and(|b| crate::check::any_expr(b, is_par));
        if has_par {
            let base = self.cx.hframes[&frame].base;
            self.cx.shared_frames.insert(base);
        }
    }

    /// Where the capabilities `bind_frame_caps` marked for `inst.covered` alone are bound.
    pub(super) fn covered_caps(&self, inst: &Inst) -> Vec<(usize, usize)> {
        let own = |id: &CapId| {
            let mut caps = inst.caps.iter().enumerate();
            caps.any(|(i, c)| c == id && !inst.shielded.contains(&i))
        };
        let mut out = Vec::new();
        for (i, scope) in self.cap_scopes.iter().enumerate() {
            for (j, (_, b)) in scope.iter().enumerate() {
                if b.shielded && own(&b.id) {
                    out.push((i, j));
                }
            }
        }
        out
    }

    /// A clause drives continuation `k` on and does more after: what a covered one suspends on
    /// from here is its own (`HandlerInst::covered`).
    pub(super) fn uncover(&mut self, k: &str) {
        if self.shields.is_empty()
            && let Some((_, caps)) = self.covered.take_if(|(own, _)| *own == k)
        {
            for (i, j) in caps {
                self.cap_scopes[i][j].1.shielded = false;
            }
        }
    }

    /// Binds each Δ_inst capability of `decl`, instantiated as `caps`, to its pointer in the
    /// handler frame `frame` behind `self_lid`: what a clause or `finally` performs through.
    /// Those `shielded` lists (by index) were supplied inside a `shield` the `with` is in, so a
    /// clause or `finally`, which runs at the `with`, runs inside it too.
    pub(super) fn bind_frame_caps(
        &mut self,
        self_lid: LocalId,
        frame: LayoutId,
        decl: &HandlerDecl,
        inst: &Inst,
    ) -> Res<()> {
        for (slot, r) in cap_param_regions(&decl.caps, &inst.caps) {
            self.reg_subst.entry(slot).or_insert(r);
        }
        for (i, (cp, cid)) in decl.caps.iter().zip(&inst.caps).enumerate() {
            let fplace = self.frame_field_place(self_lid, frame, HField::Cap(&cp.name))?;
            let tmp = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            let at = Operand::local(tmp, MirTy::Ptr);
            let shielded = inst.shielded.contains(&i) || inst.covered && self.cx.cap_suspends(cid);
            self.bind_cap(&cp.name, cid.clone(), at, shielded);
        }
        self.bind_arena_regs(inst.arena_regs.iter().cloned());
        if !inst.pools.is_empty() {
            let named = self.cx.state_pools(decl);
            for &i in &inst.pools {
                let fplace = self.frame_field_place(self_lid, frame, HField::Pool(i))?;
                let at = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
                let r = self.region_of(&named[i]);
                (self.pool_places.entry(r)).or_insert(Place::deref(at, MirTy::Pool));
            }
        }
        // A region owner field of the state owns the instance's `_` (R-Home clause 15).
        let region = self.region_of(crate::syntax::AMBIENT);
        for f in decl.fields.iter().filter(|f| matches!(f.ty, Ty::Owner(..))) {
            let place = self.frame_field_place(self_lid, frame, HField::State(&f.name))?;
            let (places, _) = self.owner_places(&f.ty);
            places.insert(region.clone(), place);
        }
        // So does a field holding an owned struct, by the home its type names.
        for f in &decl.fields {
            let ty = self.subst_ty(&f.ty).map_regions(&|r| self.region_of(r));
            if self.reaches_home_owner(&ty) {
                let place = self.frame_field_place(self_lid, frame, HField::State(&f.name))?;
                self.note_held_owner_fields(&ty, place, false);
            }
        }
        Ok(())
    }

    /// What releases handler state field `f` of type `fty` in frame `frame` behind `frame_ptr`
    /// when its handler's frame dies (`release_of`).
    pub(super) fn state_release(
        &mut self,
        frame_ptr: LocalId,
        frame: LayoutId,
        f: &Param,
        fty: &Ty,
    ) -> Res<Vec<MirStmt>> {
        if !self.cx.drops_arena(fty) {
            return Ok(Vec::new());
        }
        let place = self.frame_field_place(frame_ptr, frame, HField::State(&f.name))?;
        self.release_of(place, fty)
    }

    /// Field `field` of handler frame `frame` through pointer local `ptr_local`.
    pub(super) fn frame_field_place(
        &mut self,
        ptr_local: LocalId,
        frame: LayoutId,
        field: HField<'_>,
    ) -> Res<Place> {
        let idx = self.cx.hframe_index(frame, field)?;
        let mut place = self.struct_ptr_field(ptr_local, frame, idx);
        let base = self.cx.hframes[&frame].base;
        if field.per_drive() && self.cx.shared_frames.contains(&base) {
            // A shared-driven frame's per-drive fields are per thread (`weir_rt_comm`), sized
            // and aligned for the `.exits` layout too, whichever reaches the copy first: one
            // word-aligned `s.exit` more. The copy is aligned as the frame is, so its fields'
            // accesses claim what they claim in the frame (decision 3873, systems.md §19).
            let (size, align) = self.cx.layouts.type_layout(MirTy::Struct(base));
            let size = size.next_multiple_of(8) + 8;
            let l = self.new_local(MirTy::Ptr);
            self.push_stmt(MirStmt::IrCall {
                dst: Some(Place::local(l, MirTy::Ptr)),
                func: IrFn::Comm,
                args: vec![
                    Operand::local(ptr_local, MirTy::Ptr),
                    Operand::Int(size as i64),
                    Operand::Int(align.max(8) as i64),
                ],
            });
            place.local = l;
        }
        Ok(place)
    }

    /// Field `idx` of struct `s` through pointer local `ptr_local`; a 16-aligned `Bytes`
    /// state field (`Layouts::bytes_blob`) is its `Bytes`.
    pub(super) fn struct_ptr_field(&self, ptr_local: LocalId, s: LayoutId, idx: usize) -> Place {
        let layouts = &self.cx.layouts;
        let fty = match layouts[s].fields()[idx] {
            MirTy::Struct(b) if let LayoutKind::Struct { blob: Some(n), .. } = layouts[b].kind => {
                MirTy::Bytes(n)
            }
            t => t,
        };
        Place::field_of_ptr(ptr_local, s, idx, fty)
    }

    pub(super) fn rt(&mut self, dst: Option<Place>, func: RtFn, args: Vec<Operand>) {
        self.push_stmt(MirStmt::RtCall { dst, func, args });
    }

    /// A runtime call whose result lands in a fresh local of type `ty`, read as an operand.
    pub(super) fn rt_value(&mut self, ty: MirTy, func: RtFn, args: Vec<Operand>) -> Operand {
        let l = self.new_local(ty);
        self.rt(Some(Place::local(l, ty)), func, args);
        Operand::local(l, ty)
    }

    /// Field `fname` of struct `sname` instantiated at `stargs` in region `home`: its layout,
    /// its index, and its type.
    pub(super) fn field_of(
        &mut self,
        sname: &str,
        home: Option<&str>,
        stargs: &[Ty],
        fname: &str,
    ) -> Res<(LayoutId, usize, Ty)> {
        let sdecl =
            (self.cx.idx.struct_decl(sname)).ok_or_else(|| format!("unknown struct `{sname}`"))?;
        let mname = self.cx.ensure_struct_layout(sdecl, stargs)?;
        let idx = (self.cx.named(&sdecl.fields, |p| p.name.as_str(), fname))
            .ok_or_else(|| format!("`{sname}` has no field `{fname}`"))?;
        let fparam = &sdecl.fields[idx];
        let fty = homed(&fparam.ty, home).subst_ty(&subst_for(&sdecl.tparams, stargs));
        Ok((mname, idx, fty))
    }

    pub(super) fn type_has_home(&self, name: &str) -> bool {
        let mut rs = Vec::new();
        if let Some(s) = self.cx.idx.struct_decl(name) {
            for f in &s.fields {
                f.ty.regions(&mut rs);
            }
        } else if let Some(e) = self.cx.idx.enum_decl(name) {
            for v in &e.variants {
                for (ft, _) in &v.fields {
                    ft.regions(&mut rs);
                }
            }
        }
        rs.iter().any(|r| r == crate::syntax::HOME)
    }

    /// Variant `v` of enum `en` at `inst_targs` with payloads `arg_ops`, in a fresh temporary.
    pub(super) fn variant_value(
        &mut self,
        en: &'p EnumDecl,
        v: &VariantDecl,
        inst_targs: &[Ty],
        arg_ops: Vec<Operand>,
    ) -> Res<Operand> {
        let mname = self.cx.ensure_enum_layout(en, inst_targs)?;
        let vlayout = self
            .cx
            .variant_layout(mname, &v.name)
            .ok_or_else(|| format!("unknown variant `{}`", v.name))?
            .clone();
        let emty = MirTy::Struct(mname);
        let dst = self.new_local(emty);
        self.write_variant(dst, mname, &vlayout, arg_ops);
        Ok(Operand::local(dst, emty))
    }

    /// Writes variant `v` of enum layout `e`, with `payload`, over the whole of local `dst`.
    pub(super) fn write_variant(
        &mut self,
        dst: LocalId,
        e: LayoutId,
        v: &VariantLayout,
        payload: Vec<Operand>,
    ) {
        let whole = Place::local(dst, MirTy::Struct(e));
        self.assign(whole.clone(), Rvalue::ZeroInit(whole.ty));
        if let Some((place, tag)) = self.cx.layouts[e].tag_write(whole.clone(), v) {
            self.assign(place, tag);
        }
        for (op, &(off, fmty)) in payload.into_iter().zip(&v.fields) {
            let fplace = whole.clone().project(PlaceElem::EnumPayload(off, fmty));
            self.assign(fplace, Rvalue::Use(op));
        }
    }

    /// Which variant the enum of layout `e` at `whole` is, as `LayoutRow::tag_operand` types a
    /// variant's: read now into a temporary, so a later store to `whole` changes no read taken,
    /// or the one variant's constant when no tag is stored.
    pub(super) fn read_tag(&mut self, whole: Place, e: LayoutId) -> Operand {
        match self.cx.layouts[e].tag_read(whole) {
            TagRead::Known(tag) => tag,
            TagRead::Computed(ty, read) => self.temp(ty, read),
        }
    }

    /// The address of the pool owner that region `reg` names.
    pub(super) fn pool_addr(&mut self, reg: &str, span: Span) -> Res<Operand> {
        let place = if let Some(p) = self.pool_places.get(reg).cloned() {
            p
        } else if let Some(vb) = self.lookup_var(reg).cloned() {
            self.var_place(&vb)?
        } else {
            return Err(Outside::at(format!("unknown pool region `{reg}`"), span));
        };
        Ok(self.addr_of_place(place))
    }

    /// Where a root panic at `span` halts (decision 4441): `span` itself in the user's code; in
    /// library code (a row copy of std's too, `Program::library_at`), the site the user's code
    /// passed down as the root `Panic` capability's pointer `cptr` (`site_cap`), as the
    /// interpreter's `M::trap_site` walks back to it.
    pub(super) fn trap_at(&self, cptr: &Operand, span: Span) -> Operand {
        if self.cx.idx.program().library_at(span) {
            cptr.clone()
        } else {
            Operand::Str(self.cx.sources.site(span))
        }
    }

    /// What dropping the value of type `ty` at `place` without a `destroy` runs (R-Owner clause
    /// 10), of a type that `drops_arena`: the release of the arena it is, its mutex's contents',
    /// or a call of its type's `release_fn`. A moved-out place is zeroed, and releases nothing.
    fn release_of(&mut self, place: Place, ty: &Ty) -> Res<Vec<MirStmt>> {
        match ty {
            Ty::Owner(RegionClass::Arena, ..) => Ok(vec![MirStmt::RtCall {
                dst: None,
                func: RtFn::ArenaDestroy,
                args: vec![Operand::Addr(place)],
            }]),
            Ty::Mutex(inner) => {
                let MirTy::Struct(mutex) = place.ty else {
                    return Err(format!("a mutex laid out as `{:?}`", place.ty).into());
                };
                let contents = self.cx.layouts[mutex].fields()[1];
                self.release_of(place.project(PlaceElem::Field(1, contents)), inner)
            }
            _ => {
                let callee = Callee::Fn(self.cx.release_fn(ty)?);
                let at = self.new_local(MirTy::Ptr);
                let dst = self.new_local(MirTy::Unit);
                Ok(vec![
                    MirStmt::Assign(Place::local(at, MirTy::Ptr), Rvalue::AddrOf(place)),
                    MirStmt::Call {
                        dst: Place::local(dst, MirTy::Unit),
                        callee,
                        ret: RetShape::Plain,
                        args: vec![Operand::local(at, MirTy::Ptr)],
                    },
                ])
            }
        }
    }

    /// Drops the value of type `ty` at `place` where nothing takes it: a binding's at its
    /// scope's end, a statement's value, a loop body's, a wildcard's, the rest of a temporary.
    pub(super) fn drop_place(&mut self, place: Place, ty: &Ty) -> Res<()> {
        if self.cx.drops_arena(ty) {
            for s in self.release_of(place, ty)? {
                self.push_stmt(s);
            }
        }
        Ok(())
    }

    /// `drop_place` of the value `op`.
    pub(super) fn drop_value(&mut self, op: &Operand, ty: &Ty) -> Res<()> {
        match op {
            Operand::Place(p) => self.drop_place(p.clone(), ty),
            _ => Ok(()),
        }
    }

    /// Whether destroying a value of `ty` here does anything: a box whose `Free` is an arena's,
    /// which releases nothing, holding nothing whose destruction does, is dead. An explicit
    /// `Free` capability reaches the glue's boxes, so with one the glue runs.
    pub(super) fn destroy_runs(&self, ty: &Ty, explicit_caps: Option<&[(CapId, Operand)]>) -> bool {
        if !self.cx.needs_destroy_call(ty) {
            return false;
        }
        explicit_caps.is_some_and(|exp| exp.iter().any(|(cid, _)| cid.frees()))
            || self.destroy_runs_in(ty, &mut HashSet::new())
    }

    /// `destroy_runs` without the explicit capabilities; a type met again adds nothing.
    fn destroy_runs_in(&self, ty: &Ty, seen: &mut HashSet<Ty>) -> bool {
        let frees = |reg| {
            !matches!(
                self.lookup_reclaim_cap(reg),
                None | Some((CapId::ArenaFree(_), _))
            )
        };
        match ty {
            Ty::Owner(..) | Ty::Rc(..) => true,
            Ty::Mutex(inner) | Ty::Array(_, inner) => self.destroy_runs_in(inner, seen),
            // A `dyn` box's captured boxes share its region: its release runs where a box's
            // would (R-Dyn).
            Ty::Dyn(reg, ..) => frees(reg),
            Ty::Boxed(reg, inner) => {
                frees(reg) || self.destroy_runs_in(&box_payload(reg, inner), seen)
            }
            Ty::Named(n, home, args) => {
                self.cx.idx.struct_decl(n).is_some_and(|s| s.drop.is_some())
                    || seen.insert(ty.clone())
                        && (self.cx.idx.fields_homed(n, home.as_deref(), args))
                            .is_some_and(|fs| fs.iter().any(|t| self.destroy_runs_in(t, seen)))
            }
            inert_ty!() => false,
        }
    }
}

/// Whether a struct's field of declared type `t` may hold its home's owner (R-Home clause 15):
/// an owner, or a struct in the same home.
fn home_owner_field(t: &Ty) -> bool {
    match t {
        Ty::Owner(..) => true,
        Ty::Named(_, Some(h), _) => h == crate::syntax::HOME,
        Ty::Array(_, t) => home_owner_field(t),
        _ => false,
    }
}

/// Whether `ty` mentions an enclosing clause's abstract answer type.
fn mentions_answer(ty: &Ty) -> bool {
    matches!(ty, Ty::Answer(_)) || ty.args().any(|(_, t)| mentions_answer(t))
}
