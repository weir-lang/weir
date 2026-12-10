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
            moved_self_fields: HashSet::new(),
            guards: Vec::new(),
            held_ops: Vec::new(),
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
            let (places, mty) = self.owner_places(owner);
            let mut place = Place::local(local, if derefs == 0 { mty } else { lty });
            for i in 1..=derefs {
                let t = if i == derefs { mty } else { MirTy::Ptr };
                place.proj.push(PlaceElem::Deref(t));
                place.ty = t;
            }
            places.insert(r.clone(), place);
        }
        self.note_held_owners(&ty, local);
        let vb = VarBinding {
            local,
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

    /// Binds `name` to the outer binding `vb`, which this function (a closure's or a `with`
    /// body's) reaches through the pointer in `local`.
    pub(super) fn bind_by_ref(&mut self, name: String, vb: VarBinding, local: LocalId) {
        if let Some(r) = &vb.region_id {
            let (places, mty) = self.owner_places(&vb.ty);
            places.insert(r.clone(), Place::deref(local, mty));
        }
        if self.holds_home_owner(&vb.ty)
            && let Ok(mty) = self.cx.mir_ty(&vb.ty, Span::default())
        {
            self.note_held_owner_fields(&vb.ty, Place::deref(local, mty));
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
            ..vb
        };
        self.push_var(name, vb);
    }

    /// Records where the owners a local `local` of type `ty` holds live (R-Home clause 15): a
    /// struct, or a borrow of one, whose fields hold its home's owner.
    fn note_held_owners(&mut self, ty: &Ty, local: LocalId) {
        if !self.holds_home_owner(ty) {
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
        self.note_held_owner_fields(ty, place);
    }

    /// Whether `ty`, through borrows, is a homed struct a field of which may hold its home's
    /// owner: an owner, or a struct in the same home.
    pub(super) fn holds_home_owner(&self, mut ty: &Ty) -> bool {
        while let Ty::Borrow(_, t, _) = ty {
            ty = t;
        }
        let Ty::Named(sname, Some(_), _) = ty else {
            return false;
        };
        self.cx
            .idx
            .struct_decl(sname)
            .is_some_and(|s| s.fields.iter().any(|f| home_owner_field(&f.ty)))
    }

    /// `note_held_owners` for a value of type `ty` at `place`: each field holding the home's
    /// owner, directly or through an owned struct in the same home, is that region's owner.
    pub(super) fn note_held_owner_fields(&mut self, ty: &Ty, mut place: Place) {
        let mut ty = ty;
        while let Ty::Borrow(_, t, _) = ty {
            let Ok(mty) = self.cx.mir_ty(t, Span::default()) else {
                return;
            };
            place.proj.push(PlaceElem::Deref(mty));
            place.ty = mty;
            ty = t;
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
            if matches!(fty, Ty::Owner(..)) {
                let (places, _) = self.owner_places(&fty);
                places.insert(home.to_string(), fplace);
            } else if matches!(&fty, Ty::Named(_, Some(h), _) if h == home) {
                self.note_held_owner_fields(&fty, fplace);
            }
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

    /// A `with` of a handler whose clauses or `finally` hold a `par`: its frame is shared-driven,
    /// and a drive-capable handler its `par` branches can reach from outside it, other than
    /// itself, keeps them on one thread (two branches could drive that frame at once).
    pub(super) fn note_par_handler(
        &mut self,
        hdecl: &HandlerDecl,
        cap_ids: &[CapId],
        frame: LayoutId,
    ) {
        let is_par = |e: &Expr| matches!(e.kind, ExprKind::Par { .. });
        let has_par = hdecl
            .clauses
            .iter()
            .any(|c| crate::check::any_expr(&c.body, is_par))
            || (hdecl.finally.as_ref()).is_some_and(|b| crate::check::any_expr(b, is_par));
        if !has_par {
            return;
        }
        fn drives(cx: &LowerCtx<'_, '_>, c: &CapId, out: &mut Option<String>) {
            if let CapId::User(i) = c {
                if out.is_none()
                    && cx
                        .idx
                        .handler(&i.handler)
                        .is_some_and(|h| cx.handler_drives(h))
                {
                    *out = Some(i.handler.clone());
                }
                for c in &i.caps {
                    drives(cx, c, out);
                }
            }
        }
        let mut blocker = None;
        let outer = (self.cap_scopes.iter().flatten()).map(|(_, b)| &b.id);
        for c in outer.chain(cap_ids) {
            drives(self.cx, c, &mut blocker);
        }
        let base = self.cx.hframes[&frame].base;
        let slot = self.cx.shared_frames.entry(base).or_default();
        if slot.is_none() {
            *slot = blocker;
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
        caps: &[CapId],
        shielded: &[usize],
    ) -> Res<()> {
        for (slot, r) in cap_param_regions(&decl.caps, caps) {
            self.reg_subst.entry(slot).or_insert(r);
        }
        for (i, (cp, cid)) in decl.caps.iter().zip(caps).enumerate() {
            let fplace = self.frame_field_place(self_lid, frame, HField::Cap(&cp.name))?;
            let tmp = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            let at = Operand::local(tmp, MirTy::Ptr);
            self.bind_cap(&cp.name, cid.clone(), at, shielded.contains(&i));
        }
        // A region owner field of the state owns the instance's `_` (R-Home clause 15).
        let region = self.region_of(crate::syntax::AMBIENT);
        for f in decl.fields.iter().filter(|f| matches!(f.ty, Ty::Owner(..))) {
            let place = self.frame_field_place(self_lid, frame, HField::State(&f.name))?;
            let (places, _) = self.owner_places(&f.ty);
            places.insert(region.clone(), place);
        }
        Ok(())
    }

    /// What releases handler state field `f` of type `fty` in frame `frame` behind `frame_ptr`
    /// when its handler's frame dies: the arena it is, or holds in a mutex, is destroyed
    /// (`dropped_arena`).
    pub(super) fn state_release(
        &mut self,
        frame_ptr: LocalId,
        frame: LayoutId,
        f: &Param,
        fty: &Ty,
    ) -> Res<Option<MirStmt>> {
        if !matches!(fty, Ty::Owner(RegionClass::Arena, ..) | Ty::Mutex(_)) {
            return Ok(None);
        }
        let place = self.frame_field_place(frame_ptr, frame, HField::State(&f.name))?;
        Ok(self.dropped_arena(place, fty).map(|arena| MirStmt::RtCall {
            dst: None,
            func: RtFn::ArenaDestroy,
            args: vec![Operand::Addr(arena)],
        }))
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
        if field.per_drive() && self.cx.shared_frames.contains_key(&base) {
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

    /// The arena owner that dropping the value of type `ty` at `place` without a `destroy`
    /// releases: the value itself or, through mutexes, their contents. An owner a struct, an
    /// enum or an array holds stays, as the interpreter's `dropped` leaves it.
    pub(super) fn dropped_arena(&self, place: Place, ty: &Ty) -> Option<Place> {
        match ty {
            Ty::Owner(RegionClass::Arena, ..) => Some(place),
            Ty::Mutex(inner) => {
                let MirTy::Struct(mutex) = place.ty else {
                    return None;
                };
                let contents = self.cx.layouts[mutex].fields()[1];
                self.dropped_arena(place.project(PlaceElem::Field(1, contents)), inner)
            }
            _ => None,
        }
    }

    /// Drops the value of type `ty` at `place` where nothing takes it: a statement's value, a
    /// loop body's, a wildcard's, the rest of a temporary.
    pub(super) fn drop_place(&mut self, place: Place, ty: &Ty) {
        if let Some(a) = self.dropped_arena(place, ty) {
            self.rt(None, RtFn::ArenaDestroy, vec![Operand::Addr(a)]);
        }
    }

    /// `drop_place` of the value `op`.
    pub(super) fn drop_value(&mut self, op: &Operand, ty: &Ty) {
        if let Operand::Place(p) = op {
            self.drop_place(p.clone(), ty);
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
        _ => false,
    }
}

/// Whether `ty` mentions an enclosing clause's abstract answer type.
fn mentions_answer(ty: &Ty) -> bool {
    matches!(ty, Ty::Answer(_)) || ty.args().any(|(_, t)| mentions_answer(t))
}
