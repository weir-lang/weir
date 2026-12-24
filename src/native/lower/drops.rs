//! Destruction: drop glue, box and `Rc` frees, tracked-owner and pool releases through glue kinds.

use super::*;
use crate::syntax::scalar_ty;
use std::collections::BTreeSet;

/// A struct or enum whose drop glue lowering builds.
#[derive(Clone, Copy)]
pub(super) enum GlueDecl<'p> {
    Struct(&'p StructDecl),
    Enum(&'p EnumDecl),
}

impl<'p> GlueDecl<'p> {
    pub(super) fn name(self) -> &'p str {
        match self {
            GlueDecl::Struct(s) => &s.name,
            GlueDecl::Enum(e) => &e.name,
        }
    }

    pub(super) fn tparams(self) -> &'p [crate::syntax::TypeParam] {
        match self {
            GlueDecl::Struct(s) => &s.tparams,
            GlueDecl::Enum(e) => &e.tparams,
        }
    }

    /// Its `drop` block: only a struct has one.
    pub(super) fn drop(self) -> Option<&'p crate::syntax::DropDecl> {
        match self {
            GlueDecl::Struct(s) => s.drop.as_ref(),
            GlueDecl::Enum(_) => None,
        }
    }
}

/// A region owner whose release runs the glue of what it stores, by glue kind.
#[derive(Clone, Copy)]
enum Releasing {
    Tracked,
    Pool,
}

/// The `Free` capability serving each region, with its operand where it is read.
type Frees = BTreeMap<String, (CapId, Operand)>;

impl<'a, 'p> LowerCtx<'a, 'p> {
    fn glue_decl(&self, name: &str) -> Option<GlueDecl<'p>> {
        (self.idx.struct_decl(name).map(GlueDecl::Struct))
            .or_else(|| self.idx.enum_decl(name).map(GlueDecl::Enum))
    }

    pub(super) fn ensure_glue_layout(&mut self, decl: GlueDecl<'p>, targs: &[Ty]) -> Res<LayoutId> {
        match decl {
            GlueDecl::Struct(s) => self.ensure_struct_layout(s, targs),
            GlueDecl::Enum(e) => self.ensure_enum_layout(e, targs),
        }
    }

    /// The glue of a value of type `ty` registered in region `reg`, which a release site
    /// instantiates, called with the value's address and a capability pack of `pack_len` slots:
    /// each `(id, slot)` of `slots` is bound to `id` from pack slot `slot`. When `owned`, `reg`
    /// is an arena's or pool's, which its owner frees (`owner_frees`): reclaim there performs no
    /// `free`. Glue that may suspend, by a capability of its pack, is a fallible function
    /// (`FnRoles::SUSPENDING_GLUE`, decision 3590) the site calls itself; any other is the
    /// runtime's.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instantiate_pool_drop(
        &mut self,
        ty: &Ty,
        reg: &str,
        owned: bool,
        slots: &[(CapId, usize)],
        pack_len: usize,
        span: Span,
    ) -> Res<String> {
        let suspends = slots.iter().any(|(cid, _)| self.cap_suspends(cid));
        let key = UnitKey::PoolDrop {
            ty: ty.clone(),
            reg: reg.to_string(),
            owned,
            slots: slots.to_vec(),
            pack_len,
        };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.fresh_sym(&format!("pool_drop.{}", mangle_ty(ty)));
        self.instances.insert(key, sym.clone());
        if suspends {
            self.mark_fn(&sym, FnRoles::SUSPENDING_GLUE);
        }

        let pack = self.ensure_pool_caps_layout(pack_len);
        let val_mty = self.mir_ty(ty, span)?;
        let mut fb = FnBuilder::new(
            self,
            sym.clone(),
            MirTy::Unit,
            FnShape::fallible_if(suspends),
        );
        let ptr_lid = fb.add_param(MirTy::Ptr);
        let caps_lid = fb.add_param(MirTy::Ptr);
        if owned {
            fb.arena_places
                .insert(reg.to_string(), Place::local(ptr_lid, MirTy::Arena));
            fb.pool_places
                .insert(reg.to_string(), Place::local(ptr_lid, MirTy::Pool));
        }
        for (cid, i) in slots {
            let fplace = Place::field_of_ptr(caps_lid, pack, *i, MirTy::Ptr);
            let tmp = fb.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            let cap_op = Operand::local(tmp, MirTy::Ptr);
            if cid.frees()
                && let Some(creg) = cid.region()
            {
                fb.extra_free_caps
                    .insert(creg, (cid.clone(), cap_op.clone()));
            }
            fb.bind_cap("pool_cap", cid.clone(), cap_op, false);
        }
        let val_loc = fb.new_local(val_mty);
        let deref_p = Place::deref(ptr_lid, val_mty);
        fb.assign(
            Place::local(val_loc, val_mty),
            Rvalue::Use(Operand::Place(deref_p)),
        );
        fb.emit_destroy_value(val_loc, ty, None, span)?;
        if fb.cur.is_some() {
            fb.emit_return_ok(Operand::Unit);
        }
        let mir_fn = fb.finish();
        self.push_fn(mir_fn);
        Ok(sym)
    }

    /// The glue kind of a value of type `stored` (its region written `home`), numbered from 1
    /// across the program: a registry entry names its type by it, so the glue a release runs is
    /// the one its destroy site instantiates with the capabilities in scope there.
    pub(super) fn glue_kind(&mut self, stored: &Ty) -> i64 {
        let key = stored.erase_regions();
        let i = match self.glue_kinds.iter().position(|t| *t == key) {
            Some(i) => i,
            None => {
                self.glue_kinds.push(key);
                self.glue_kinds.len() - 1
            }
        };
        i as i64 + 1
    }

    /// `glue(kind, ptr, caps)`: runs the glue `arms` names for `kind`. A kind with no arm is a
    /// registered type the destroy site's owner type does not list, which the checker excludes.
    fn build_glue_dispatcher(&mut self, arms: Vec<(i64, String)>) -> Res<String> {
        let key = UnitKey::GlueDispatch { arms: arms.clone() };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.fresh_sym("glue");
        self.instances.insert(key, sym.clone());
        let missing = "a tracked value of a type its owner does not list";
        self.build_dispatcher(sym.clone(), arms, missing)?;
        Ok(sym)
    }

    /// Function `sym`, `glue(kind, ptr, caps)`, running the glue `arms` names for `kind` and
    /// halting with `missing` for any other.
    fn build_dispatcher(
        &mut self,
        sym: String,
        arms: Vec<(i64, String)>,
        missing: &str,
    ) -> Res<()> {
        let mut fb = FnBuilder::new(self, sym, MirTy::Unit, FnShape::Plain);
        let kind = fb.add_param(MirTy::Int);
        let ptr = fb.add_param(MirTy::Ptr);
        let caps = fb.add_param(MirTy::Ptr);
        let done = fb.new_block();
        let missing_bb = fb.new_block();
        let blocks: Vec<BlockId> = arms.iter().map(|_| fb.new_block()).collect();
        fb.terminate(Terminator::Switch {
            discr: Operand::local(kind, MirTy::Int),
            targets: (arms.iter().zip(&blocks))
                .map(|((k, _), b)| (*k, *b))
                .collect(),
            otherwise: missing_bb,
        });
        for ((_, glue), bb) in arms.into_iter().zip(blocks) {
            fb.cur = Some(bb);
            let args = vec![
                Operand::local(ptr, MirTy::Ptr),
                Operand::local(caps, MirTy::Ptr),
            ];
            // Glue takes no A edge (R-DropRow): an unwind out of it is unreachable here.
            fb.call_glue(glue, args)?;
            fb.terminate(Terminator::Goto(done));
        }
        fb.cur = Some(missing_bb);
        fb.terminate(Terminator::Halt(Operand::Str(missing.into())));
        fb.cur = Some(done);
        fb.emit_return_ok(Operand::Unit);
        let f = fb.finish();
        self.push_fn(f);
        Ok(())
    }
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The function releasing the arenas the value of type `ty` behind its parameter holds
    /// (`drops_arena`), in the order a `destroy` of it would: its glue, called where no unwind
    /// edge is, since a release takes none (R-Owner clause 6).
    pub(super) fn release_fn(&mut self, ty: &Ty) -> Res<String> {
        let key = ty.erase_regions();
        if let Some(sym) = self.releases.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.fresh_sym("release");
        self.releases.insert(key, sym.clone());
        let mty = self.mir_ty(ty, Span::default())?;
        let mut fb = FnBuilder::new(self, sym.clone(), MirTy::Unit, FnShape::Plain);
        let at = fb.add_param(MirTy::Ptr);
        let held = Rvalue::Use(Operand::Place(Place::deref(at, mty)));
        let val = fb.temp_local(mty, held);
        fb.emit_destroy_value(val, ty, None, Span::default())?;
        fb.emit_return_ok(Operand::Unit);
        let f = fb.finish();
        self.push_fn(f);
        Ok(sym)
    }
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// `destroy[caps]` of the `ty` in `val_local`: every glue and box reclaim it runs takes
    /// `caps` first, then what is in scope (R-DropRow clause 9).
    pub(super) fn emit_destroy_site(
        &mut self,
        val_local: LocalId,
        ty: &Ty,
        explicit_caps: Option<Vec<(CapId, Operand)>>,
        span: Span,
    ) -> Res<()> {
        let site = explicit_caps.clone().unwrap_or_default();
        let saved = std::mem::replace(&mut self.site_frees, site);
        let done = self.emit_destroy_value(val_local, ty, explicit_caps.as_deref(), span);
        self.site_frees = saved;
        done
    }

    pub(super) fn emit_destroy_value(
        &mut self,
        val_local: LocalId,
        ty: &Ty,
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<()> {
        match ty {
            Ty::Owner(RegionClass::Arena, ..) => {
                self.rt(
                    None,
                    RtFn::ArenaDestroy,
                    vec![Operand::Addr(Place::local(val_local, MirTy::Arena))],
                );
                Ok(())
            }
            Ty::Owner(RegionClass::Tracked, _, ts) => {
                self.emit_destroy_tracked(val_local, Releasing::Tracked, ts, explicit_caps, span)
            }
            Ty::Owner(RegionClass::Pool, _, ts) => {
                self.emit_destroy_tracked(val_local, Releasing::Pool, ts, explicit_caps, span)
            }
            Ty::Array(n, inner) => {
                self.emit_destroy_array(val_local, (n.known(), inner), explicit_caps, span)
            }
            Ty::Mutex(inner) => {
                let inner_mty = self.cx.mir_ty(inner, span)?;
                let val_place = Place {
                    local: val_local,
                    proj: vec![PlaceElem::Field(1, inner_mty)],
                    ty: inner_mty,
                };
                let inner_loc =
                    self.temp_local(inner_mty, Rvalue::Use(Operand::Place(val_place.clone())));
                self.assign(val_place, Rvalue::ZeroInit(inner_mty));
                self.emit_destroy_value(inner_loc, inner, explicit_caps, span)
            }
            Ty::Rc(count, reg, payload) => {
                self.emit_destroy_rc(val_local, (*count, reg), payload, explicit_caps, span)?;
                self.assign(
                    Place::local(val_local, MirTy::Ptr),
                    Rvalue::Use(Operand::NullPtr),
                );
                Ok(())
            }
            Ty::Dyn(reg, ..) => self.emit_destroy_dyn(val_local, reg, span),
            // The block is always freed; what the payload's destruction runs depends on its type.
            Ty::Boxed(reg, inner) => {
                let payload = box_payload(reg, inner);
                let smty = self.cx.mir_ty(inner, span)?;
                if self.destroy_runs(&payload, explicit_caps) {
                    let inner_loc = self.new_local(smty);
                    let deref_p = Place::deref(val_local, smty);
                    self.assign(
                        Place::local(inner_loc, smty),
                        Rvalue::Use(Operand::Place(deref_p)),
                    );
                    self.emit_destroy_value(inner_loc, &payload, explicit_caps, span)?;
                }
                self.emit_box_free(val_local, (reg, inner, smty), span)
            }
            Ty::Named(sname, home, stargs) => {
                let named = (sname.as_str(), stargs.as_slice(), home.clone());
                self.emit_destroy_named(val_local, named, explicit_caps, span)
            }
            inert_ty!() => Ok(()),
        }
    }

    /// The reclaim of the block of box `val_local` (`Box[reg] inner`, the payload's MIR type
    /// `smty`): `free(m)` of its address and size through `free⟨reg⟩`.
    pub(super) fn emit_box_free(
        &mut self,
        val_local: LocalId,
        (reg, inner, smty): (&str, &Ty, MirTy),
        span: Span,
    ) -> Res<()> {
        let Some((fcid, fptr)) = self.lookup_reclaim_cap(reg) else {
            return Ok(());
        };
        let (size, _) = self.value_layout(inner, &smty);
        let ptr = Operand::local(val_local, MirTy::Ptr);
        let size = Operand::Fixed(IntTy::Usize, size as i128);
        self.emit_free_cap(&fcid, fptr, (ptr, size), span)
    }

    /// Runs the glue of the struct or enum value in `local` (`name[targs]`, its region written
    /// `home`), destroyed at `span`. An explicit `destroy[caps]` capability of an effect wins
    /// over the one in scope.
    fn emit_destroy_named(
        &mut self,
        local: LocalId,
        (name, targs, home): (&str, &[Ty], Option<crate::syntax::TyName>),
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<()> {
        let Some(decl) = self.cx.glue_decl(name) else {
            return Ok(());
        };
        let ty = Ty::Named(name.into(), home.clone(), targs.to_vec());
        if !self.destroy_runs(&ty, explicit_caps) {
            return Ok(());
        }
        let mname = self.cx.ensure_glue_layout(decl, targs)?;
        let sub = subst_for(decl.tparams(), targs);
        let mut call_args = vec![self.addr_of_place(Place::local(local, MirTy::Struct(mname)))];
        // Its `drop` block's capability parameters.
        let mut caps = Vec::new();
        let mut cap_ops = Vec::new();
        if let Some(d) = decl.drop() {
            for cp in &d.caps {
                let want = EffectKey::param(self.cx.idx, cp, &sub);
                let serves = self.glue_region(cp, home.as_deref());
                let explicit = explicit_caps.and_then(|exp| {
                    exp.iter().find(|(cid, _)| {
                        cid.effect().is_one_of(self.cx.idx, &want)
                            && (serves.as_deref())
                                .is_none_or(|r| cid.region().as_deref() == Some(r))
                    })
                });
                let (cid, op) = match explicit {
                    Some((cid, op)) => (cid.clone(), op.clone()),
                    None => match self.lookup_glue_cap(cp, &want, home.as_deref()) {
                        Some(found) => found,
                        None => return Err(self.no_glue_cap(&want, &ty, serves, span)),
                    },
                };
                caps.push(cid);
                cap_ops.push(op);
            }
        }
        // What its fields' glue performs, as the destroy site resolves it (`struct_glue_body`
        // puts the `drop` block's capabilities behind these): one per effect and region a
        // field's `drop` block names, then one per effect that names none, an explicit one
        // first (`site_drop_cap`), each moved last when met again, so a lookup in the glue
        // naming no region finds the innermost the site would (decision 7297).
        let mut extra: Vec<(CapId, Operand)> = Vec::new();
        for key in self.drop_cap_keys(&ty, false) {
            if let Some(found) = self.site_drop_cap(&key, explicit_caps) {
                extra.retain(|(c, _)| *c != found.0);
                extra.push(found);
            }
        }
        let extra_caps: Vec<CapId> = extra.iter().map(|(c, _)| c.clone()).collect();
        call_args.extend(extra.into_iter().map(|(_, op)| op));
        call_args.extend(cap_ops);

        let mut frees = Frees::new();
        self.collect_ty_frees(&ty, &mut frees, &mut HashSet::new());
        let mut free_caps = BTreeMap::new();
        for (r, (cid, op)) in frees {
            free_caps.insert(r, cid);
            call_args.push(op);
        }
        // The `Free[r]` of its fields' glue, resolved here (decision 552).
        let (mut regions, mut seen) = (BTreeSet::new(), HashSet::new());
        for t in (self.cx.idx.fields_homed(name, home.as_deref(), targs))
            .into_iter()
            .flatten()
        {
            self.collect_glue_free_regions(&t, &mut regions, &mut seen);
        }
        let mut glue_frees = BTreeMap::new();
        for r in regions {
            if let Some((cid, op)) = self.lookup_glue_free(&r) {
                glue_frees.insert(r, cid);
                call_args.push(op);
            }
        }
        // The pool owning its home, which its `drop` blocks reach `Gen[home]` handles through.
        let home_pool = match home.as_deref().and_then(|h| self.pool_places.get(h)) {
            Some(p) => {
                let p = p.clone();
                call_args.push(self.addr_of_place(p));
                true
            }
            None => false,
        };
        let sym = (self.cx)
            .instantiate_glue(
                decl,
                targs,
                home.map(|h| h.to_string()),
                &caps,
                &extra_caps,
                &free_caps,
                &glue_frees,
                home_pool,
            )
            .map_err(|o| o.within(format!("the drop glue of `{ty}`"), span))?;
        let (_, unw) = self.call_fallible(MirTy::Unit, Callee::Fn(sym), call_args);
        self.check_unw(unw)
    }

    /// The refusal of a glue capability of `want` for a `ty` value destroyed at `span`, which
    /// none here serves (`serves` the region it must), where one of `want` may serve another:
    /// its parts destroyed one by one, each naming its own, build.
    fn no_glue_cap(
        &self,
        want: &EffectKey,
        ty: &Ty,
        serves: Option<String>,
        span: Span,
    ) -> Outside {
        let mut what = format!("no `{want}` capability for drop of `{ty}`");
        if let Some(r) = serves
            && let Some(other) = self.lookup_cap_by_effect(want)
            && let Some(o) = other.id.region()
            && o != r
        {
            _ = write!(
                what,
                ": the one here serves `{o}`, not `{r}`; destroy the value's parts one by one, \
                 naming the capability each needs (`destroy[c] x`)"
            );
        }
        outside(what, span)
    }

    /// The capability glue parameter of effect `eff` serving `region` takes here, as
    /// `lookup_glue_cap` resolves one naming a region.
    fn lookup_served_cap(&self, eff: &EffectKey, region: &str) -> Option<(CapId, Operand)> {
        if *eff == EffectKey::Root(RootEffect::Free) {
            return self.lookup_glue_free(region);
        }
        (self.cap_scopes.iter().rev().flat_map(|s| s.iter().rev()))
            .find(|(_, b)| *b.id.effect() == *eff && b.id.region().as_deref() == Some(region))
            .map(|(_, b)| (b.id.clone(), b.reached().ptr.clone()))
    }

    /// What `collect_drop_effects` gives for `ty`, those naming a region first: a capability
    /// bound later is the innermost a lookup naming none finds in the glue.
    fn drop_cap_keys(&self, ty: &Ty, own: bool) -> Vec<(EffectKey, Option<String>)> {
        let mut keys = Vec::new();
        self.collect_drop_effects(ty, own, &mut keys, &mut HashSet::new());
        keys.sort_by_key(|(_, r)| r.is_none());
        keys
    }

    /// The capability a glue key of `collect_drop_effects` takes at this destroy site: an
    /// explicit `destroy[caps]` one of its effect serving its region wins, then the one in
    /// scope serving its region, then the innermost of its effect (with which a glue naming a
    /// region refuses, `no_glue_cap`).
    fn site_drop_cap(
        &self,
        (eff, served): &(EffectKey, Option<String>),
        explicit_caps: Option<&[(CapId, Operand)]>,
    ) -> Option<(CapId, Operand)> {
        let explicit = (explicit_caps.into_iter().flatten()).find(|(c, _)| {
            c.effect().is_one_of(self.cx.idx, eff)
                && (served.as_deref()).is_none_or(|r| c.region().as_deref() == Some(r))
        });
        match explicit {
            Some(found) => Some(found.clone()),
            None => (served.as_deref())
                .and_then(|r| self.lookup_served_cap(eff, r))
                .or_else(|| self.lookup_cap_by_effect(eff).map(|b| (b.id, b.ptr))),
        }
    }

    /// The effects whose capabilities the glue of `ty` performs, in first-use order, each with
    /// the region the `drop` block's capability serves when it names one (`glue_region`): with
    /// `own`, a struct's `drop` block's, then what its fields' glue performs. One value's glue
    /// can need two of an effect serving different regions (decision 7297).
    fn collect_drop_effects(
        &self,
        ty: &Ty,
        own: bool,
        out: &mut Vec<(EffectKey, Option<String>)>,
        seen: &mut HashSet<Ty>,
    ) {
        match ty {
            Ty::Boxed(_, inner) | Ty::Mutex(inner) | Ty::Rc(_, _, inner) | Ty::Array(_, inner) => {
                self.collect_drop_effects(inner, true, out, seen)
            }
            // Releasing a tracked owner or pool runs its stored values' glue where it is
            // destroyed (`emit_destroy_tracked`), so their capabilities are needed there.
            Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) => {
                for t in ts {
                    self.collect_drop_effects(t, true, out, seen);
                }
            }
            Ty::Named(n, h, args) => {
                if !seen.insert(ty.clone()) {
                    return;
                }
                if own
                    && let Some(s) = self.cx.idx.struct_decl(n)
                    && let Some(d) = &s.drop
                {
                    let sub = subst_for(&s.tparams, args);
                    for cp in &d.caps {
                        let key = (
                            EffectKey::param(self.cx.idx, cp, &sub),
                            self.glue_region(cp, h.as_deref()),
                        );
                        if !out.contains(&key) {
                            out.push(key);
                        }
                    }
                }
                for t in (self.cx.idx.fields_homed(n, h.as_deref(), args))
                    .into_iter()
                    .flatten()
                {
                    self.collect_drop_effects(&t, true, out, seen);
                }
            }
            inert_ty!() | Ty::Owner(RegionClass::Arena, ..) | Ty::Dyn(..) => {}
        }
    }

    /// The `Free` capability, with its operand here, of each region the glue of a `ty` value
    /// frees in. A `drop` block adds none: a destroy there frees in a region whose `Free` the
    /// block declares (R-DropRow), or in `home` through what it moves out of `self`'s fields.
    fn collect_ty_frees(&self, ty: &Ty, frees: &mut Frees, seen: &mut HashSet<(String, Vec<Ty>)>) {
        match ty {
            // A `dyn` box frees its block, and the boxes it captured, in its own region.
            Ty::Dyn(r, ..) => {
                if let Some(f) = self.lookup_reclaim_cap(r) {
                    frees.insert(r.clone(), f);
                }
            }
            // An `Rc`'s last handle frees its cell in its region, as a box does.
            Ty::Boxed(r, inner) | Ty::Rc(_, r, inner) => {
                if let Some(f) = self.lookup_reclaim_cap(r) {
                    frees.insert(r.clone(), f);
                }
                self.collect_ty_frees(&box_payload(r, inner), frees, seen);
            }
            Ty::Mutex(inner) | Ty::Array(_, inner) => self.collect_ty_frees(inner, frees, seen),
            // Releasing a tracked owner or pool runs its stored values' glue where it is
            // destroyed (`emit_destroy_tracked`); their `home` is the owner's own storage.
            Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) => {
                let mut stored = Frees::new();
                for t in ts {
                    self.collect_ty_frees(t, &mut stored, seen);
                }
                stored.remove(crate::syntax::HOME);
                frees.extend(stored);
            }
            Ty::Named(n, h, args) => {
                if !seen.insert((n.to_string(), args.iter().map(Ty::erase_regions).collect())) {
                    return;
                }
                for t in (self.cx.idx.fields_homed(n, h.as_deref(), args))
                    .into_iter()
                    .flatten()
                {
                    self.collect_ty_frees(&t, frees, seen);
                }
            }
            inert_ty!() | Ty::Owner(RegionClass::Arena, ..) => {}
        }
    }

    /// The regions whose `Free` the glue of a `ty` value, and of what it holds, names
    /// (`f: Free[home]`, `home` each value's own).
    fn collect_glue_free_regions(
        &self,
        ty: &Ty,
        out: &mut BTreeSet<String>,
        seen: &mut HashSet<Ty>,
    ) {
        match ty {
            // A box's payload is homed in the box's region unless its type says otherwise.
            Ty::Boxed(r, inner) | Ty::Rc(_, r, inner) => {
                self.collect_glue_free_regions(&box_payload(r, inner), out, seen)
            }
            // The `drop` block reclaims raw slots' values with `destroy_raw` (`Buf`'s elements).
            Ty::Mutex(inner) | Ty::Ptr(_, inner) | Ty::Array(_, inner) => {
                self.collect_glue_free_regions(inner, out, seen)
            }
            Ty::Named(n, h, args) => {
                if !seen.insert(ty.clone()) {
                    return;
                }
                let drop = self.cx.idx.struct_decl(n).and_then(|s| s.drop.as_ref());
                for cp in drop.iter().flat_map(|d| &d.caps) {
                    if EffectKey::param(self.cx.idx, cp, &[]) == EffectKey::Root(RootEffect::Free)
                        && let Some(r) = self.glue_region(cp, h.as_deref())
                    {
                        out.insert(r);
                    }
                }
                for t in (self.cx.idx.fields_homed(n, h.as_deref(), args))
                    .into_iter()
                    .flatten()
                {
                    self.collect_glue_free_regions(&t, out, seen);
                }
            }
            scalar_ty!()
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Mem(_)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Fn(..)
            | Ty::Param(_)
            | Ty::Owner(..)
            | Ty::Dyn(..) => {}
        }
    }

    /// The capabilities the glue of `ty` (stored in region `home`, which its owner frees when
    /// `owned`) runs with here: an explicit `destroy[caps]` capability of an effect wins over
    /// the one in scope.
    fn site_glue_caps(
        &self,
        ty: &Ty,
        (home, owned): (&str, bool),
        explicit_caps: Option<&[(CapId, Operand)]>,
    ) -> Vec<(GlueSlot, CapId)> {
        // A tracked or pool release's `home` is the owner's, freeing nothing per value; an `Rc`
        // cell's region is any `Free`'s, whose boxes in it the payload's glue frees through it.
        // Bound first in the glue (`instantiate_pool_drop`), so an effect's below is innermost.
        let mut res = Vec::new();
        let mut frees = Frees::new();
        self.collect_ty_frees(ty, &mut frees, &mut HashSet::new());
        for (r, (cid, _)) in frees {
            if r != crate::syntax::HOME && (r != home || !owned) {
                res.push((GlueSlot::Free(r), cid));
            }
        }
        for (eff, served) in self.drop_cap_keys(ty, true) {
            let found = self.site_drop_cap(&(eff.clone(), served.clone()), explicit_caps);
            if let Some((cid, _)) = found {
                res.push((GlueSlot::Effect(eff, served), cid));
            } else if eff == EffectKey::Root(RootEffect::Free) {
                let cid = CapId::ArenaFree(home.to_string());
                res.push((GlueSlot::Effect(eff, served), cid));
            }
        }
        res
    }

    /// Packs the caps a tracked release or `Rc` glue call receives for the types `ts`: the
    /// effects of `ts` (explicit caps win), then the free caps. Also returns each slot's role,
    /// as `site_glue_caps` names it.
    fn tracked_caps_pack(
        &mut self,
        ts: &[Ty],
        explicit_caps: Option<&[(CapId, Operand)]>,
    ) -> (Operand, Vec<GlueSlot>) {
        let mut effs: Vec<(EffectKey, Option<String>)> = Vec::new();
        for t in ts {
            for key in self.drop_cap_keys(t, true) {
                if !effs.contains(&key) {
                    effs.push(key);
                }
            }
        }
        let mut frees = Frees::new();
        for t in ts {
            self.collect_ty_frees(t, &mut frees, &mut HashSet::new());
        }
        let mut ops = Vec::new();
        let mut keys = Vec::new();
        for key in effs.iter() {
            let found = self.site_drop_cap(key, explicit_caps);
            ops.push(found.map_or(Operand::NullPtr, |(_, op)| op));
            keys.push(GlueSlot::Effect(key.0.clone(), key.1.clone()));
        }
        for (r, (_, op)) in frees {
            if r != crate::syntax::HOME {
                keys.push(GlueSlot::Free(r));
                ops.push(op);
            }
        }
        (self.caps_pack(ops), keys)
    }

    /// The address of a capability pack (`pool_caps.N`) holding `ops` in a fresh local;
    /// null when there are none.
    pub(super) fn caps_pack(&mut self, ops: Vec<Operand>) -> Operand {
        if ops.is_empty() {
            return Operand::NullPtr;
        }
        let pack_sname = self.cx.ensure_pool_caps_layout(ops.len());
        let pack_mty = MirTy::Struct(pack_sname);
        let pack_loc = self.temp_local(pack_mty, Rvalue::Aggregate(ops));
        self.addr_of_place(Place::local(pack_loc, pack_mty))
    }

    /// The glue of `ty` (stored in region `home`) with this site's capabilities, read from a
    /// pack whose slots `keys` names.
    fn site_glue(
        &mut self,
        ty: &Ty,
        home: &str,
        keys: &[GlueSlot],
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<String> {
        // A tracked or pool release names its own region `home`, which the owner frees.
        let owned = home == crate::syntax::HOME || self.owner_frees(home);
        let slots = (self
            .site_glue_caps(ty, (home, owned), explicit_caps)
            .into_iter())
        .map(|(slot, cid)| match keys.iter().position(|k| *k == slot) {
            Some(i) => Ok((cid, i)),
            None => Err(Outside::at(
                format!("no capability pack slot for `{slot:?}` in the glue of `{ty}`"),
                span,
            )),
        })
        .collect::<Res<Vec<_>>>()?;
        (self.cx).instantiate_pool_drop(ty, home, owned, &slots, keys.len(), span)
    }

    /// Releases a tracked arena or pool owner storing `ts`: each registered value's glue is the
    /// one this site instantiates for its type, with the capabilities in scope here. Glue that
    /// may suspend is called from this function (`emit_release_loop`), any other by the runtime.
    fn emit_destroy_tracked(
        &mut self,
        val_local: LocalId,
        owner: Releasing,
        ts: &[Ty],
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<()> {
        let (caps_op, keys) = self.tracked_caps_pack(ts, explicit_caps);
        let mut arms: Vec<(i64, String)> = Vec::new();
        for t in ts {
            if !self.cx.needs_destroy_call(t) {
                continue;
            }
            let kind = self.cx.glue_kind(t);
            if arms.iter().any(|(k, _)| *k == kind) {
                continue;
            }
            let glue = self.site_glue(t, crate::syntax::HOME, &keys, explicit_caps, span)?;
            arms.push((kind, glue));
        }
        let (func, owner_mty) = match owner {
            Releasing::Tracked => (RtFn::TrackedDestroy, MirTy::Arena),
            Releasing::Pool => (RtFn::PoolDestroy, MirTy::Pool),
        };
        let owner_addr = Operand::Addr(Place::local(val_local, owner_mty));
        let steps = |g: &String| {
            self.cx.roles_of(g).has(FnRoles::SUSPENDING_GLUE) && self.cx.may_step_fn(g)
        };
        if arms.iter().any(|(_, g)| steps(g)) {
            return self.emit_release_loop(owner, owner_addr, caps_op, arms);
        }
        let glue = self.cx.build_glue_dispatcher(arms)?;
        self.rt(None, func, vec![owner_addr, caps_op, Operand::FnAddr(glue)]);
        Ok(())
    }

    /// The runtime's release loop (`weir_rt_tracked_destroy`, `weir_rt_pool_destroy`) in this
    /// function, for glue that may suspend: each glue is a direct call, which the frame pass
    /// makes a suspension point of this frame, the cursor living in it (decision 3590).
    fn emit_release_loop(
        &mut self,
        owner: Releasing,
        owner_addr: Operand,
        caps: Operand,
        arms: Vec<(i64, String)>,
    ) -> Res<()> {
        let (take, next, release, cur_ty) = match owner {
            Releasing::Tracked => (
                RtFn::TrackedTake,
                RtFn::TrackedNext,
                RtFn::ArenaDestroy,
                MirTy::Ptr,
            ),
            Releasing::Pool => (
                RtFn::PoolTake,
                RtFn::PoolNext,
                RtFn::PoolRelease,
                MirTy::Int,
            ),
        };
        let cur = self.new_local(cur_ty);
        let cur_place = Place::local(cur, cur_ty);
        self.rt(Some(cur_place.clone()), take, vec![owner_addr.clone()]);
        let kind = self.new_local(MirTy::Int);
        let head = self.new_block();
        let found = self.new_block();
        let missing = self.new_block();
        let done = self.new_block();
        let arm_bbs: Vec<BlockId> = arms.iter().map(|_| self.new_block()).collect();
        self.terminate(Terminator::Goto(head));

        self.cur = Some(head);
        let mut args = vec![
            Operand::Addr(cur_place),
            Operand::Addr(Place::local(kind, MirTy::Int)),
        ];
        if let Releasing::Pool = owner {
            args.insert(0, owner_addr.clone());
        }
        let ptr = self.rt_value(MirTy::Ptr, next, args);
        self.branch(ptr.clone(), found, done);

        self.cur = Some(found);
        self.terminate(Terminator::Switch {
            discr: Operand::local(kind, MirTy::Int),
            targets: (arms.iter().zip(&arm_bbs))
                .map(|((k, _), b)| (*k, *b))
                .collect(),
            otherwise: missing,
        });
        for ((_, glue), bb) in arms.into_iter().zip(arm_bbs) {
            self.cur = Some(bb);
            self.call_glue(glue, vec![ptr.clone(), caps.clone()])?;
            if self.cur.is_some() {
                self.terminate(Terminator::Goto(head));
            }
        }
        self.cur = Some(missing);
        self.terminate(Terminator::Halt(Operand::Str(
            "a tracked value of a type its owner does not list".into(),
        )));

        self.cur = Some(done);
        self.rt(None, release, vec![owner_addr]);
        Ok(())
    }

    /// Calls glue instance `glue` (`instantiate_pool_drop`) with `args`, as a fallible call
    /// where it may suspend (`FnRoles::SUSPENDING_GLUE`).
    pub(super) fn call_glue(&mut self, glue: String, args: Vec<Operand>) -> Res<()> {
        let dst = self.new_local(MirTy::Unit);
        if !self.cx.roles_of(&glue).has(FnRoles::SUSPENDING_GLUE) {
            self.push_stmt(MirStmt::Call {
                dst: Place::local(dst, MirTy::Unit),
                callee: Callee::Fn(glue),
                ret: RetShape::Plain,
                args,
            });
            return Ok(());
        }
        let unw = self.new_local(MirTy::Ptr);
        self.push_stmt(MirStmt::Call {
            dst: Place::local(dst, MirTy::Unit),
            callee: Callee::Fn(glue),
            ret: RetShape::Fallible { unw },
            args,
        });
        self.check_unw(unw)
    }

    /// Drops one handle of the `Rc` or `Arc` in `val_local`. The count goes down (an `Arc`'s
    /// atomically, the last decrement acquiring the others); on the last handle the payload's
    /// glue runs once with the caps in scope, then the cell is freed through its region.
    fn emit_destroy_rc(
        &mut self,
        val_local: LocalId,
        (count, reg): (Count, &str),
        payload: &Ty,
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<()> {
        let payload_ptr = Operand::local(val_local, MirTy::Ptr);
        let dead = self.new_local(MirTy::Bool);
        self.rt(
            Some(Place::local(dead, MirTy::Bool)),
            match count {
                Count::Plain => RtFn::RcDec,
                Count::Atomic => RtFn::ArcDec,
            },
            vec![payload_ptr.clone()],
        );
        let last_bb = self.new_block();
        let done_bb = self.new_block();
        self.branch_hint(
            Operand::local(dead, MirTy::Bool),
            last_bb,
            done_bb,
            BranchHint::ElseCold,
        );
        self.cur = Some(last_bb);
        if self.cx.needs_destroy_call(payload) {
            let (caps_op, keys) =
                self.tracked_caps_pack(std::slice::from_ref(payload), explicit_caps);
            let glue = self.site_glue(payload, reg, &keys, explicit_caps, span)?;
            self.call_glue(glue, vec![payload_ptr, caps_op])?;
        }
        if let Some((fcid, fptr)) = self.lookup_reclaim_cap(reg) {
            let pmty = self.cx.mir_ty(payload, span)?;
            let off = super::storage::rc_payload_offset(self.value_layout(payload, &pmty).1);
            let cell = self.temp(
                MirTy::Ptr,
                Rvalue::PtrAdd(
                    Operand::local(val_local, MirTy::Ptr),
                    Operand::Int(-(off as i64)),
                ),
            );
            let (size, _) = self.rc_cell_layout(payload, &pmty);
            let size = Operand::Fixed(IntTy::Usize, size as i128);
            self.emit_free_cap(&fcid, fptr, (cell, size), span)?;
        }
        self.terminate(Terminator::Goto(done_bb));
        self.cur = Some(done_bb);
        Ok(())
    }

    /// Element `i` of type `elem` of the array at address `base`, as a place.
    pub(super) fn array_elem(&mut self, elem: MirTy, base: Operand, i: Operand) -> Place {
        let rv = Rvalue::PtrIndex {
            ty: elem,
            ptr: base,
            index: i,
            inbounds: true,
        };
        Place::deref(self.temp_local(MirTy::Ptr, rv), elem)
    }

    /// Runs `body` with each index `0..n`, in order, as a `usize` operand: a MIR loop, so a
    /// body that suspends keeps its counter in the frame.
    pub(super) fn array_loop(
        &mut self,
        n: u64,
        mut body: impl FnMut(&mut Self, Operand) -> Res<()>,
    ) -> Res<()> {
        if n == 0 {
            return Ok(());
        }
        let i = Place::local(self.new_local(USIZE), USIZE);
        self.assign(i.clone(), Rvalue::Use(usize_op(0)));
        let head = self.new_block();
        let step = self.new_block();
        let done = self.new_block();
        self.terminate(Terminator::Goto(head));
        self.cur = Some(head);
        let iv = Operand::Place(i.clone());
        let more = self.temp(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Lt, iv.clone(), usize_op(n)),
        );
        self.branch(more, step, done);
        self.cur = Some(step);
        body(self, iv.clone())?;
        if self.cur.is_some() {
            // `i < n <= BYTES_MAX` here, so the step cannot wrap.
            self.assign(i, Rvalue::Proved(OverflowOp::Add, iv, usize_op(1)));
            self.terminate(Terminator::Goto(head));
        }
        self.cur = Some(done);
        Ok(())
    }

    /// `destroy` of the `Array[n] T` in `val_local`: each element's destruction, element 0
    /// first (R-Array), when destroying a `T` runs anything.
    pub(super) fn emit_destroy_array(
        &mut self,
        val_local: LocalId,
        (n, elem_ty): (u64, &Ty),
        explicit_caps: Option<&[(CapId, Operand)]>,
        span: Span,
    ) -> Res<()> {
        if !self.destroy_runs(elem_ty, explicit_caps) {
            return Ok(());
        }
        let elem = self.cx.mir_ty(elem_ty, span)?;
        let arr = MirTy::Struct(self.cx.layouts.array(elem, n));
        let base = self.addr_of_place(Place::local(val_local, arr));
        self.array_loop(n, |me, i| {
            let at = me.array_elem(elem, base.clone(), i);
            let v = me.temp_local(elem, Rvalue::Use(Operand::Place(at)));
            me.emit_destroy_value(v, elem_ty, explicit_caps, span)
        })
    }
}
