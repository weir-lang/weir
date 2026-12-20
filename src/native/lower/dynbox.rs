//! First-class closures (R-Dyn). A `dyn` box is one block from its region's `Alloc`: the
//! literal's number, then its captures by value. A call goes through a dispatcher per type
//! signature and capability tuple, which switches on the number and calls that literal's
//! instance for the tuple directly: the program is closed, so each literal is instantiated per
//! tuple some call supplies (a fixpoint, `build_dyn`), and the frame pass sizes a suspending
//! call's frame as for any callee, taking it from the supplied `Alloc` where dispatch recurses
//! (R-FrameAlloc). A destroy goes through a release per `Free` capability, which destroys the
//! boxes the block captured and frees it.

use super::*;

/// Whether a callee of type `ty` is a `dyn` box or a borrow of one.
pub(super) fn is_dyn(ty: &Ty) -> bool {
    match ty {
        Ty::Dyn(..) => true,
        Ty::Borrow(_, t, _) => matches!(**t, Ty::Dyn(..)),
        _ => false,
    }
}

/// What a call's dispatcher and a literal agree on: each capability parameter's effect, the
/// number of region positions of the parameters and result (`dyn_regions`), the parameters' and
/// the result's machine types.
pub(super) type DynKey = (Vec<String>, usize, Vec<MirTy>, MirTy);

/// Each region position of `dyn` signature `fty`'s parameters and result, in order: as many
/// wherever the type is written. A call passes, per position, its pool of that region (a `Gen`
/// handle's), else a null word, after the capabilities: a block holds only the interpreter's
/// captures, so a literal's body reaches its maker's pools only so (decision 7310).
pub(super) fn dyn_regions(fty: &FnTy) -> Vec<String> {
    let mut regs = Vec::new();
    for t in fty.params.iter().chain([&fty.ret]) {
        t.regions(&mut regs);
    }
    regs
}

/// What a call supplies a `dyn` box: its capability tuple, and those of the capabilities a
/// `shield` lies between the `with` of and the call (by index, `FnBuilder::cap_arg_shielded`).
pub(super) type DynCaps = (Vec<CapId>, Vec<usize>);

/// The `dyn` part of `LowerCtx`: literals, dispatchers and instances.
#[derive(Default)]
pub(super) struct DynTables<'p> {
    pub(super) lits: Vec<DynLit<'p>>,
    /// Call dispatchers: signature, capabilities, symbol.
    calls: Vec<(DynKey, DynCaps, String)>,
    call_syms: HashMap<(DynKey, DynCaps), String>,
    pub(super) insts: HashMap<(usize, DynCaps), String>,
    /// Release functions by `Free` capability.
    drops: Vec<(CapId, String)>,
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The dispatcher of calls of signature `key` supplied capabilities `caps`.
    pub(super) fn dyn_dispatcher(&mut self, key: DynKey, caps: DynCaps) -> Res<String> {
        let k = (key, caps);
        if let Some(s) = self.dyn_tables.call_syms.get(&k) {
            return Ok(s.clone());
        }
        let sym = self.fresh_sym("dyn.call");
        self.dyn_frame_src(&sym, &k.0.0, &k.1.0)?;
        self.dyn_tables.call_syms.insert(k.clone(), sym.clone());
        self.dyn_tables.calls.push((k.0, k.1, sym.clone()));
        Ok(sym)
    }

    /// A dispatcher or literal instance `sym` (arguments: the block, then `caps`) called in a
    /// recursion takes each frame from the `Alloc` it is supplied (R-FrameAlloc).
    pub(super) fn dyn_frame_src(
        &mut self,
        sym: &str,
        effects: &[String],
        caps: &[CapId],
    ) -> Res<()> {
        let alloc = effects.iter().position(|e| {
            let name = e.split(' ').next().unwrap_or_default();
            self.idx.role(name) == Role::Alloc
        });
        if let Some(i) = alloc {
            let src = self.frame_src_of(&caps[i], 1 + i, Vec::new())?;
            self.frame_srcs.insert(sym.to_string(), src);
        }
        Ok(())
    }

    /// The release of `dyn` boxes whose region `Free` is `fcid`.
    fn dyn_release(&mut self, fcid: &CapId) -> String {
        if let Some((_, s)) = self.dyn_tables.drops.iter().find(|(c, _)| c == fcid) {
            return s.clone();
        }
        let sym = self.fresh_sym("dyn.drop");
        self.dyn_tables.drops.push((fcid.clone(), sym.clone()));
        sym
    }

    /// Instantiates every literal for every tuple its signature's calls supply, until no
    /// instance adds a literal or a call, then builds the dispatchers and releases.
    pub(super) fn build_dyn(&mut self) -> Res<()> {
        loop {
            let mut todo = Vec::new();
            for (key, caps, _) in &self.dyn_tables.calls {
                for (l, lit) in self.dyn_tables.lits.iter().enumerate() {
                    let k = (l, caps.clone());
                    if lit.key == *key && !self.dyn_tables.insts.contains_key(&k) {
                        todo.push(k);
                    }
                }
            }
            if todo.is_empty() {
                break;
            }
            for (l, caps) in todo {
                self.build_dyn_inst(l, &caps)?;
            }
        }
        for c in 0..self.dyn_tables.calls.len() {
            self.build_dyn_dispatcher(c)?;
        }
        // A release may destroy a box of any literal, of any signature.
        for d in 0..self.dyn_tables.drops.len() {
            self.build_dyn_release(d)?;
        }
        Ok(())
    }

    /// Dispatcher `c`: the block, the capabilities, the pools, then the parameters; it calls
    /// the instance of the literal whose number the block holds.
    fn build_dyn_dispatcher(&mut self, c: usize) -> Res<()> {
        let (key, caps, sym) = self.dyn_tables.calls[c].clone();
        let arms: Vec<(i64, String)> = (self.dyn_tables.lits.iter().enumerate())
            .filter(|(_, lit)| lit.key == key)
            .map(|(l, _)| (l as i64, self.dyn_tables.insts[&(l, caps.clone())].clone()))
            .collect();
        let (ncaps, npools, params, ret) = key;
        let first = self.dyn_tables.lits.first().map(|l| l.env);
        let mut fb = FnBuilder::new(self, sym, ret, FnShape::Fallible);
        let block = fb.add_param(MirTy::Ptr);
        let mut args = vec![Operand::local(block, MirTy::Ptr)];
        for _ in 0..ncaps.len() + npools {
            let lid = fb.add_param(MirTy::Ptr);
            args.push(Operand::local(lid, MirTy::Ptr));
        }
        for t in &params {
            let lid = fb.add_param(*t);
            args.push(Operand::local(lid, *t));
        }
        let res = fb.new_local(ret);
        let join = fb.new_block();
        fb.dyn_switch(block, first, &arms, |fb, func| {
            let unw = fb.new_local(MirTy::Ptr);
            fb.push_stmt(MirStmt::Call {
                dst: Place::local(res, ret),
                callee: Callee::Fn(func.clone()),
                ret: RetShape::Fallible { unw },
                args: args.clone(),
            });
            fb.check_unw(unw)?;
            fb.terminate(Terminator::Goto(join));
            Ok(())
        })?;
        fb.cur = Some(join);
        fb.emit_return_ok(Operand::local(res, ret));
        let f = fb.finish();
        self.push_fn(f);
        Ok(())
    }

    /// Release `d`: destroys the boxes the block captured (through this release: they share
    /// its region), then frees the block through the `Free` it is handed.
    fn build_dyn_release(&mut self, d: usize) -> Res<()> {
        let (fcid, sym) = self.dyn_tables.drops[d].clone();
        let lits = self.dyn_tables.lits.clone();
        let mut fb = FnBuilder::new(self, sym.clone(), MirTy::Unit, FnShape::Plain);
        let block = fb.add_param(MirTy::Ptr);
        let free = fb.add_param(MirTy::Ptr);
        let free_op = Operand::local(free, MirTy::Ptr);
        let arms: Vec<(i64, usize)> = (0..lits.len()).map(|l| (l as i64, l)).collect();
        let join = fb.new_block();
        let first = lits.first().map(|l| l.env);
        fb.dyn_switch(block, first, &arms, |fb, &l| {
            let (lit, env) = (&lits[l], lits[l].env);
            for (i, (_, _, boxed)) in lit.caps.iter().enumerate() {
                if !boxed {
                    continue;
                }
                let child = fb.temp_local(
                    MirTy::Ptr,
                    Rvalue::Use(Operand::Place(fb.struct_ptr_field(block, env, i + 1))),
                );
                let done = fb.new_local(MirTy::Unit);
                fb.push_stmt(MirStmt::Call {
                    dst: Place::local(done, MirTy::Unit),
                    callee: Callee::Fn(sym.clone()),
                    ret: RetShape::Plain,
                    args: vec![Operand::local(child, MirTy::Ptr), free_op.clone()],
                });
            }
            let ptr = Operand::local(block, MirTy::Ptr);
            let (size, _) = fb.cx.layouts.type_layout(MirTy::Struct(env));
            let size = Operand::Fixed(IntTy::Usize, size as i128);
            fb.emit_free_cap(&fcid, free_op.clone(), (ptr, size), lit.span)?;
            fb.terminate(Terminator::Goto(join));
            Ok(())
        })?;
        fb.cur = Some(join);
        fb.emit_return_ok(Operand::Unit);
        let f = fb.finish();
        self.push_fn(f);
        Ok(())
    }
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// The layout of block struct `env` holding captures of types `held`, which must be the
    /// interpreter's (`Index::dyn_layout`): the layout `alloc` is handed is the bytes written.
    fn dyn_env_layout(&self, env: LayoutId, held: &[Ty]) -> (usize, usize) {
        let l = self.cx.layouts.type_layout(MirTy::Struct(env));
        assert_eq!(
            self.cx.idx.dyn_layout(held),
            l,
            "the interpreter's layout of a `dyn` block holding {held:?} is not native code's"
        );
        l
    }

    /// Switches on the literal number in `block` (read through layout `first`: every block
    /// starts with it), running `arm` per `(number, what)`; no other number exists.
    fn dyn_switch<T>(
        &mut self,
        block: LocalId,
        first: Option<LayoutId>,
        arms: &[(i64, T)],
        mut arm: impl FnMut(&mut Self, &T) -> Res<()>,
    ) -> Res<()> {
        let Some(first) = first else {
            self.emit_unreachable();
            return Ok(());
        };
        let lit = self.temp(
            MirTy::Int,
            Rvalue::Use(Operand::Place(self.struct_ptr_field(block, first, 0))),
        );
        let bbs: Vec<BlockId> = arms.iter().map(|_| self.new_block()).collect();
        let unreach = self.new_block();
        self.terminate(Terminator::Switch {
            discr: lit,
            targets: arms
                .iter()
                .map(|(n, _)| *n)
                .zip(bbs.iter().copied())
                .collect(),
            otherwise: unreach,
        });
        self.cur = Some(unreach);
        self.emit_unreachable();
        for ((_, what), bb) in arms.iter().zip(bbs) {
            self.cur = Some(bb);
            arm(self, what)?;
        }
        Ok(())
    }

    /// The dispatch key of a `dyn` signature as written here, with `regions` region positions.
    pub(super) fn dyn_key(
        &mut self,
        caps: &[crate::syntax::CapParam],
        regions: usize,
        params: &[Ty],
        ret: &Ty,
        span: Span,
    ) -> Res<DynKey> {
        let effects = (caps.iter())
            .map(|c| {
                let mut s = c.effect.clone();
                for (t, _) in &c.effect_args {
                    s.push_str(&format!(" {}", self.subst_ty(t).erase_regions()));
                }
                s
            })
            .collect();
        let mut ps = Vec::with_capacity(params.len());
        for p in params {
            let t = self.subst_ty(p);
            ps.push(self.cx.mir_ty(&t, span)?);
        }
        let r = self.subst_ty(ret);
        Ok((effects, regions, ps, self.cx.mir_ty(&r, span)?))
    }

    /// `dyn[c] [mut] |…| { … }`: allocates the block (as `new[c]` does: its layout is handed to
    /// `c`'s `alloc`) and fills in the literal's number and its captures (copies, and the boxes
    /// it takes over).
    pub(super) fn lower_dyn(
        &mut self,
        cap: &CapArg,
        mutability: Mutability,
        holds: crate::syntax::DynHolds,
        closure: &'p Expr,
        span: Span,
    ) -> ExprRes {
        let ExprKind::Closure {
            rparams,
            caps: clos_caps,
            params,
            ret,
            body,
            ..
        } = &closure.kind
        else {
            return Err("`dyn[c]` boxes a closure literal".to_string().into());
        };
        let (cid, cptr) = self.resolve_cap_arg(cap)?;
        let reg = cid.region().unwrap_or_else(|| HEAP_REG.into());
        let fty = FnTy {
            rparams: Vec::new(),
            caps: clos_caps.clone(),
            params: params.iter().map(|p| self.subst_ty(&p.ty)).collect(),
            ret: self.subst_ty(ret),
            limit: None,
            portable: false,
        };
        // A position of a region the maker holds a pool of, or of one the literal binds per call
        // (`for<s: region>`), whose pool the call passes there (decision 15356).
        let regions = dyn_regions(&fty);
        let pools = (regions.iter())
            .map(|r| (self.pool_places.contains_key(r) || rparams.contains(r)).then(|| r.clone()))
            .collect();
        let (param_tys, ret_ty) = (fty.params.clone(), fty.ret.clone());
        let ty = Ty::Dyn(reg.clone(), mutability, holds, Box::new(fty));
        let pts: Vec<Ty> = params.iter().map(|p| p.ty.clone()).collect();
        let key = self.dyn_key(clos_caps, regions.len(), &pts, ret, span)?;
        let l = self.cx.dyn_tables.lits.len();
        let env_name = self.cx.fresh_sym("dyn_env");
        let mut fields = vec![MirTy::Int];
        let mut ops = vec![Operand::Int(l as i64)];
        let mut caps = Vec::new();
        let mut held = Vec::new();
        let mut owned = Vec::new();
        for n in crate::check::dyn_capture_names(clos_caps, params, body) {
            let Some(vb) = self.lookup_var(n).cloned() else {
                continue;
            };
            let t = self.subst_ty(&vb.ty);
            let mty = self.cx.mir_ty(&t, span)?;
            let op = Operand::Place(self.var_place(&vb)?);
            let boxed = matches!(t, Ty::Dyn(..));
            if boxed {
                let lid = self.temp_local(MirTy::Ptr, Rvalue::Use(op.clone()));
                owned.push((lid, held.len()));
            }
            ops.push(op);
            fields.push(mty);
            caps.push((n.to_string(), vb, boxed));
            held.push(t);
        }
        let env = self.cx.layouts.add_struct(env_name, fields);
        let mty = MirTy::Struct(env);
        let layout = self.dyn_env_layout(env, &held);
        let val = self.temp_local(mty, Rvalue::Aggregate(ops));
        // The captured boxes are the new box's: an aborting allocation destroys them, in
        // capture order (guards run innermost first), as the interpreter's drops its fields.
        let boxes: Vec<(LocalId, &Ty)> = (owned.iter().rev())
            .map(|&(lid, i)| (lid, &held[i]))
            .collect();
        let Some(block) = self.emit_alloc_of(&cid, &cptr, layout, &boxes, span)? else {
            return Ok(Lowered::of(None, ty));
        };
        let ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(block));
        self.assign(
            Place::deref(ptr, mty),
            Rvalue::Use(Operand::local(val, mty)),
        );
        self.cx.dyn_tables.lits.push(DynLit {
            key,
            env,
            caps,
            clos_caps,
            params,
            param_tys,
            ret: ret_ty,
            body,
            span,
            ty_subst: self.ty_subst.clone(),
            refl: self.refl.clone(),
            reg_subst: self.reg_subst.clone(),
            checker_regions: self.checker_regions.clone(),
            pools,
        });
        Ok(Lowered::of(Some(Operand::local(ptr, MirTy::Ptr)), ty))
    }

    /// `destroy` of a `dyn` box in region `reg`: its release for the region's `Free`, which
    /// an arena's needs not (it frees nothing, and the captured boxes share the arena).
    pub(super) fn emit_destroy_dyn(&mut self, val: LocalId, reg: &str, _span: Span) -> Res<()> {
        let Some((fcid, fptr)) = self.lookup_reclaim_cap(reg) else {
            return Ok(());
        };
        if matches!(fcid, CapId::ArenaFree(_)) {
            return Ok(());
        }
        let func = self.cx.dyn_release(&fcid);
        let done = self.new_local(MirTy::Unit);
        self.push_stmt(MirStmt::Call {
            dst: Place::local(done, MirTy::Unit),
            callee: Callee::Fn(func),
            ret: RetShape::Plain,
            args: vec![Operand::local(val, MirTy::Ptr), fptr],
        });
        Ok(())
    }
}
