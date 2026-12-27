//! The walk's spine: the entry points every construct recurses through (`lower_expr`,
//! `lower_expr_full`, `lower_block`, `lower_block_typed`, `lower_place`), the dispatch to the
//! constructs in `walk/`, and the forms it lowers itself: blocks, places, literals, `match`,
//! exits and a function's whole body.

mod arith;
mod array;
mod builtins;
mod bytes;
mod calls;
mod device;
mod raw;
mod reflect;
mod simd;
mod slots;
mod with;

use super::*;
use crate::native::mir::{ConstData, Reloc};
use crate::syntax::FloatTy;
use simd::vector_shape;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// Lowers `body` as this function's whole body, returning `ret` (MIR `ret_mty`): a `return`
    /// jumps to one exit block, and a body that ends normally cleans its scopes and returns.
    pub(super) fn lower_fn_body(&mut self, body: &'p Block, ret: Ty, ret_mty: MirTy) -> Res<()> {
        let ret_dst = self.new_local(ret_mty);
        let ret_bb = self.new_block();
        self.ret_exit = Some(RetTarget {
            dst: ret_dst,
            ty: ret.clone(),
            mty: ret_mty,
            exit_bb: ret_bb,
            reach: false,
            terminal: false,
        });
        let res = self.lower_block(body, Some(&ret))?;
        let ret_reach = self.ret_exit.as_ref().is_some_and(|r| r.reach);
        match res {
            Some(op) => {
                self.leave_scopes(0, Leaving::Exit)?;
                if ret_reach {
                    let dst = Place::local(ret_dst, ret_mty);
                    self.assign(dst, Rvalue::Use(op));
                    self.terminate(Terminator::Goto(ret_bb));
                } else {
                    self.emit_return_ok(op);
                }
            }
            None => self.emit_unreachable(),
        }
        self.cur = Some(ret_bb);
        if ret_reach {
            self.emit_return_ok(Operand::local(ret_dst, ret_mty));
        } else {
            self.emit_unreachable();
        }
        Ok(())
    }

    /// A call of `callee`; `frame`: R-FrameAlloc clause 5 names it, so it takes its callee's
    /// frame chunk (`lower_call_named`).
    pub(super) fn lower_call(
        &mut self,
        (callee, frame): (&str, bool),
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        // A call of a built-in's name is the built-in whatever binder is in scope (syntax.md
        // "Built-ins").
        if let Some(b) = Builtin::from_name(callee) {
            return self.lower_builtin(b, targs, caps, args, expected, span);
        }
        if let Some(vb) = self.lookup_var(callee).cloned() {
            let (res, rty, unw) = self.call_var((callee, frame), vb, caps, args, span)?;
            if let Some(u) = unw {
                self.check_unw(u)?;
            }
            return Ok(Lowered::of(res, rty));
        }
        self.lower_call_named((callee, frame), targs, caps, args, expected, span)
    }

    /// A `return` or `break` to `target`, whose value `val` (`()` when absent) is expected at
    /// `exp_ty` unless that is `!`.
    pub(super) fn lower_exit(
        &mut self,
        target: ExitTargetKey,
        exp_ty: &Ty,
        val: Option<&'p Expr>,
        span: Span,
    ) -> ExprRes {
        let value = match val {
            Some(ve) => {
                let exp = (*exp_ty != Ty::Never).then_some(exp_ty);
                let Lowered {
                    op: Some(op),
                    ty: t,
                    ..
                } = self.lower_expr_full(ve, exp)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                (op, t)
            }
            None => (Operand::Unit, Ty::Unit),
        };
        self.emit_structured_exit(target, Some(value), span)?;
        Ok(Lowered::of(None, Ty::Never))
    }

    /// `let x: T = uninit;` (R-Init): the local is allocated with no value; its fields are
    /// initialised one by one before it is used. It starts zeroed, as a moved-out place is, so
    /// the first store into an owner field releases nothing (decision 704: there is no old value).
    fn lower_uninit_let(&mut self, name: &str, ty: &Ty, init: &Expr) -> Res<()> {
        let var_ty = self.subst_ty(ty);
        let mty = self.cx.mir_ty(&var_ty, init.span)?;
        let lid = self.new_local(mty);
        self.assign(Place::local(lid, mty), Rvalue::ZeroInit(mty));
        let rid = matches!(var_ty, Ty::Owner(..)).then(|| self.fresh_region(name));
        let parts = self.cx.has_arena_owner(&var_ty);
        self.bind_var(name, lid, var_ty, rid, None);
        if parts && let Some((_, vb)) = self.scopes.last_mut().and_then(|s| s.last_mut()) {
            vb.drops = true;
        }
        Ok(())
    }

    pub(super) fn lower_block(
        &mut self,
        b: &'p Block,
        expected: Option<&Ty>,
    ) -> Res<Option<Operand>> {
        Ok(self.lower_block_typed(b, expected)?.op)
    }

    /// Lowers block `b` where nothing takes its value (a loop's body), which is dropped;
    /// `None` when the block's end is not reached.
    fn lower_block_dropped(&mut self, b: &'p Block) -> Res<Option<()>> {
        let Lowered { op, ty, .. } = self.lower_block_typed(b, None)?;
        op.map(|op| self.drop_value(&op, &ty)).transpose()
    }

    pub(super) fn lower_expr(
        &mut self,
        e: &'p Expr,
        expected: Option<&Ty>,
    ) -> Res<Option<Operand>> {
        Ok(self.lower_expr_full(e, expected)?.op)
    }

    /// An unsuffixed literal `e` = `n`: at the fixed width the checker gave it (R-IntLit,
    /// decision 392), else an `Int`.
    fn unsuffixed(&self, e: &Expr, n: u64) -> ExprRes {
        match self.cx.idx.literal(e) {
            Some(it) => Ok(Lowered::of(
                Some(Operand::Fixed(it, it.wrap(n as i128))),
                Ty::Fixed(it),
            )),
            None => Ok(Lowered::of(Some(Operand::Int(n as i64)), Ty::Int)),
        }
    }

    /// Variable `x` as a value: one holding an arena moves out of its place, which is zeroed and
    /// so releases nothing where its scope ends. One some later operand may write (`copied`) is
    /// read here, in evaluation order: `x +% f()` with closure `f` writing `x` adds the old `x`
    /// (decision 578). The others stay places, read where they are consumed, which saves a copy
    /// at -O0.
    pub(super) fn lower_var(&mut self, x: &str, copied: bool, span: Span) -> ExprRes {
        let vb = self
            .lookup_var(x)
            .ok_or_else(|| Outside::at(format!("unknown variable `{x}`"), span))?
            .clone();
        let ty = self.var_ty(&vb);
        let place = self.var_place(&vb)?;
        let mty = place.ty;
        let owner = self.cx.has_arena_owner(&ty);
        let op = if owner || copied {
            let tmp = self.temp_local(mty, Rvalue::Use(Operand::Place(place.clone())));
            if owner && !self.cx.is_bitcopy_type(&ty) {
                self.assign(place, Rvalue::ZeroInit(mty));
            }
            Operand::local(tmp, mty)
        } else {
            Operand::Place(place)
        };
        Ok(Lowered {
            op: Some(op),
            ty,
            region_id: vb.region_id,
            closure: vb.closure,
        })
    }

    pub(super) fn lower_expr_full(&mut self, e: &'p Expr, expected: Option<&Ty>) -> ExprRes {
        if self.cur.is_none() {
            return Ok(Lowered::of(None, Ty::Never));
        }
        // Code an expression's parts leave behind, such as its call after its arguments, is
        // its own; an elaborated expression with no span takes its context's. Its operands'
        // checks are their own too, never an entailed site's (`elided`).
        let outer = self.at;
        if e.span != Span::default() {
            self.at = e.span;
        }
        let elided = std::mem::take(&mut self.elided);
        let lowered = self.lower_expr_here(e, expected);
        self.at = outer;
        self.elided = elided;
        lowered
    }

    fn lower_expr_here(&mut self, e: &'p Expr, expected: Option<&Ty>) -> ExprRes {
        let span = e.span;
        match &e.kind {
            ExprKind::Unit => Ok(Lowered::of(Some(Operand::Unit), Ty::Unit)),
            ExprKind::Int(n) => self.unsuffixed(e, *n as u64),
            ExprKind::IntLit(n, Some(it)) => Ok(Lowered::of(
                Some(Operand::Fixed(*it, it.wrap(*n as i128))),
                Ty::Fixed(*it),
            )),
            ExprKind::IntLit(n, None) => self.unsuffixed(e, *n),
            ExprKind::FloatLit(digits, suffix) => {
                let ft = suffix.unwrap_or_else(|| self.cx.idx.float_literal(e));
                let bits = (ft.lit_bits(digits))
                    .ok_or_else(|| outside(format_args!("`{digits}` past `{ft}`"), span))?;
                Ok(Lowered::of(Some(Operand::Float(ft, bits)), Ty::Float(ft)))
            }
            ExprKind::Bool(b) => Ok(Lowered::of(Some(Operand::Bool(*b)), Ty::Bool)),
            ExprKind::Char(c) => Ok(Lowered::of(Some(char_operand(*c)), Ty::Char)),
            ExprKind::Str(s) => Ok(Lowered::of(Some(Operand::Str(s.clone())), Ty::Str)),
            ExprKind::ByteStr(b) => {
                let len = Operand::Fixed(IntTy::Usize, b.len() as i128);
                Ok(self.shared_view(Operand::Bytes(b.clone()), len))
            }
            ExprKind::Const(_, Some(v)) => {
                let op = self.frozen_value(&v.ty, &v.value, span)?;
                Ok(Lowered::of(Some(op), v.ty.clone()))
            }
            ExprKind::Const(c, None) => Err(Outside::at(format!("`{c}` has no value"), span)),
            ExprKind::Var(x) => {
                if let Some((en, v)) = self.cx.idx.variant(x) {
                    return self.lower_variant_lit(en, v, &[], &[], expected);
                }
                self.lower_var(x, self.cx.copied.contains(&e.id), span)
            }
            ExprKind::Discard(x) | ExprKind::Forget(x) => {
                if let Some(vb) = self.lookup_var(x).cloned() {
                    let place = self.var_place(&vb)?;
                    let mty = place.ty;
                    if self.cx.has_arena_owner(&vb.ty) {
                        self.assign(place, Rvalue::ZeroInit(mty));
                    }
                }
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            ExprKind::Destroy { caps, var } => {
                let vb = self
                    .lookup_var(var)
                    .ok_or_else(|| Outside::at(format!("unknown variable `{var}`"), span))?
                    .clone();
                let explicit = match caps {
                    Some(cs) => {
                        Some((cs.iter().map(|c| self.site_cap(c, span))).collect::<Res<Vec<_>>>()?)
                    }
                    None => None,
                };
                let vty = self.var_ty(&vb);
                let local = if vb.by_ref {
                    let mty = self.cx.mir_ty(&vty, span)?;
                    let tmp = self.new_local(mty);
                    let p = self.var_place(&vb)?;
                    self.assign(
                        Place::local(tmp, mty),
                        Rvalue::Use(Operand::Place(p.clone())),
                    );
                    self.assign(p, Rvalue::ZeroInit(mty));
                    tmp
                } else {
                    vb.local
                };
                self.emit_destroy_site(local, &vty, explicit, span)?;
                // Its scope's end releases what the place holds: nothing, now.
                if self.cx.has_arena_owner(&vty) && matches!(vty, Ty::Named(..) | Ty::Array(..)) {
                    let mty = self.locals[local.0 as usize];
                    self.assign(Place::local(local, mty), Rvalue::ZeroInit(mty));
                }
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            // A `Str`, or a byte view's bytes as trace text (decision 4509).
            ExprKind::Event(inner) => {
                let l = self.lower_expr_full(inner, Some(&Ty::Str))?;
                let Some(op) = l.op else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                match &l.ty {
                    Ty::Borrow(..) => {
                        let (ptr, len) = self.view_parts(op);
                        self.rt(None, RtFn::EventBytes, vec![ptr, len]);
                    }
                    _ => self.rt(None, RtFn::Event, vec![op]),
                }
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            ExprKind::Binary(op, a, b) => {
                let arith_exp = expected
                    .map(|t| self.subst_ty(t))
                    .filter(|t| matches!(t, Ty::Int | Ty::Fixed(_) | Ty::Simd(..)))
                    .filter(|_| matches!(op, BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul));
                let a_hint = arith_exp;
                let Lowered {
                    op: Some(va),
                    ty: ta,
                    ..
                } = self.lower_expr_full(a, a_hint.as_ref())?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let b_hint = if matches!(ta, Ty::Int | Ty::Fixed(_) | Ty::Simd(..)) {
                    Some(ta.clone())
                } else {
                    a_hint
                };
                let Lowered {
                    op: Some(vb),
                    ty: tb,
                    ..
                } = self.lower_expr_full(b, b_hint.as_ref())?
                else {
                    return Ok(Lowered::of(None, ta));
                };
                let (va, vb, op_ty) = match (&ta, &tb) {
                    (Ty::Fixed(it), Ty::Int) => (va, coerce_int_op(*it, vb), Ty::Fixed(*it)),
                    (Ty::Int, Ty::Fixed(it)) => (coerce_int_op(*it, va), vb, Ty::Fixed(*it)),
                    _ => (va, vb, ta),
                };
                let (ty, mty) = match op {
                    BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul => {
                        let m = self.cx.mir_ty(&op_ty, span)?;
                        (op_ty, m)
                    }
                    BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq => {
                        (Ty::Bool, MirTy::Bool)
                    }
                };
                let dst = self.temp_local(mty, Rvalue::Binary(*op, va, vb));
                Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
            }
            ExprKind::ArrayLit(elems) => self.lower_array_lit(elems, expected, span),
            ExprKind::StructLit(sname, targs, fields) => {
                let inst_args: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
                let sdecl = self
                    .cx
                    .idx
                    .struct_decl(sname)
                    .ok_or_else(|| format!("unknown struct `{sname}`"))?;
                let mname = self.cx.ensure_struct_layout(sdecl, &inst_args)?;
                let Some((ops, home)) =
                    self.eval_struct_fields(sname, &inst_args, fields, None, span)?
                else {
                    return Ok(Lowered::of(
                        None,
                        Ty::Named(sname.as_str().into(), None, inst_args),
                    ));
                };
                let mty = MirTy::Struct(mname);
                let dst = self.temp_local(mty, Rvalue::Aggregate(ops));
                Ok(Lowered::of(
                    Some(Operand::local(dst, mty)),
                    Ty::Named(sname.as_str().into(), home.map(Into::into), inst_args),
                ))
            }
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                let inst_args: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
                let (cid, cptr) = self.resolve_cap_arg(cap)?;
                let reg = cid.region().unwrap_or_else(|| HEAP_REG.into());
                // A literal's type is its declaration's, homed where it is placed.
                let lit_ty = |me: &Self, tname: &str| {
                    let home = me.type_has_home(tname).then(|| reg.as_str().into());
                    Ty::Named(tname.into(), home, inst_args.clone())
                };
                let (val_op, mty, val_ty) = match init {
                    NewInit::Struct(fields) => {
                        let val_ty = lit_ty(self, name);
                        let sdecl = (self.cx.idx.struct_decl(name))
                            .ok_or_else(|| format!("unknown struct `{name}`"))?;
                        let mname = self.cx.ensure_struct_layout(sdecl, &inst_args)?;
                        let Some((ops, _)) =
                            self.eval_struct_fields(name, &inst_args, fields, Some(&reg), span)?
                        else {
                            return Ok(Lowered::of(None, Ty::Boxed(reg, Box::new(val_ty))));
                        };
                        (Rvalue::Aggregate(ops), MirTy::Struct(mname), val_ty)
                    }
                    NewInit::Variant(args) => {
                        let (en, v) = (self.cx.idx.variant(name))
                            .ok_or_else(|| format!("unknown variant `{name}`"))?;
                        let val_ty = lit_ty(self, &en.name);
                        let args = args.as_deref().unwrap_or(&[]);
                        let Lowered { op: Some(op), .. } =
                            self.lower_variant_lit(en, v, targs, args, Some(&val_ty))?
                        else {
                            return Ok(Lowered::of(None, Ty::Boxed(reg, Box::new(val_ty))));
                        };
                        (Rvalue::Use(op), self.cx.mir_ty(&val_ty, span)?, val_ty)
                    }
                    // `new[c] (e)`: the operand's own value, at its own type.
                    NewInit::Value(x) => {
                        let inner = match expected {
                            Some(Ty::Boxed(_, t)) => Some(&**t),
                            _ => None,
                        };
                        let Lowered { op, ty, .. } = self.lower_expr_full(x, inner)?;
                        let Some(op) = op else {
                            return Ok(Lowered::of(None, Ty::Boxed(reg, Box::new(ty))));
                        };
                        (Rvalue::Use(op), self.cx.mir_ty(&ty, span)?, ty)
                    }
                };
                let never = Ty::Boxed(reg.clone(), Box::new(val_ty.clone()));
                let layout = self.value_layout(&val_ty, &mty);
                let val_loc = self.temp_local(mty, val_op);
                let owned = [(val_loc, &val_ty)];
                let Some(block) = self.emit_alloc_of(&cid, &cptr, layout, &owned, span)? else {
                    return Ok(Lowered::of(None, never));
                };
                let box_ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(block));
                let deref_box = Place::deref(box_ptr, mty);
                self.assign(deref_box, Rvalue::Use(Operand::local(val_loc, mty)));
                Ok(Lowered::of(
                    Some(Operand::local(box_ptr, MirTy::Ptr)),
                    Ty::Boxed(reg, Box::new(val_ty)),
                ))
            }
            ExprKind::Field(base, fname) if !base.is_place() => {
                let Lowered {
                    op: Some(bop),
                    ty: bty,
                    ..
                } = self.lower_expr_full(base, None)?
                else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                if is_slice_view(&bty) {
                    let (_, len) = self.view_parts(bop);
                    return Ok(Lowered::of(Some(len), Ty::Fixed(IntTy::Usize)));
                }
                let (sname, home, stargs) = match &bty {
                    Ty::Named(n, h, args) => (n, h, args),
                    other => return Err(format!("cannot project `{fname}` from `{other}`").into()),
                };
                let (mname, idx, fty) = self.field_of(sname, home.as_deref(), stargs, fname)?;
                let bmty = MirTy::Struct(mname);
                let tmp = self.temp_local(bmty, Rvalue::Use(bop));
                let fmty = self.cx.mir_ty(&fty, span)?;
                let fplace = Place {
                    local: tmp,
                    proj: vec![PlaceElem::Field(idx, fmty)],
                    ty: fmty,
                };
                // The rest of the temporary is dropped field by field.
                if let Some(s) = self.cx.idx.struct_decl(sname) {
                    let sub = subst_for(&s.tparams, stargs);
                    for (i, f) in s.fields.iter().enumerate().filter(|(i, _)| *i != idx) {
                        let rty = homed(&f.ty, home.as_deref()).subst_ty(&sub);
                        let rmty = self.cx.layouts[mname].fields()[i];
                        let rest = Place::local(tmp, bmty).project(PlaceElem::Field(i, rmty));
                        self.drop_place(rest, &rty)?;
                    }
                }
                Ok(Lowered::of(Some(Operand::Place(fplace)), fty))
            }
            ExprKind::Field(..) | ExprKind::Deref(..) | ExprKind::ReflectField(..) => {
                let (place, pty) = self.lower_place(e)?;
                let dst = self.temp_local(place.ty, Rvalue::Use(Operand::Place(place.clone())));
                if let Some(f) = self_field(e) {
                    self.note_self_field(f, &pty, true);
                }
                if (matches!(pty, Ty::Owner(RegionClass::Arena, ..))
                    || self.cx.has_arena_owner(&pty))
                    && !self.cx.is_bitcopy_type(&pty)
                {
                    let mty = place.ty;
                    self.assign(place.clone(), Rvalue::ZeroInit(mty));
                }
                Ok(Lowered::of(Some(Operand::local(dst, place.ty)), pty))
            }
            // A constant's address is its read-only global's (W-Const clause 7), a field path's
            // that part of the `const`'s.
            ExprKind::Borrow(_, x) if self.cx.idx.is_static(x) => {
                let (mut x, mut path) = (&**x, Vec::new());
                while let ExprKind::Field(b, f) = &x.kind {
                    path.push(f);
                    x = b;
                }
                let (ty, d) = match &x.kind {
                    ExprKind::Call { targs, .. } if x.is_empty_array() => {
                        let ty = self.empty_array(targs, span)?;
                        let d = self.static_data(&ty, None, span)?;
                        (ty, d)
                    }
                    _ => {
                        let v = (self.cx.idx.constant(x))
                            .ok_or_else(|| Outside::at("a constant without a value", span))?;
                        let d = self.static_data(&v.ty, Some(&v.value), span)?;
                        (v.ty, d)
                    }
                };
                let lent = |t: Ty| Ty::Borrow(Mutability::Shared, Box::new(t), None);
                if path.is_empty() {
                    return Ok(Lowered::of(Some(Operand::Static(d)), lent(ty)));
                }
                let whole = self.cx.mir_ty(&ty, span)?;
                let ptr = self.cx.mir_ty(&lent(ty.clone()), span)?;
                let at = self.temp_local(ptr, Rvalue::Use(Operand::Static(d)));
                let mut part = (Place::deref(at, whole), ty);
                for f in path.into_iter().rev() {
                    part = self.field_place(part.0, part.1, f, span)?;
                }
                let addr = self.addr_of_place(part.0);
                Ok(Lowered::of(Some(addr), lent(part.1)))
            }
            ExprKind::Borrow(mutbl, inner) => {
                let (place, pty) = self.lower_place(inner)?;
                if matches!(pty, Ty::Slice(..)) {
                    // A view is its own borrow, so `&*s` copies the view.
                    return Ok(Lowered::of(
                        Some(Operand::Place(place)),
                        Ty::Borrow(*mutbl, Box::new(pty), None),
                    ));
                }
                let addr = self.addr_of_place(place);
                Ok(Lowered::of(
                    Some(addr),
                    Ty::Borrow(*mutbl, Box::new(pty), None),
                ))
            }
            ExprKind::Assign(lhs, rhs) => {
                // A store through `*[pa] g` checks the handle once the value is evaluated.
                self.gen_checks = Some(Vec::new());
                let placed = self.lower_place(lhs);
                let checks = self.gen_checks.take().unwrap_or_default();
                let (lplace, lty) = placed?;
                let Some(mut rv) = self.lower_expr(rhs, Some(&lty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                if !checks.is_empty() {
                    let val = self.temp_local(lplace.ty, Rvalue::Use(rv));
                    self.emit_gen_checks(checks, Some((val, &lty)))?;
                    rv = Operand::local(val, lplace.ty);
                }
                // The old value is dropped where the new one is stored.
                self.drop_place(lplace.clone(), &lty)?;
                self.assign(lplace.clone(), Rvalue::Use(rv));
                if self.reaches_home_owner(&lty) {
                    self.note_held_owner_fields(&lty, lplace, true);
                }
                if let Some(f) = self_field(lhs) {
                    self.note_self_field(f, &lty, false);
                }
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            ExprKind::If(cond, then_b, else_b) => {
                let Some(cop) = self.lower_expr(cond, Some(&Ty::Bool))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let join_bb = self.new_block();
                self.branch(cop, then_bb, else_bb);
                let owners = self.owners_mark();
                self.cur = Some(then_bb);
                let Lowered {
                    op: top,
                    ty: tty,
                    region_id: trid,
                    ..
                } = self.lower_block_typed(then_b, expected)?;
                let then_end = self.cur;
                self.restore_moved_owners(&owners);

                self.cur = Some(else_bb);
                let Lowered {
                    op: eop,
                    ty: ety,
                    region_id: erid,
                    ..
                } = self.lower_block_typed(else_b, expected)?;
                let else_end = self.cur;
                self.restore_moved_owners(&owners);

                let res_ty = match (&tty, &ety) {
                    (Ty::Never, o) | (o, Ty::Never) => o.clone(),
                    (_, Ty::Fixed(it)) => Ty::Fixed(*it),
                    (a, _) => a.clone(),
                };
                // An owner either branch gives is in the region both give (R-Owner clause 1).
                let region_id = match (then_end, else_end) {
                    (Some(_), Some(_)) => trid.filter(|t| erid.as_ref() == Some(t)),
                    (Some(_), None) => trid,
                    (None, _) => erid,
                };
                let arms = vec![(then_end, top), (else_end, eop)];
                let res = self.join_arms(arms, &res_ty, join_bb, span)?;
                Ok(Lowered {
                    region_id: region_id.filter(|_| res.is_some()),
                    ..Lowered::of(res, res_ty)
                })
            }
            ExprKind::Loop(label, body) => {
                let hdr_bb = self.new_block();
                let exit_bb = self.new_block();
                let init_ty = self.checked_ty(e)?.ok_or_else(|| {
                    outside(
                        "a `loop` whose value is an enclosing clause's abstract answer",
                        span,
                    )
                })?;
                let init_mty = self.cx.mir_ty(&init_ty, span)?;
                let dst = self.new_local(init_mty);
                let scope_depth = self.scopes.len();
                self.loops.push(LoopTarget {
                    label: label.clone(),
                    hdr_bb,
                    exit_bb,
                    dst,
                    ty: init_ty,
                    mty: init_mty,
                    has_break: false,
                    has_continue: false,
                    scope_depth,
                });
                self.terminate(Terminator::Goto(hdr_bb));
                self.cur = Some(hdr_bb);
                let res = self.lower_block_dropped(body)?;
                if res.is_some() && self.cur.is_some() {
                    self.terminate(Terminator::Goto(hdr_bb));
                }
                let lt = self.loops.pop().unwrap();
                if lt.has_break {
                    self.cur = Some(exit_bb);
                    Ok(Lowered::of(Some(Operand::local(lt.dst, lt.mty)), lt.ty))
                } else {
                    self.cur = Some(exit_bb);
                    self.emit_unreachable();
                    Ok(Lowered::of(None, Ty::Never))
                }
            }
            // A counted loop: the bounds once, then a counter the body cannot name, advanced
            // before the body so `continue` re-enters at the header test.
            ExprKind::For {
                label,
                var,
                lo,
                hi,
                inclusive,
                body,
                ..
            } => {
                let Lowered {
                    op: Some(lo_op),
                    ty: lo_ty,
                    ..
                } = self.lower_expr_full(lo, None)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let hint = matches!(lo_ty, Ty::Fixed(_)).then(|| lo_ty.clone());
                let Lowered {
                    op: Some(hi_op),
                    ty: hi_ty,
                    ..
                } = self.lower_expr_full(hi, hint.as_ref())?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let (lo_op, hi_op, ty) = match (&lo_ty, &hi_ty) {
                    (Ty::Int, Ty::Fixed(it)) => (coerce_int_op(*it, lo_op), hi_op, hi_ty),
                    (Ty::Fixed(it), Ty::Int) => (lo_op, coerce_int_op(*it, hi_op), lo_ty),
                    _ => (lo_op, hi_op, lo_ty),
                };
                let mty = self.cx.mir_ty(&ty, span)?;
                let ctr = self.temp_local(mty, Rvalue::Use(lo_op));
                let end = self.temp_local(mty, Rvalue::Use(hi_op));
                let ctr_op = || Operand::local(ctr, mty);
                let end_op = || Operand::local(end, mty);
                // `..=` keeps a flag: the counter never steps past `hi`, which may be the maximum.
                let go = inclusive.then(|| {
                    self.temp_local(MirTy::Bool, Rvalue::Binary(BinOp::Le, ctr_op(), end_op()))
                });
                let hdr_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                let dst = self.new_local(MirTy::Unit);
                let scope_depth = self.scopes.len();
                self.loops.push(LoopTarget {
                    label: label.clone(),
                    hdr_bb,
                    exit_bb,
                    dst,
                    ty: Ty::Unit,
                    mty: MirTy::Unit,
                    has_break: false,
                    has_continue: false,
                    scope_depth,
                });
                self.terminate(Terminator::Goto(hdr_bb));
                self.cur = Some(hdr_bb);
                let cond = match go {
                    Some(g) => Operand::local(g, MirTy::Bool),
                    None => self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Lt, ctr_op(), end_op())),
                };
                self.branch(cond, body_bb, exit_bb);
                self.cur = Some(body_bb);
                self.scopes.push(Vec::new());
                let x = self.temp_local(mty, Rvalue::Use(ctr_op()));
                self.bind_var(var, x, ty.clone(), None, None);
                if let Some(g) = go {
                    let lt = Rvalue::Binary(BinOp::Lt, ctr_op(), end_op());
                    self.assign(Place::local(g, MirTy::Bool), lt);
                }
                let one = match &ty {
                    Ty::Fixed(it) => Operand::Fixed(*it, 1),
                    _ => Operand::Int(1),
                };
                let step = Rvalue::Binary(BinOp::WrapAdd, ctr_op(), one);
                self.assign(Place::local(ctr, mty), step);
                let res = self.lower_block_dropped(body)?;
                let res = self.end_scope(res.map(|_| Operand::Unit))?;
                if res.is_some() && self.cur.is_some() {
                    self.terminate(Terminator::Goto(hdr_bb));
                }
                self.loops.pop();
                self.cur = Some(exit_bb);
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            ExprKind::Return(val) => {
                let exp_ty = (self.ret_exit.as_ref())
                    .map(|r| r.ty.clone())
                    .or_else(|| {
                        (self.with_exit_slots.iter())
                            .find(|s| s.key == ExitTargetKey::Return)
                            .map(|s| s.ty.clone())
                    })
                    .unwrap_or(Ty::Unit);
                self.lower_exit(ExitTargetKey::Return, &exp_ty, val.as_deref(), span)
            }
            ExprKind::Break(label, val) => {
                let loop_idx = self.resolve_loop_idx(label.as_deref(), span)?;
                let exp_ty = self.loop_target_ty(loop_idx);
                let target = ExitTargetKey::Break(loop_idx);
                self.lower_exit(target, &exp_ty, val.as_deref(), span)
            }
            ExprKind::Continue(label) => {
                let loop_idx = self.resolve_loop_idx(label.as_deref(), span)?;
                self.emit_structured_exit(ExitTargetKey::Continue(loop_idx), None, span)?;
                Ok(Lowered::of(None, Ty::Never))
            }
            ExprKind::Block(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b)
            | ExprKind::Activate { body: b, .. } => self.lower_block_typed(b, expected),
            ExprKind::Shield(body) => {
                // Every capability bound here is bound outside the `shield`, directly or as a
                // closure value's capture: its suspensions inside cannot be cancelled.
                let lens: Vec<usize> = self.cap_scopes.iter().map(Vec::len).collect();
                let mut unshielded = Vec::new();
                for (i, scope) in self.cap_scopes.iter_mut().enumerate() {
                    for (j, (_, b)) in scope.iter_mut().enumerate() {
                        if !b.shielded {
                            b.shielded = true;
                            unshielded.push((i, j));
                        }
                    }
                }
                let mut unshielded_captures = Vec::new();
                for (i, scope) in self.scopes.iter_mut().enumerate() {
                    for (j, (_, vb)) in scope.iter_mut().enumerate() {
                        let shields = vb.closure.iter_mut().flat_map(|c| &mut c.shields);
                        for (k, (_, s)) in shields.enumerate() {
                            if !*s {
                                *s = true;
                                unshielded_captures.push((i, j, k));
                            }
                        }
                    }
                }
                self.shields.push(self.scopes.len());
                let lowered = self.lower_block_typed(body, expected)?;
                self.shields.pop();
                self.cap_scopes.truncate(lens.len());
                for (scope, n) in self.cap_scopes.iter_mut().zip(lens) {
                    scope.truncate(n);
                }
                for (i, j) in unshielded {
                    self.cap_scopes[i][j].1.shielded = false;
                }
                for (i, j, k) in unshielded_captures {
                    let c = self.scopes[i][j].1.closure.as_mut();
                    c.expect("a closure binding outlives the `shield`").shields[k].1 = false;
                }
                let closure = lowered.closure.map(|c| self.closure_past_shield(c));
                Ok(Lowered { closure, ..lowered })
            }
            ExprKind::Resume(k, v) => {
                if let Some((_, ty)) = self.in_place.clone().filter(|(c, _)| *c == k.as_str()) {
                    let vop = self.lower_expr(v, Some(&ty))?;
                    return Ok(Lowered::of(vop, ty));
                }
                let Some(cont) = self.resume_cont(k, span)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let vop = self.lower_expr(v, Some(&cont.ty))?;
                let (op, ty) = self.lower_resume(e.id, k, cont, vop, span)?;
                Ok(Lowered::of(op, ty))
            }
            ExprKind::Cancel(k) => {
                let (op, ty) = self.lower_cancel(e, k, span)?;
                Ok(Lowered::of(op, ty))
            }
            ExprKind::OnAbort(inner, guard) => {
                self.guard(UnwindGuard::Written(guard));
                let res = self.lower_expr_full(inner, expected)?;
                self.guards.pop();
                Ok(res)
            }
            ExprKind::Abort(val) => {
                let (self_lid, frame_sname, ans) = match &self.clause_self {
                    Some((lid, frame, _, ans)) => (*lid, *frame, *ans),
                    None => return Err("`abort` outside a clause".to_string().into()),
                };
                let abort_exp = match &ans {
                    Some(MirTy::Fixed(it)) => Some(Ty::Fixed(*it)),
                    _ => None,
                };
                let Some(vop) = self.lower_expr(val, abort_exp.as_ref())? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                if let Some(amty) = &ans {
                    let vop = coerce_to_mir(amty, vop);
                    let ans_place = self.frame_field_place(self_lid, frame_sname, HField::Ans)?;
                    self.assign(ans_place, Rvalue::Use(vop));
                }
                if (self.cx.hframes.get(&frame_sname))
                    .is_some_and(|l| l.index(HField::Raised).is_some())
                {
                    let tag = self.frame_field_place(self_lid, frame_sname, HField::Raised)?;
                    self.assign(tag, Rvalue::Use(Operand::Int(0)));
                }
                let unw_loc = self.temp_local(
                    MirTy::Ptr,
                    Rvalue::Use(Operand::local(self_lid, MirTy::Ptr)),
                );
                self.leave_scopes(0, Leaving::Unwind)?;
                self.emit_return_err(Operand::local(unw_loc, MirTy::Ptr));
                Ok(Lowered::of(None, Ty::Never))
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                let (op, clos_info) =
                    self.lower_closure_lit(e.id, caps, params, ret, body, moves, span)?;
                let fn_ty = Ty::Fn(Box::new(FnTy {
                    rparams: rparams.clone(),
                    caps: caps.clone(),
                    params: params.iter().map(|p| self.subst_ty(&p.ty)).collect(),
                    ret: self.subst_ty(ret),
                    limit: None,
                    portable: true,
                }));
                Ok(Lowered {
                    op: Some(op),
                    ty: fn_ty,
                    region_id: None,
                    closure: Some(clos_info),
                })
            }
            ExprKind::Dyn {
                cap,
                mutability,
                holds,
                closure,
            } => self.lower_dyn(cap, *mutability, *holds, closure, span),
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } if self.cx.idx.entailed(e) => {
                self.lower_entailed(callee, targs, caps, args, expected, span)
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                let site = (callee.as_str(), self.cx.idx.frame_arg(e).is_some());
                self.lower_call(site, targs, caps, args, expected, span)
            }
            ExprKind::Perform { cap, op, args } => {
                let (res, ty) = self.lower_perform(cap, op, args, span)?;
                Ok(Lowered::of(res, ty))
            }
            ExprKind::With {
                cap,
                handler,
                targs,
                caps,
                args,
                body,
                ..
            } => {
                let checked = self.checked_ty(e)?;
                self.lower_with(cap, handler, targs, caps, args, body, span, checked)
            }
            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => self.lower_match(*mode, scrutinee, arms, expected, span),
            ExprKind::Par {
                cap, var, n, body, ..
            } => {
                let Lowered {
                    op: Some(width),
                    ty: width_ty,
                    ..
                } = self.lower_expr_full(n, None)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let (res, ty) = self.lower_par(cap, var, (width, width_ty), body, span)?;
                Ok(Lowered::of(res, ty))
            }
            ExprKind::WithCanon { .. } => self.lower_with_canon(e, expected),
            ExprKind::FieldLoop {
                var, domain, body, ..
            } => self.lower_field_loop(var, domain, body, span),
            ExprKind::Reflect(q) => self.lower_reflect_query(q, span),
            ExprKind::VariantMatch {
                mutability,
                scrutinee,
                variant,
                binder,
                then,
                otherwise,
                ..
            } => {
                let binder = binder.as_ref().map(|(b, _)| b.as_str());
                self.lower_variant_match(
                    *mutability,
                    scrutinee,
                    variant,
                    binder,
                    then,
                    otherwise,
                    expected,
                    span,
                )
            }
            ExprKind::ReflectLit { domain, clause } => {
                self.lower_reflect_lit(domain, clause.as_ref(), span)
            }
            ExprKind::ReflectMatch {
                mutability,
                scrutinee,
                variant,
                binder,
                arm,
                ..
            } => {
                let binder = binder.as_ref().map(|(b, _)| b.as_str());
                self.lower_reflect_match(
                    *mutability,
                    scrutinee,
                    variant,
                    binder,
                    arm,
                    expected,
                    span,
                )
            }
            other => Err(outside(format_args!("{other:?}"), span)),
        }
    }

    /// Joins the branches that end normally (each its end block and value) in a fresh local
    /// `name` of type `ty` read at `join`; `None`, with no current block, when none does.
    pub(super) fn join_arms(
        &mut self,
        arms: Vec<(Option<BlockId>, Option<Operand>)>,
        ty: &Ty,
        join: BlockId,
        span: Span,
    ) -> Res<Option<Operand>> {
        let mty = self.cx.mir_ty(ty, span)?;
        let dst = self.new_local(mty);
        let mut any_live = false;
        for (end, op) in arms {
            if let (Some(bb), Some(op)) = (end, op) {
                any_live = true;
                self.cur = Some(bb);
                let op = coerce_to(ty, op);
                self.assign(Place::local(dst, mty), Rvalue::Use(op));
                self.terminate(Terminator::Goto(join));
            }
        }
        if !any_live {
            self.cur = None;
            return Ok(None);
        }
        self.cur = Some(join);
        Ok(Some(Operand::local(dst, mty)))
    }

    /// Lowers block `b`; its value is its tail's, a closure literal's included, as the checker
    /// carries a closure's summary out of a block (W-FnValue): a call of a binding the block
    /// initialises then runs the literal's function as a call of the literal would.
    pub(super) fn lower_block_typed(&mut self, b: &'p Block, expected: Option<&Ty>) -> ExprRes {
        self.scopes.push(Vec::new());
        for s in &b.stmts {
            if self.cur.is_none() {
                break;
            }
            match s {
                Stmt::Let {
                    name,
                    ty: Some(ty),
                    init,
                    ..
                } if matches!(init.kind, ExprKind::Uninit) => {
                    self.lower_uninit_let(name, ty, init)?
                }
                Stmt::Let { name, ty, init, .. } => {
                    let exp_ty = ty.as_ref().map(|w| self.subst_ty(w));
                    let Lowered {
                        op,
                        ty: inferred_ty,
                        region_id: r_id,
                        closure: clos,
                    } = self.lower_expr_full(init, exp_ty.as_ref())?;
                    let Some(op) = op else {
                        break;
                    };
                    let var_ty = exp_ty.unwrap_or(inferred_ty);
                    let mty = self.cx.mir_ty(&var_ty, init.span)?;
                    // A moved owner keeps its region, whose owner is now this binding; a new
                    // owner binds a fresh region; a borrow of an owner, through any number of
                    // borrows (`let m = &mut a`, `let m = &mut p` with `p: &Tracked`), names
                    // the region its checked type's brand names (R-Home clause 6).
                    let rid = r_id.or_else(|| match &var_ty {
                        Ty::Owner(..) => (self.moved_owner_region(init, &var_ty))
                            .or_else(|| Some(self.fresh_region(name))),
                        Ty::Borrow(..) if matches!(under_borrows(&var_ty), Ty::Owner(..)) => {
                            let checked = self.cx.idx.let_ty(init)?;
                            self.checker_ty(checked).owner_brand().map(str::to_string)
                        }
                        _ => None,
                    });
                    if let Some(c) = self.cx.idx.binder_region(init)
                        && let Some(r) = &rid
                    {
                        self.checker_regions.insert(c.to_string(), r.clone());
                    }
                    if let Some(cell) = self.moved_pool_cell(init, &var_ty, rid.as_deref()) {
                        self.bind_in_cell(name, cell, op, var_ty, rid);
                        continue;
                    }
                    let lid = self.temp_local(mty, Rvalue::Use(op));
                    self.bind_var(name, lid, var_ty, rid, clos);
                }
                Stmt::Expr(e) => {
                    let Lowered { op, ty, .. } = self.lower_expr_full(e, None)?;
                    let Some(op) = op else {
                        break;
                    };
                    self.drop_value(&op, &ty)?;
                }
            }
        }
        let (res, ty, region_id, closure) = if self.cur.is_none() {
            (None, Ty::Never, None, None)
        } else if let Some(tail) = &b.tail {
            let Lowered {
                op,
                ty,
                region_id,
                closure,
            } = self.lower_expr_full(tail, expected)?;
            (op, ty, region_id, closure)
        } else {
            (Some(Operand::Unit), Ty::Unit, None, None)
        };
        // An owner the block gives keeps its region (R-Owner clause 1).
        Ok(Lowered {
            op: self.end_scope(res)?,
            ty,
            region_id,
            closure,
        })
    }

    /// Leaves the innermost scope, whose value is `res`: the arenas it binds end, other than
    /// the value's own local.
    pub(super) fn end_scope(&mut self, res: Option<Operand>) -> Res<Option<Operand>> {
        let keep_place = match &res {
            Some(Operand::Place(p)) if p.proj.is_empty() => Some(p.local),
            _ => None,
        };
        if let Some(scope) = self.pop_scope()
            && self.cur.is_some()
        {
            self.cleanup_scope_vars(&scope, keep_place)?;
        }
        Ok(res)
    }

    fn eval_struct_fields(
        &mut self,
        sname: &str,
        targs: &[Ty],
        fields: &'p [FieldInit],
        placed: Option<&str>,
        span: Span,
    ) -> Res<Option<(Vec<Operand>, Option<String>)>> {
        let sdecl = self
            .cx
            .idx
            .struct_decl(sname)
            .ok_or_else(|| format!("unknown struct `{sname}`"))?;
        let sub = subst_for(&sdecl.tparams, targs);
        let mut by_name: HashMap<&str, Operand> = HashMap::new();
        let mut home = placed.map(str::to_string);
        let mut owned_home = None;
        self.hold_operands();
        for fi in fields {
            let fparam = (self.cx.named(&sdecl.fields, |p| p.name.as_str(), &fi.name))
                .map(|i| &sdecl.fields[i])
                .ok_or_else(|| format!("`{sname}` has no field `{}`", fi.name))?;
            let exp_ft = fparam.ty.subst_ty(&sub);
            let Lowered {
                op: Some(op),
                ty: fty,
                region_id,
                ..
            } = self.lower_expr_full(&fi.value, Some(&exp_ft))?
            else {
                self.take_operands();
                return Ok(None);
            };
            self.hold_operand(&op, &fty);
            let mut decl_regs = Vec::new();
            fparam.ty.regions(&mut decl_regs);
            if matches!(fparam.ty, Ty::Owner(..))
                && self.type_has_home(sname)
                && let Some(r) = region_id
            {
                // A region owner field owns the struct's home (R-Home clause 15).
                owned_home = Some(r);
            } else if decl_regs.iter().any(|r| r == crate::syntax::HOME)
                && let Some(r) = self.fixed_home(&fty)
            {
                home = Some(r);
            }
            by_name.insert(&fi.name, op);
        }
        self.take_operands();
        let mut ops = Vec::with_capacity(sdecl.fields.len());
        for fparam in &sdecl.fields {
            let op = by_name
                .remove(fparam.name.as_str())
                .ok_or_else(|| Outside::at(format!("missing field `{}`", fparam.name), span))?;
            ops.push(op);
        }
        if owned_home.is_none() && home.is_none() && self.type_has_home(sname) {
            home = Some(crate::syntax::AMBIENT.into());
        }
        Ok(Some((ops, owned_home.or(home))))
    }

    pub(super) fn lower_place(&mut self, e: &'p Expr) -> Res<(Place, Ty)> {
        match &e.kind {
            ExprKind::Var(x) if x == "self" => {
                if let Some((lid, sdecl, stargs, home)) = &self.drop_self {
                    let lid = *lid;
                    let sdecl = *sdecl;
                    let stargs = stargs.clone();
                    let home = home.clone();
                    let mname = self.cx.ensure_struct_layout(sdecl, &stargs)?;
                    return Ok((
                        Place::deref(lid, MirTy::Struct(mname)),
                        Ty::Named(sdecl.name.as_str().into(), home.map(Into::into), stargs),
                    ));
                }
                Err("`self` is not in scope".to_string().into())
            }
            ExprKind::Var(x) => {
                let vb = self
                    .lookup_var(x)
                    .ok_or_else(|| format!("unknown variable `{x}`"))?
                    .clone();
                let p = self.var_place(&vb)?;
                Ok((p, vb.ty))
            }
            ExprKind::Deref(inner, caps) if !caps.is_empty() => {
                self.gen_node_place(inner, &caps[0], e.span)
            }
            ExprKind::Deref(inner, _) => {
                let (mut base_place, base_ty) = self.lower_place(inner)?;
                if let Ty::Borrow(_, t, _) = &base_ty
                    && matches!(**t, Ty::Slice(..))
                {
                    // A slice or unsized-bytes view is its borrow: `*s` names the same
                    // `{ptr, len}` value.
                    return Ok((base_place, (**t).clone()));
                }
                let inner_ty = match base_ty {
                    Ty::Borrow(_, t, _) | Ty::RRef(_, t) | Ty::Boxed(_, t) | Ty::Rc(_, _, t) => *t,
                    other => return Err(format!("cannot dereference `{other}`").into()),
                };
                let inner_mty = self.cx.mir_ty(&inner_ty, e.span)?;
                base_place.proj.push(PlaceElem::Deref(inner_mty));
                base_place.ty = inner_mty;
                Ok((base_place, inner_ty))
            }
            ExprKind::Field(base, fname) => {
                if matches!(&base.kind, ExprKind::Var(v) if v == "self") {
                    if let Some((lid, frame_sname, decl, _)) = &self.clause_self {
                        let lid = *lid;
                        let frame_sname = *frame_sname;
                        let fparam = (self.cx.named(&decl.fields, |p| p.name.as_str(), fname))
                            .map(|i| &decl.fields[i])
                            .ok_or_else(|| format!("handler has no field `{fname}`"))?;
                        let fty = self.subst_ty(&fparam.ty);
                        let p = self.frame_field_place(lid, frame_sname, HField::State(fname))?;
                        return Ok((p, fty));
                    }
                    if let Some((lid, sdecl, stargs, home)) = &self.drop_self {
                        let (lid, sdecl, stargs) = (*lid, *sdecl, stargs.clone());
                        let fi = (self.cx.named(&sdecl.fields, |p| p.name.as_str(), fname))
                            .ok_or_else(|| format!("`{}` has no field `{fname}`", sdecl.name))?;
                        let fparam = &sdecl.fields[fi];
                        let fty = self.subst_ty(&homed(&fparam.ty, home.as_deref()));
                        let mname = self.cx.ensure_struct_layout(sdecl, &stargs)?;
                        let p = self.struct_ptr_field(lid, mname, fi);
                        return Ok((p, fty));
                    }
                }
                let (base_place, base_ty) = self.lower_place(base)?;
                self.field_place(base_place, base_ty, fname, e.span)
            }
            ExprKind::ReflectField(base, f) => self.reflect_field_place(base, f, e.span),
            other => Err(format!("not a place: {other:?}").into()),
        }
    }

    /// Field `fname` of the value at `base_place` of type `base_ty`, through its borrows and
    /// boxes; a slice view's `len` is its own word, however many borrows reach it.
    pub(super) fn field_place(
        &mut self,
        mut base_place: Place,
        mut base_ty: Ty,
        fname: &str,
        span: Span,
    ) -> Res<(Place, Ty)> {
        loop {
            if fname == "len" && is_slice_view(&base_ty) {
                base_place
                    .proj
                    .push(PlaceElem::Field(1, MirTy::Fixed(IntTy::Usize)));
                base_place.ty = MirTy::Fixed(IntTy::Usize);
                return Ok((base_place, Ty::Fixed(IntTy::Usize)));
            }
            let (Ty::Borrow(_, t, _) | Ty::RRef(_, t) | Ty::Boxed(_, t) | Ty::Rc(_, _, t)) =
                base_ty
            else {
                break;
            };
            let pointee_mty = self.cx.mir_ty(&t, span)?;
            base_place.proj.push(PlaceElem::Deref(pointee_mty));
            base_place.ty = pointee_mty;
            base_ty = *t;
        }
        let Ty::Named(sname, home, stargs) = base_ty else {
            return Err(format!("`{base_ty}` has no field `{fname}`").into());
        };
        let (_, idx, fty) = self.field_of(&sname, home.as_deref(), &stargs, fname)?;
        let fmty = self.cx.mir_ty(&fty, span)?;
        base_place.proj.push(PlaceElem::Field(idx, fmty));
        base_place.ty = fmty;
        Ok((base_place, fty))
    }

    /// `*[pa] g` on `g: Gen[r] T` (R-GenCheck): the node in place, behind a pointer the
    /// generation check gives; a stale handle performs `pa.panic`. While a store's place is
    /// lowered the check waits in `gen_checks` for the stored value.
    fn gen_node_place(&mut self, g: &'p Expr, pa: &CapArg, span: Span) -> Res<(Place, Ty)> {
        let deferred = self.gen_checks.take();
        let lowered = self.lower_expr_full(g, None);
        self.gen_checks = deferred;
        let Lowered {
            op: Some(handle),
            ty: Ty::Gen(reg, elem),
            ..
        } = lowered?
        else {
            return Err(Outside::at("`*[pa] g` on no `Gen` handle", span));
        };
        let cap = self.resolve_cap_arg(pa)?;
        let pool = self.pool_addr(&reg, span)?;
        let mty = self.cx.mir_ty(&elem, span)?;
        let ptr = self.new_local(MirTy::Ptr);
        let check = GenCheck {
            cap,
            pool,
            handle,
            ptr,
            span,
        };
        match &mut self.gen_checks {
            Some(pending) => pending.push(check),
            None => self.emit_gen_checks(vec![check], None)?,
        }
        Ok((Place::deref(ptr, mty), *elem))
    }

    /// Runs `checks` in order; a stale handle panics, and an unwind destroys `pending`, the value
    /// a store would have stored (local and type; R-Edge clause 11).
    fn emit_gen_checks(
        &mut self,
        checks: Vec<GenCheck>,
        pending: Option<(LocalId, &Ty)>,
    ) -> Res<()> {
        for c in checks {
            let ok = self.new_local(MirTy::Bool);
            self.push_stmt(MirStmt::PoolCheck {
                pool: c.pool,
                handle: c.handle,
                ok_dst: Place::local(ok, MirTy::Bool),
                ptr_dst: Place::local(c.ptr, MirTy::Ptr),
            });
            let ok = Operand::local(ok, MirTy::Bool);
            let msg = Operand::Str(STALE_HANDLE.into());
            let depth = self.guards.len();
            if let Some((val, ty)) = pending
                && self.destroy_runs(ty, None)
            {
                self.guard(UnwindGuard::Destroy(val, ty.clone(), c.span));
            }
            let trapped = self.trap_unless(&c.cap, ok, msg, c.span, |_| {});
            self.guards.truncate(depth);
            trapped?;
        }
        Ok(())
    }

    /// The home a literal of a homed type takes from a field or payload value of type `ty`, its
    /// first region; none from the declaration's own `home`, which a field's expected type
    /// carries where no `drop` block maps it (`reg_subst`): a value that fixes nothing, such
    /// as a payload-free variant, whose literal then takes the ambient region as the checker's
    /// does (`Token { tok: Eof }` is a `Token[_]`).
    fn fixed_home(&self, ty: &Ty) -> Option<String> {
        let mut regs = Vec::new();
        ty.regions(&mut regs);
        regs.into_iter().next().filter(|r| r != crate::syntax::HOME)
    }

    pub(super) fn lower_variant_lit(
        &mut self,
        en: &'p EnumDecl,
        v: &'p VariantDecl,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> ExprRes {
        let mut inst_targs: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
        let mut home = match expected {
            Some(Ty::Named(n, h, ea)) if n == &en.name => {
                if inst_targs.is_empty() && !ea.is_empty() {
                    inst_targs = ea.iter().map(|t| self.subst_ty(t)).collect();
                }
                (h.as_ref().map(|r| self.region_of(r))).filter(|r| r != crate::syntax::HOME)
            }
            _ => None,
        };
        let sub = subst_for(&en.tparams, &inst_targs);
        let mut arg_ops = Vec::with_capacity(args.len());
        self.hold_operands();
        for (a, (dty, _)) in args.iter().zip(&v.fields) {
            let exp_dty = dty.subst_ty(&sub);
            let Lowered {
                op: Some(op),
                ty: aty,
                ..
            } = self.lower_expr_full(a, Some(&exp_dty))?
            else {
                self.take_operands();
                return Ok(Lowered::of(
                    None,
                    Ty::Named(en.name.as_str().into(), home.map(Into::into), inst_targs),
                ));
            };
            self.hold_operand(&op, &aty);
            let mut decl_regs = Vec::new();
            dty.regions(&mut decl_regs);
            if decl_regs.iter().any(|r| r == crate::syntax::HOME)
                && let Some(r) = self.fixed_home(&aty)
            {
                home = Some(r);
            }
            arg_ops.push(op);
        }
        self.take_operands();
        if home.is_none() && self.type_has_home(&en.name) {
            home = Some(crate::syntax::AMBIENT.into());
        }
        let op = self.variant_value(en, v, &inst_targs, arg_ops)?;
        Ok(Lowered::of(
            Some(op),
            Ty::Named(en.name.as_str().into(), home.map(Into::into), inst_targs),
        ))
    }

    /// A `const`'s value `v` of type `ty` (systems.md §12.8): a scalar or `Str` is a constant
    /// operand, a byte view a static view as a byte string is, a struct or variant the literal
    /// of its fields, and an array a copy of a read-only global holding it
    /// (`const_data`; a zeroed one a `memset`), which an optimiser reading it in place keeps.
    fn frozen_value(&mut self, ty: &Ty, v: &Frozen, span: Span) -> Res<Operand> {
        Ok(match (ty, v) {
            (_, Frozen::Unit) => Operand::Unit,
            (_, Frozen::Bool(b)) => Operand::Bool(*b),
            (_, Frozen::Char(c)) => char_operand(*c),
            (Ty::Fixed(it), Frozen::Int(n)) => Operand::Fixed(*it, *n),
            (Ty::Float(ft), Frozen::Float(b)) => Operand::Float(*ft, *b),
            (_, Frozen::Int(n)) => Operand::Int(*n as i64),
            (_, Frozen::Str(s)) => Operand::Str(s.clone()),
            (_, Frozen::View(b)) => {
                let len = Operand::Fixed(IntTy::Usize, b.len() as i128);
                let view = self.shared_view(Operand::Bytes(b.clone()), len);
                view.op
                    .ok_or_else(|| Outside::at("a view without a value", span))?
            }
            (_, Frozen::Bytes(_) | Frozen::Array(_)) => {
                let mty = self.cx.mir_ty(ty, span)?;
                let d = self.static_data(ty, Some(v), span)?;
                let rv = if d.relocs.is_empty() && d.bytes.iter().all(|&x| x == 0) {
                    Rvalue::ZeroInit(mty)
                } else {
                    Rvalue::ConstData(d)
                };
                let t = self.temp_local(mty, rv);
                Operand::local(t, mty)
            }
            (Ty::Named(n, _, targs), Frozen::Struct(fs)) => {
                let sdecl = (self.cx.idx.struct_decl(n))
                    .ok_or_else(|| format!("unknown struct `{}`", n.as_str()))?;
                let mname = self.cx.ensure_struct_layout(sdecl, targs)?;
                let sub = subst_for(&sdecl.tparams, targs);
                let mut ops = Vec::with_capacity(fs.len());
                for (f, fv) in sdecl.fields.iter().zip(fs) {
                    ops.push(self.frozen_value(&f.ty.subst_ty(&sub), fv, span)?);
                }
                let mty = MirTy::Struct(mname);
                let dst = self.temp_local(mty, Rvalue::Aggregate(ops));
                Operand::local(dst, mty)
            }
            (Ty::Named(_, _, targs), Frozen::Variant(name, ps)) => {
                let (en, var) = (self.cx.idx.variant(name))
                    .ok_or_else(|| format!("unknown variant `{name}`"))?;
                let sub = subst_for(&en.tparams, targs);
                let mut ops = Vec::with_capacity(ps.len());
                for ((t, _), pv) in var.fields.iter().zip(ps) {
                    ops.push(self.frozen_value(&t.subst_ty(&sub), pv, span)?);
                }
                self.variant_value(en, var, targs, ops)?
            }
            _ => return Err(Outside::at(format!("a frozen value of `{ty}`"), span)),
        })
    }

    /// The read-only global holding frozen value `v` of type `ty`, zeroed without one.
    fn static_data(&mut self, ty: &Ty, v: Option<&Frozen>, span: Span) -> Res<ConstData> {
        let mty = self.cx.mir_ty(ty, span)?;
        let (size, align) = self.cx.layouts.type_layout(mty);
        let mut d = ConstData {
            bytes: vec![0; size],
            align,
            relocs: Vec::new(),
        };
        if let Some(v) = v {
            self.const_data(ty, v, 0, &mut d, span)?;
        }
        Ok(d)
    }

    /// Writes frozen value `v` of type `ty` into `d` at byte `off`, as its type's layout holds
    /// it: integers little-endian at their width, a `Bool` one byte, a float its bits, a `Str`
    /// or a view's data the address of its read-only global, an enum its tag then its payloads
    /// in its payload area, padding zero.
    fn const_data(
        &mut self,
        ty: &Ty,
        v: &Frozen,
        off: usize,
        d: &mut ConstData,
        span: Span,
    ) -> Res<()> {
        let mut put = |at: usize, b: &[u8]| d.bytes[at..at + b.len()].copy_from_slice(b);
        match (ty, v) {
            (_, Frozen::Unit) => {}
            (_, Frozen::Bool(b)) => put(off, &[u8::from(*b)]),
            (_, Frozen::Char(c)) => put(off, &u32::from(*c).to_le_bytes()),
            (Ty::Fixed(it), Frozen::Int(n)) => {
                put(off, &n.to_le_bytes()[..(it.bits() / 8) as usize])
            }
            (_, Frozen::Int(n)) => put(off, &(*n as i64).to_le_bytes()),
            (Ty::Float(FloatTy::F32), Frozen::Float(b)) => put(off, &(*b as u32).to_le_bytes()),
            (Ty::Float(FloatTy::F64), Frozen::Float(b)) => put(off, &b.to_le_bytes()),
            (_, Frozen::Str(s)) => d.relocs.push((off, Reloc::Str(s.clone()))),
            (_, Frozen::Bytes(b)) => put(off, b),
            (_, Frozen::View(b)) => {
                put(off + 8, &(b.len() as u64).to_le_bytes());
                d.relocs.push((off, Reloc::Bytes(b.clone())));
            }
            (Ty::Array(_, t), Frozen::Array(vs)) => {
                let mty = self.cx.mir_ty(t, span)?;
                let (size, align) = self.cx.layouts.type_layout(mty);
                let stride = size.next_multiple_of(align);
                for (k, ev) in vs.iter().enumerate() {
                    self.const_data(t, ev, off + k * stride, d, span)?;
                }
            }
            (Ty::Named(n, _, targs), Frozen::Struct(fs)) => {
                let sdecl = (self.cx.idx.struct_decl(n))
                    .ok_or_else(|| format!("unknown struct `{}`", n.as_str()))?;
                let mname = self.cx.ensure_struct_layout(sdecl, targs)?;
                let offsets = self.cx.layouts[mname].offsets().to_vec();
                let sub = subst_for(&sdecl.tparams, targs);
                for ((f, fv), at) in sdecl.fields.iter().zip(fs).zip(offsets) {
                    self.const_data(&f.ty.subst_ty(&sub), fv, off + at, d, span)?;
                }
            }
            (Ty::Named(_, _, targs), Frozen::Variant(name, ps)) => {
                let (en, var) = (self.cx.idx.variant(name))
                    .ok_or_else(|| format!("unknown variant `{name}`"))?;
                let mname = self.cx.ensure_enum_layout(en, targs)?;
                let vlayout = (self.cx.variant_layout(mname, name))
                    .ok_or_else(|| format!("unknown variant `{name}`"))?
                    .clone();
                let row = &self.cx.layouts[mname];
                if let Tag::Stored(s) = row.tag() {
                    put(off, &row.tag_case(&vlayout).to_le_bytes()[..s.int.bytes()]);
                }
                let payload = off + row.payload_offset();
                let sub = subst_for(&en.tparams, targs);
                for (((t, _), pv), (at, _)) in var.fields.iter().zip(ps).zip(&vlayout.fields) {
                    self.const_data(&t.subst_ty(&sub), pv, payload + at, d, span)?;
                }
            }
            _ => return Err(Outside::at(format!("a frozen value of `{ty}`"), span)),
        }
        Ok(())
    }

    fn lower_match(
        &mut self,
        mode: MatchMode,
        scrutinee: &'p Expr,
        arms: &'p [MatchArm],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let (scrut_base_place, scrut_ty) = match mode {
            MatchMode::Borrow(_) => {
                let (p, t) = self.lower_place(scrutinee)?;
                let ptr_op = self.addr_of_place(p);
                let ptr_loc = self.temp_local(MirTy::Ptr, Rvalue::Use(ptr_op));
                let mty = self.cx.mir_ty(&t, scrutinee.span)?;
                let deref_place = Place::deref(ptr_loc, mty);
                (deref_place, t)
            }
            MatchMode::Value => {
                let Lowered {
                    op: Some(op),
                    ty: t,
                    ..
                } = self.lower_expr_full(scrutinee, None)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mty = self.cx.mir_ty(&t, scrutinee.span)?;
                let loc = self.temp_local(mty, Rvalue::Use(op));
                (Place::local(loc, mty), t)
            }
        };
        if arms.is_empty() {
            self.emit_unreachable();
            return Ok(Lowered::of(None, Ty::Never));
        }
        let (ename, home, etargs) = match &scrut_ty {
            Ty::Named(n, h, args) => (n.clone(), h.clone(), args.clone()),
            other => return Err(Outside::at(format!("`match` on non-enum `{other}`"), span)),
        };
        // A by-value `match` on a struct takes it apart (W-Match clause 3): its one arm binds
        // the fields, with no tag to switch on.
        let strukt = match mode {
            MatchMode::Value => self.cx.idx.struct_decl(&ename),
            MatchMode::Borrow(_) => None,
        };
        let join_bb = self.new_block();
        let mut arm_bbs = Vec::with_capacity(arms.len());
        let en = match strukt {
            Some(_) => {
                let [a] = arms else {
                    return Err(format!(
                        "`match` taking `{}` apart has several arms",
                        ename.as_str()
                    )
                    .into());
                };
                let bb = self.new_block();
                self.terminate(Terminator::Goto(bb));
                arm_bbs.push((a, bb));
                None
            }
            None => {
                let en_decl = (self.cx.idx.enum_decl(&ename))
                    .ok_or_else(|| format!("unknown enum `{}`", ename.as_str()))?;
                let mname = self.cx.ensure_enum_layout(en_decl, &etargs)?;
                let discr = self.read_tag(scrut_base_place.clone(), mname);
                let unreach_bb = self.new_block();
                let mut targets = Vec::with_capacity(arms.len());
                let mut several = Vec::new();
                let en_sub = subst_for(&en_decl.tparams, &etargs);
                for a in arms {
                    let bb = self.new_block();
                    for p in &a.pats {
                        let case = (self.cx.variant_layout(mname, &p.variant))
                            .map(|v| self.cx.layouts[mname].tag_case(v))
                            .ok_or_else(|| format!("unknown variant `{}`", p.variant))?;
                        // An arm of several variants binds nothing: a by-value `match` drops
                        // the payloads of the one it takes on the way in.
                        let drops = a.pats.len() > 1
                            && matches!(mode, MatchMode::Value)
                            && (self
                                .cx
                                .named(&en_decl.variants, |v| v.name.as_str(), &p.variant))
                            .into_iter()
                            .flat_map(|i| &en_decl.variants[i].fields)
                            .any(|(t, _)| self.cx.drops_arena(&t.subst_ty(&en_sub)));
                        let via = if drops { self.new_block() } else { bb };
                        if drops {
                            several.push((via, p, bb));
                        }
                        targets.push((case, via));
                    }
                    arm_bbs.push((a, bb));
                }
                self.terminate(Terminator::Switch {
                    discr,
                    targets,
                    otherwise: unreach_bb,
                });
                self.cur = Some(unreach_bb);
                self.emit_unreachable();
                for (via, p, bb) in several {
                    let vdecl = (self
                        .cx
                        .named(&en_decl.variants, |v| v.name.as_str(), &p.variant))
                    .map(|i| &en_decl.variants[i]);
                    let vlayout = self.cx.variant_layout(mname, &p.variant).cloned();
                    let (Some(vdecl), Some(vlayout)) = (vdecl, vlayout) else {
                        return Err(format!("unknown variant `{}`", p.variant).into());
                    };
                    self.cur = Some(via);
                    for i in 0..vdecl.fields.len() {
                        let variant = (vdecl, &vlayout);
                        let (place, ft) =
                            payload_place(&scrut_base_place, variant, &en_sub, home.as_deref(), i);
                        self.drop_place(place, &ft)?;
                    }
                    self.terminate(Terminator::Goto(bb));
                }
                Some((en_decl, mname, en_sub))
            }
        };

        let mut arm_results: Vec<(Option<BlockId>, Option<Operand>, Ty)> =
            Vec::with_capacity(arms.len());
        let owners = self.owners_mark();
        for (a, bb) in arm_bbs {
            self.restore_moved_owners(&owners);
            self.cur = Some(bb);
            self.scopes.push(Vec::new());
            // An arm with several variants binds only `_`.
            if let [p] = &a.pats[..] {
                let variant = match &en {
                    Some((en_decl, mname, _)) => {
                        let vdecl =
                            (self
                                .cx
                                .named(&en_decl.variants, |v| v.name.as_str(), &p.variant))
                            .map(|i| &en_decl.variants[i])
                            .ok_or_else(|| format!("unknown variant `{}`", p.variant))?;
                        let vlayout = (self.cx.variant_layout(*mname, &p.variant))
                            .ok_or_else(|| format!("unknown variant `{}`", p.variant))?
                            .clone();
                        Some((vdecl, vlayout))
                    }
                    None => None,
                };
                for (i, (bname, _)) in p.binders.iter().enumerate() {
                    // A by-value `match` drops what a wildcard takes.
                    let wild = bname == "_";
                    if wild && !matches!(mode, MatchMode::Value) {
                        continue;
                    }
                    let (place, ft, fmty) = match (&variant, &en, strukt) {
                        (Some((vdecl, vlayout)), Some((_, _, en_sub)), _) => {
                            let (place, ft) = payload_place(
                                &scrut_base_place,
                                (*vdecl, vlayout),
                                en_sub,
                                home.as_deref(),
                                i,
                            );
                            let fmty = place.ty;
                            (place, ft, fmty)
                        }
                        (_, _, Some(s)) => {
                            let fname = &s.fields[i].name;
                            let (_, idx, ft) =
                                self.field_of(&ename, home.as_deref(), &etargs, fname)?;
                            let fmty = self.cx.mir_ty(&ft, span)?;
                            let place = scrut_base_place
                                .clone()
                                .project(PlaceElem::Field(idx, fmty));
                            (place, ft, fmty)
                        }
                        _ => return Err(format!("unknown variant `{}`", p.variant).into()),
                    };
                    if wild {
                        self.drop_place(place, &ft)?;
                        continue;
                    }
                    match mode {
                        MatchMode::Borrow(m) => {
                            let ptr_op = self.addr_of_place(place);
                            let blid = self.temp_local(MirTy::Ptr, Rvalue::Use(ptr_op));
                            let bty = Ty::Borrow(m, Box::new(ft), None);
                            self.bind_var(bname, blid, bty, None, None);
                        }
                        MatchMode::Value => {
                            let blid = self.temp_local(fmty, Rvalue::Use(Operand::Place(place)));
                            // An owned struct's owner field, taken out, owns the struct's home
                            // still (R-Home clause 15, R-Owner clause 1).
                            let rid = matches!(ft, Ty::Owner(..)).then(|| {
                                (home.as_deref().map(str::to_string))
                                    .filter(|h| strukt.is_some() && self.owner_bound(&ft, h))
                                    .unwrap_or_else(|| self.fresh_region(bname))
                            });
                            self.bind_var(bname, blid, ft, rid, None);
                        }
                    }
                }
            }
            let Lowered {
                op: aop, ty: aty, ..
            } = self.lower_expr_full(&a.body, expected)?;
            let aop = self.end_scope(aop)?;
            arm_results.push((self.cur, aop, aty));
        }
        self.restore_moved_owners(&owners);

        let mut res_ty = Ty::Never;
        for (_, _, aty) in &arm_results {
            if let Ty::Fixed(it) = aty {
                res_ty = Ty::Fixed(*it);
                break;
            }
            if res_ty == Ty::Never && *aty != Ty::Never {
                res_ty = aty.clone();
            }
        }
        if res_ty == Ty::Never
            && let Some(exp) = expected
        {
            res_ty = self.subst_ty(exp);
        }
        let ends = (arm_results.into_iter())
            .map(|(end, op, _)| (end, op))
            .collect();
        match self.join_arms(ends, &res_ty, join_bb, span)? {
            Some(op) => Ok(Lowered::of(Some(op), res_ty)),
            None => Ok(Lowered::of(None, Ty::Never)),
        }
    }
}

/// Payload `i` of variant `(decl, layout)` of the enum value at `scrut`, and its type under the
/// enum's type arguments `sub` in `home`.
pub(super) fn payload_place(
    scrut: &Place,
    (decl, layout): (&VariantDecl, &VariantLayout),
    sub: &[(String, Ty)],
    home: Option<&str>,
    i: usize,
) -> (Place, Ty) {
    let raw = decl.fields[i].0.subst_ty(sub);
    let ty = match home {
        Some(h) => raw.subst_region(crate::syntax::HOME, h),
        None => raw,
    };
    let (off, mty) = layout.fields[i];
    let place = scrut.clone().project(PlaceElem::EnumPayload(off, mty));
    (place, ty)
}

/// The field `e` is of `self` itself.
fn self_field(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Field(b, f) if matches!(&b.kind, ExprKind::Var(v) if v == "self") => Some(f),
        _ => None,
    }
}

/// A `char` constant: its scalar value as the `u32` it lowers to (R-Char).
fn char_operand(c: char) -> Operand {
    Operand::Fixed(IntTy::U32, i128::from(u32::from(c)))
}
