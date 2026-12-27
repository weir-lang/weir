//! Reflection (systems.md §12.8, §12.13.2): a `canon` installation as a static frame,
//! `comptime for` unrolled per instance, `x.[f]` a field place, names and indices constants,
//! the by-borrow variant `match` a tag test, a reflected literal one copy of its field
//! expression per field, and `comptime match` a tag switch.

use std::collections::HashMap;
use std::rc::Rc;

use super::*;
use crate::check::{CanonCap, ReflVariant};
use crate::syntax::{FieldClause, LoopDomain, ReflectQuery};

/// The canonical instances one installation has made, by effect and arguments: a requirement
/// its trait capabilities name twice is one frame, as the checker resolves it once (`Fuel`).
type CanonMade = HashMap<(String, Vec<Ty>), (CapId, Operand)>;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    fn refl(&self, name: &str, span: Span) -> Res<ReflBind> {
        (self.refl.iter().rev())
            .find(|(n, _)| n == name)
            .map(|(_, b)| b.clone())
            .ok_or_else(|| outside(format_args!("`{name}` bound by no `comptime for`"), span))
    }

    /// `with cap = canon E<τ̄>[c̄] { body }` (R-Canon): the declared handler at its instance,
    /// installed as a static frame around the body, which is lowered in place. A canonical
    /// handler has no state, no `finally`, no suspending clause and an open answer, so no
    /// abort targets its frame and the body needs no function of its own.
    pub(super) fn lower_with_canon(&mut self, e: &'p Expr, expected: Option<&Ty>) -> ExprRes {
        let ExprKind::WithCanon {
            cap,
            effect,
            targs,
            caps,
            body,
            ..
        } = &e.kind
        else {
            return Err(format!("not a `canon` installation: {:?}", e.kind).into());
        };
        let span = e.span;
        let args: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
        let row = (caps.iter())
            .map(|c| self.resolve_cap_arg(c))
            .collect::<Res<Vec<_>>>()?;
        let made = &mut CanonMade::new();
        let (cid, ptr) = self.canon_instance(effect, &args, (&row, made), span)?;
        self.cap_scopes.push(Vec::new());
        self.bind_cap(cap, cid, ptr, false);
        let res = self.lower_block_typed(body, expected);
        self.cap_scopes.pop();
        res
    }

    /// The canonical instance of `effect<args>`: its frame, holding its row capabilities from
    /// `row` and, recursively, the canonical instances its trait capabilities name, each made
    /// once (`made`). Its recursion ends: the checker resolved the whole chain within
    /// `CANON_LIMIT` type constructors (R-Canon clause 13), each nesting spending one at least
    /// (decision 15351).
    fn canon_instance(
        &mut self,
        effect: &str,
        args: &[Ty],
        (row, made): (&[(CapId, Operand)], &mut CanonMade),
        span: Span,
    ) -> Res<(CapId, Operand)> {
        let eff = || crate::syntax::fmt_effect(effect, args);
        let key = (effect.to_string(), args.to_vec());
        if let Some(found) = made.get(&key) {
            return Ok(found.clone());
        }
        let res = (self.cx.idx.canon_resolve(effect, args))
            .ok_or_else(|| outside(format_args!("no `canon {}` resolves", eff()), span))?;
        // R-Canon clauses 1 and 2 leave `h` no fields, no `finally` and only `tail` or
        // `fallible` clauses, none of which drives: its frame holds its capabilities only.
        let h = res.handler;
        let mut cap_ids = Vec::with_capacity(h.caps.len());
        let mut cap_ptrs = Vec::with_capacity(h.caps.len());
        for c in self.cx.idx.canon_caps(h, &res.targs) {
            // `c̄` holds each row effect once, at the instance R-Canon clause 2 requires.
            let (cid, ptr) = match c {
                CanonCap::Row(e, _) => {
                    let exact = (row.iter()).find(|(cid, _)| cid.effect().name() == e);
                    // An `Alloc` serves a row's `Free` through its `free` (`Alloc : Free`), as a
                    // call's allocator argument does (`build_closure_fn`); a user handler's is
                    // itself, whose `free` clause a perform runs (`emit_free_cap`).
                    let as_free = || {
                        (self.cx.idx.role(&e) == Role::Free)
                            .then(|| {
                                row.iter().find_map(|(cid, ptr)| match cid {
                                    CapId::Root(RootEffect::Alloc) => {
                                        Some((CapId::Root(RootEffect::Free), ptr.clone()))
                                    }
                                    CapId::ArenaAlloc(r) => {
                                        Some((CapId::ArenaFree(r.clone()), ptr.clone()))
                                    }
                                    CapId::User(_) if cid.serves_free() => {
                                        Some((cid.clone(), ptr.clone()))
                                    }
                                    _ => None,
                                })
                            })
                            .flatten()
                    };
                    (exact.cloned().or_else(as_free)).ok_or_else(|| {
                        outside(format_args!("`canon {}` without `{e}`", eff()), span)
                    })?
                }
                CanonCap::Trait(e, a) => self.canon_instance(&e, &a, (row, made), span)?,
            };
            cap_ids.push(cid);
            cap_ptrs.push(ptr);
        }
        let key_targs: Vec<Ty> = res.targs.iter().map(Ty::erase_regions).collect();
        let sname = self.cx.handler_frame(h, &key_targs, None)?;
        let mty = MirTy::Struct(sname);
        let frame = self.new_local(mty);
        let frame_ptr = self.temp_local(MirTy::Ptr, Rvalue::AddrOf(Place::local(frame, mty)));
        for (cp, ptr) in h.caps.iter().zip(cap_ptrs) {
            let f = self.frame_field_place(frame_ptr, sname, HField::Cap(&cp.name))?;
            self.assign(f, Rvalue::Use(ptr));
        }
        // A perform reads its op signature through the arguments the installation wrote, in its
        // installer's regions, as the checker types the capability: resolution binds `H`'s `_` to
        // the region its row serves and matches any other region aside (R-Canon clause 8), so
        // `H`'s own arguments may name a `_` the performer would read as its ambient region.
        let eff_args: Vec<Ty> = args.iter().map(Ty::erase_regions).collect();
        // Each region the declaration writes is the one its row serves (clause 8), and one the
        // installation wrote is itself: what its clauses' glue frees in.
        let served =
            (cap_param_regions(&h.caps, &cap_ids)).find_map(|(s, r)| (s == AMBIENT).then_some(r));
        let targs = match served {
            Some(r) => (res.targs.iter())
                .map(|t| t.subst_region(AMBIENT, &r))
                .collect(),
            None => res.targs,
        };
        let inst = HandlerInst {
            handler: h.name.clone(),
            targs,
            effect: EffectKey::of(self.cx.idx, &h.effect, &eff_args),
            caps: cap_ids,
            pools: Vec::new(),
            ans: None,
            region: None,
            args: args.to_vec(),
            site: None,
            // A canonical clause is `tail` (R-Canon): it suspends through no row capability.
            shielded: Vec::new(),
            in_shield: false,
            isa: 0,
        };
        let found = (
            CapId::User(self.cx.intern(inst)),
            Operand::local(frame_ptr, MirTy::Ptr),
        );
        made.insert(key, found.clone());
        Ok(found)
    }

    /// `comptime for var in domain { body }` (W-FieldLoop), unrolled: one copy of `body` per
    /// variant or field, in declaration order, each with `var` bound to it (a field binder
    /// also names its field's type). `continue` goes to the next copy, `break` past the last.
    pub(super) fn lower_field_loop(
        &mut self,
        var: &str,
        domain: &LoopDomain,
        body: &'p Block,
        span: Span,
    ) -> ExprRes {
        let items = self.loop_items(domain, span)?;
        let exit_bb = self.new_block();
        let dst = self.new_local(MirTy::Unit);
        let scope_depth = self.scopes.len();
        let mut has_break = false;
        let mut reach_exit = items.is_empty();
        if items.is_empty() {
            self.terminate(Terminator::Goto(exit_bb));
        }
        let n = items.len();
        for (i, item) in items.into_iter().enumerate() {
            let next_bb = if i + 1 == n {
                exit_bb
            } else {
                self.new_block()
            };
            let field_ty = (item.field).map(|f| item.variant.fields[f].ty.clone());
            if let Some(t) = &field_ty {
                self.ty_subst.insert(0, (var.to_string(), t.clone()));
            }
            self.refl.push((var.to_string(), item));
            self.loops.push(LoopTarget {
                label: None,
                hdr_bb: next_bb,
                exit_bb,
                dst,
                ty: Ty::Unit,
                mty: MirTy::Unit,
                has_break: false,
                has_continue: false,
                scope_depth,
            });
            let res = self.lower_block(body, Some(&Ty::Unit));
            let lt = self.loops.pop().expect("the field loop's target");
            self.refl.pop();
            if field_ty.is_some() {
                self.ty_subst.remove(0);
            }
            let res = res?;
            let falls = res.is_some() && self.cur.is_some();
            if falls {
                self.terminate(Terminator::Goto(next_bb));
            }
            has_break |= lt.has_break;
            let reach_next = falls || lt.has_continue;
            if i + 1 == n {
                reach_exit = reach_next;
            }
            self.cur = Some(next_bb);
            if !reach_next {
                // No later copy runs: what follows is reached only through a `break`.
                if next_bb != exit_bb {
                    self.emit_unreachable();
                }
                break;
            }
        }
        self.cur = Some(exit_bb);
        if has_break || reach_exit {
            Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
        } else {
            self.emit_unreachable();
            Ok(Lowered::of(None, Ty::Never))
        }
    }

    /// What a loop over `domain` binds, in order (as the interpreter's `loop_items`).
    fn loop_items(&self, domain: &LoopDomain, span: Span) -> Res<Vec<ReflBind>> {
        let (t, fields) = match domain {
            LoopDomain::Variants(t, _) => (t, false),
            LoopDomain::Fields(t, _) => (t, true),
            LoopDomain::VariantFields(v, at) => {
                let b = self.refl(v, *at)?;
                if b.field.is_some() {
                    return Err(outside(
                        format_args!("`{v}` is a field, not a variant"),
                        *at,
                    ));
                }
                let n = b.variant.fields.len();
                return Ok((0..n)
                    .map(|i| ReflBind {
                        of: Rc::clone(&b.of),
                        variant: Rc::clone(&b.variant),
                        field: Some(i),
                    })
                    .collect());
            }
        };
        let t = self.subst_ty(t);
        let mut vs = (self.cx.idx.reflect(&t))
            .ok_or_else(|| outside(format_args!("`{t}` is not a struct or enum"), span))?;
        let of = Rc::new(t);
        if !fields {
            return Ok(vs
                .into_iter()
                .map(|v| ReflBind {
                    of: Rc::clone(&of),
                    variant: Rc::new(v),
                    field: None,
                })
                .collect());
        }
        let is_struct = matches!(&*of, Ty::Named(n, ..) if self.cx.idx.struct_decl(n).is_some());
        let (true, Some(v)) = (is_struct, vs.pop()) else {
            return Err(outside(
                format_args!("`fields<{of}>()` of a non-struct"),
                span,
            ));
        };
        let variant = Rc::new(v);
        Ok((0..variant.fields.len())
            .map(|i| ReflBind {
                of: Rc::clone(&of),
                variant: Rc::clone(&variant),
                field: Some(i),
            })
            .collect())
    }

    /// `T { [f]: value }` or `[v] { [f]: value }` (W-FieldLoop clause 5), unrolled: `value`
    /// once per field in declaration order with `f` bound to it and naming its type, each
    /// result held in a local the literal owns. Each evaluated field is guarded
    /// (`UnwindGuard::Field`) until the literal completes, so an abort or a structured exit out
    /// of a later field's copy destroys it, last field first.
    /// `[v] {}` (no clause) is the variant with no field.
    pub(super) fn lower_reflect_lit(
        &mut self,
        domain: &LoopDomain,
        clause: Option<&'p FieldClause>,
        span: Span,
    ) -> ExprRes {
        let items = self.loop_items(domain, span)?;
        let (of, variant) = match (domain, items.first()) {
            (_, Some(b)) => ((*b.of).clone(), Rc::clone(&b.variant)),
            // A nullary variant: no field binds it, so its binder names it.
            (LoopDomain::VariantFields(v, at), None) => {
                let b = self.refl(v, *at)?;
                ((*b.of).clone(), b.variant)
            }
            (LoopDomain::Fields(t, _), None) => {
                let t = self.subst_ty(t);
                let mut vs = (self.cx.idx.reflect(&t))
                    .ok_or_else(|| outside(format_args!("`{t}` is not a struct"), span))?;
                let v = vs
                    .pop()
                    .ok_or_else(|| outside("a struct with no variant", span))?;
                (t, Rc::new(v))
            }
            (LoopDomain::Variants(..), None) => {
                return Err(outside("a literal over `variants<T>()`", span));
            }
        };
        let depth = self.guards.len();
        let mut ops = Vec::with_capacity(items.len());
        for item in items {
            let Some(FieldClause { field, value, .. }) = clause else {
                return Err(outside("`[v] {}` of a variant with a payload field", span));
            };
            let fty = item.variant.fields[item.field.expect("a field binder")]
                .ty
                .clone();
            self.ty_subst.insert(0, (field.to_string(), fty.clone()));
            self.refl.push((field.to_string(), item));
            let res = self.lower_block_typed(value, Some(&fty));
            self.refl.pop();
            self.ty_subst.remove(0);
            let Some(op) = res?.op else {
                self.guards.truncate(depth);
                return Ok(Lowered::of(None, of));
            };
            let mty = self.cx.mir_ty(&fty, span)?;
            let val = self.temp_local(mty, Rvalue::Use(coerce_to(&fty, op)));
            if self.destroy_runs(&fty, None) {
                self.guard(UnwindGuard::Field(val, fty, span));
            }
            ops.push(Operand::local(val, mty));
        }
        self.guards.truncate(depth);
        let Ty::Named(n, _, targs) = &of else {
            return Err(outside(format_args!("a literal of `{of}`"), span));
        };
        let op = if let Some(s) = self.cx.idx.struct_decl(n) {
            let mname = self.cx.ensure_struct_layout(s, targs)?;
            let mty = MirTy::Struct(mname);
            let dst = self.temp_local(mty, Rvalue::Aggregate(ops));
            Operand::local(dst, mty)
        } else {
            let en = (self.cx.idx.enum_decl(n))
                .ok_or_else(|| outside(format_args!("a literal of `{of}`"), span))?;
            let v = (en.variants.iter().find(|v| v.name == variant.name))
                .ok_or_else(|| format!("unknown variant `{}`", variant.name))?;
            self.variant_value(en, v, targs, ops)?
        };
        Ok(Lowered::of(Some(op), of))
    }

    /// `x.[f]`: field `f` of the struct `x` names, or of the variant a `[v](p)` binder's
    /// referent holds, through any borrows and boxes.
    pub(super) fn reflect_field_place(
        &mut self,
        base: &'p Expr,
        f: &str,
        span: Span,
    ) -> Res<(Place, Ty)> {
        let b = self.refl(f, span)?;
        let i = (b.field).ok_or_else(|| outside(format_args!("`{f}` is a variant"), span))?;
        let (mut place, mut ty) = self.lower_place(base)?;
        while let Ty::Borrow(_, t, _) | Ty::RRef(_, t) | Ty::Boxed(_, t) | Ty::Rc(_, _, t) = ty {
            let pointee = self.cx.mir_ty(&t, span)?;
            place.proj.push(PlaceElem::Deref(pointee));
            place.ty = pointee;
            ty = *t;
        }
        let Ty::Named(n, home, targs) = &ty else {
            return Err(outside(format_args!("`{ty}` has no field `{f}`"), span));
        };
        if let Some(s) = self.cx.idx.struct_decl(n) {
            let fname = &s.fields[i].name;
            let (_, idx, fty) = self.field_of(n, home.as_deref(), targs, fname)?;
            let fmty = self.cx.mir_ty(&fty, span)?;
            return Ok((place.project(PlaceElem::Field(idx, fmty)), fty));
        }
        let en = (self.cx.idx.enum_decl(n))
            .ok_or_else(|| outside(format_args!("`{ty}` has no field `{f}`"), span))?;
        let vname = &b.variant.name;
        let vdecl = (en.variants.iter().find(|v| v.name == *vname))
            .ok_or_else(|| format!("unknown variant `{vname}`"))?;
        let mname = self.cx.ensure_enum_layout(en, targs)?;
        let (off, fmty) = (self.cx.variant_layout(mname, vname))
            .ok_or_else(|| format!("unknown variant `{vname}`"))?
            .fields[i];
        let raw = vdecl.fields[i].0.subst_ty(&subst_for(&en.tparams, targs));
        let fty = homed(&raw, home.as_deref()).into_owned();
        Ok((place.project(PlaceElem::EnumPayload(off, fmty)), fty))
    }

    /// `f.name`, `f.index`, `v.name`, `v.index`, `type_name<T>()`: constants of the instance.
    pub(super) fn lower_reflect_query(&mut self, q: &ReflectQuery, span: Span) -> ExprRes {
        Ok(match q {
            ReflectQuery::Name(b) => {
                let r = self.refl(b, span)?;
                let name = match r.field {
                    Some(i) => &r.variant.fields[i].name,
                    None => &r.variant.shown,
                };
                Lowered::of(Some(Operand::Str(name.clone())), Ty::Str)
            }
            ReflectQuery::Index(b) => {
                let r = self.refl(b, span)?;
                let i = r.field.unwrap_or(r.variant.index);
                let op = Operand::Fixed(IntTy::Usize, i as i128);
                Lowered::of(Some(op), Ty::Fixed(IntTy::Usize))
            }
            ReflectQuery::TypeName(t, _) => {
                let name = self.cx.idx.type_name(&self.subst_ty(t));
                Lowered::of(Some(Operand::Str(name)), Ty::Str)
            }
        })
    }

    /// `match &x { [v](p) => then, _ => otherwise }` (W-FieldLoop clause 6): a tag test, `then`
    /// always for a struct, with `p` a borrow of the place `x` itself.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_variant_match(
        &mut self,
        m: Mutability,
        scrutinee: &'p Expr,
        variant: &str,
        binder: Option<&str>,
        then: &'p Expr,
        otherwise: &'p Expr,
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let want = self.refl(variant, span)?;
        if want.field.is_some() {
            return Err(outside(format_args!("`{variant}` is a field"), span));
        }
        let (place, ty) = self.lower_place(scrutinee)?;
        let ptr = self.addr_of_place(place);
        let ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(ptr));
        let Ty::Named(n, _, targs) = &ty else {
            return Err(outside(format_args!("`match` on `{ty}`"), span));
        };
        let then_arm = |s: &mut Self| -> ExprRes {
            s.scopes.push(Vec::new());
            if let Some(p) = binder {
                let b = Ty::Borrow(m, Box::new(ty.clone()), None);
                let l = s.temp_local(MirTy::Ptr, Rvalue::Use(Operand::local(ptr, MirTy::Ptr)));
                s.bind_var(p, l, b, None, None);
            }
            let Lowered { op, ty, .. } = s.lower_expr_full(then, expected)?;
            let op = s.end_scope(op)?;
            Ok(Lowered::of(op, ty))
        };
        if self.cx.idx.struct_decl(n).is_some() {
            return then_arm(self);
        }
        let en = (self.cx.idx.enum_decl(n))
            .ok_or_else(|| outside(format_args!("`match` on `{ty}`"), span))?;
        let mname = self.cx.ensure_enum_layout(en, targs)?;
        let want_tag = (self.cx.variant_layout(mname, &want.variant.name))
            .map(|v| self.cx.layouts[mname].tag_operand(v))
            .ok_or_else(|| format!("unknown variant `{}`", want.variant.name))?;
        let cur = self.read_tag(Place::deref(ptr, MirTy::Struct(mname)), mname);
        let is = self.temp_local(MirTy::Bool, Rvalue::Binary(BinOp::Eq, cur, want_tag));
        let (then_bb, else_bb, join_bb) = (self.new_block(), self.new_block(), self.new_block());
        self.branch(Operand::local(is, MirTy::Bool), then_bb, else_bb);
        self.cur = Some(then_bb);
        let t = then_arm(self)?;
        let then_end = self.cur;
        self.cur = Some(else_bb);
        let e = self.lower_expr_full(otherwise, expected)?;
        let else_end = self.cur;
        let res_ty = match (&t.ty, &e.ty) {
            (Ty::Never, o) | (o, Ty::Never) => o.clone(),
            (_, Ty::Fixed(it)) => Ty::Fixed(*it),
            (a, _) => a.clone(),
        };
        let arms = vec![(then_end, t.op), (else_end, e.op)];
        let res = self.join_arms(arms, &res_ty, join_bb, span)?;
        Ok(Lowered::of(res, res_ty))
    }

    /// `comptime match &x { [v](p) => arm }` (W-FieldLoop clause 6): a `switch` on the tag
    /// (none for a struct) with one copy of `arm` per variant, `v` bound to it and `p` a
    /// borrow of the place `x` itself; an empty enum's has no arm and is unreachable.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_reflect_match(
        &mut self,
        m: Mutability,
        scrutinee: &'p Expr,
        variant: &str,
        binder: Option<&str>,
        arm: &'p Expr,
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let (place, ty) = self.lower_place(scrutinee)?;
        let ptr = self.addr_of_place(place);
        let ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(ptr));
        let Ty::Named(n, _, targs) = &ty else {
            return Err(outside(format_args!("`comptime match` on `{ty}`"), span));
        };
        let vs = (self.cx.idx.reflect(&ty))
            .ok_or_else(|| outside(format_args!("`comptime match` on `{ty}`"), span))?;
        let of = Rc::new(ty.clone());
        let arm_for = |s: &mut Self, v: ReflVariant| -> ExprRes {
            let bind = ReflBind {
                of: Rc::clone(&of),
                variant: Rc::new(v),
                field: None,
            };
            s.refl.push((variant.to_string(), bind));
            s.scopes.push(Vec::new());
            if let Some(p) = binder {
                let b = Ty::Borrow(m, Box::new(ty.clone()), None);
                let l = s.temp_local(MirTy::Ptr, Rvalue::Use(Operand::local(ptr, MirTy::Ptr)));
                s.bind_var(p, l, b, None, None);
            }
            let res = s.lower_expr_full(arm, expected);
            let res = res.and_then(|Lowered { op, ty, .. }| Ok(Lowered::of(s.end_scope(op)?, ty)));
            s.refl.pop();
            res
        };
        if self.cx.idx.struct_decl(n).is_some() {
            let v =
                (vs.into_iter().next()).ok_or_else(|| outside("a struct with no variant", span))?;
            return arm_for(self, v);
        }
        let en = (self.cx.idx.enum_decl(n))
            .ok_or_else(|| outside(format_args!("`comptime match` on `{ty}`"), span))?;
        let mname = self.cx.ensure_enum_layout(en, targs)?;
        let cur = self.read_tag(Place::deref(ptr, MirTy::Struct(mname)), mname);
        let blocks: Vec<BlockId> = vs.iter().map(|_| self.new_block()).collect();
        let mut targets = Vec::with_capacity(vs.len());
        for (v, &bb) in vs.iter().zip(&blocks) {
            let case = (self.cx.variant_layout(mname, &v.name))
                .map(|l| self.cx.layouts[mname].tag_case(l))
                .ok_or_else(|| format!("unknown variant `{}`", v.name))?;
            targets.push((case, bb));
        }
        let none_bb = self.new_block();
        self.terminate(Terminator::Switch {
            discr: cur,
            targets,
            otherwise: none_bb,
        });
        self.cur = Some(none_bb);
        self.emit_unreachable();
        let join_bb = self.new_block();
        let mut arms = Vec::with_capacity(vs.len());
        let mut res_ty = Ty::Never;
        for (v, bb) in vs.into_iter().zip(blocks) {
            self.cur = Some(bb);
            let l = arm_for(self, v)?;
            res_ty = match (res_ty, l.ty) {
                (Ty::Never, t) | (t, Ty::Never) => t,
                (_, Ty::Fixed(it)) => Ty::Fixed(it),
                (t, _) => t,
            };
            arms.push((self.cur, l.op));
        }
        let res = self.join_arms(arms, &res_ty, join_bb, span)?;
        Ok(Lowered::of(res, res_ty))
    }
}
