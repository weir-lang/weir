//! Type lowering and layouts: Core W types to MIR types, struct, enum and handler-frame layouts, and the mangled names instances are keyed by.

use super::*;
use crate::syntax::{Align, scalar_ty};

/// Which type predicate `LowerCtx::drop_memo` caches.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DropQuery {
    Destroy,
    ArenaOwner,
    Uninhabited,
}

/// The payload of a box or `Rc` cell in region `reg`: a struct or enum is homed there unless its
/// type names its home.
pub(super) fn box_payload<'t>(reg: &str, inner: &'t Ty) -> std::borrow::Cow<'t, Ty> {
    match inner {
        Ty::Named(n, None, args) => {
            std::borrow::Cow::Owned(Ty::Named(n.clone(), Some(reg.into()), args.clone()))
        }
        t => std::borrow::Cow::Borrowed(t),
    }
}

/// The region each capability parameter of `params` serves as `ids` supply it, keyed by the
/// region the parameter names (`_` when unwritten).
pub(super) fn cap_param_regions<'a>(
    params: &'a [crate::syntax::CapParam],
    ids: &'a [CapId],
) -> impl Iterator<Item = (String, String)> + 'a {
    (params.iter().zip(ids)).filter_map(|(cp, cid)| {
        let slot = cp.region.as_deref().unwrap_or(AMBIENT);
        Some((slot.to_string(), cid.region()?))
    })
}

pub(super) fn collect_region_pairs(param: &Ty, arg: &Ty, out: &mut BTreeMap<String, String>) {
    match (param, arg) {
        (Ty::Boxed(p, t), Ty::Boxed(a, u))
        | (Ty::RRef(p, t), Ty::RRef(a, u))
        | (Ty::Ptr(p, t), Ty::Ptr(a, u))
        | (Ty::Gen(p, t), Ty::Gen(a, u)) => {
            out.entry(p.clone()).or_insert_with(|| a.clone());
            collect_region_pairs(t, u, out);
        }
        (Ty::Named(n, p, pa), Ty::Named(m, a, aa)) if n == m => {
            if let (Some(p), Some(a)) = (p, a) {
                out.entry(p.to_string()).or_insert_with(|| a.to_string());
            }
            for (pt, at) in pa.iter().zip(aa) {
                collect_region_pairs(pt, at, out);
            }
        }
        (Ty::Borrow(_, t, _), Ty::Borrow(_, u, _))
        | (Ty::Slice(t), Ty::Slice(u))
        | (Ty::Atomic(t), Ty::Atomic(u))
        | (Ty::Mutex(t), Ty::Mutex(u))
        | (Ty::Array(_, t), Ty::Array(_, u)) => collect_region_pairs(t, u, out),
        (Ty::Rc(_, p, t), Ty::Rc(_, a, u)) => {
            out.entry(p.clone()).or_insert_with(|| a.clone());
            collect_region_pairs(t, u, out);
        }
        _ => {}
    }
}

/// Whether `ty` is a slice view: an unsized `Slice T`, or a `&Slice T` or `&mut Slice T` borrow.
/// A view is one `{ptr, len}` value, whatever its element type.
pub(super) fn is_slice_view(ty: &Ty) -> bool {
    match ty {
        Ty::Slice(..) => true,
        Ty::Borrow(_, t, _) => matches!(**t, Ty::Slice(..)),
        _ => false,
    }
}

/// A prefix-free code: each tag ends in `_`, names carry their length and lists their count, so
/// distinct types never share a code (`One<Int>` vs a struct `One_Int`).
pub(super) fn mangle_ty(ty: &Ty) -> String {
    let mut s = String::new();
    mangle_into(ty, &mut s);
    s
}

fn mangle_into(ty: &Ty, s: &mut String) {
    use std::fmt::Write as _;
    let list = |s: &mut String, ts: &[Ty]| {
        let _ = write!(s, "{}_", ts.len());
        for t in ts {
            mangle_into(t, s);
        }
    };
    match ty {
        Ty::Unit => s.push_str("Unit_"),
        Ty::Int => s.push_str("Int_"),
        Ty::Bool => s.push_str("Bool_"),
        Ty::Char => s.push_str("char_"),
        Ty::Str => s.push_str("Str_"),
        Ty::Never => s.push_str("Never_"),
        Ty::Error => s.push_str("Err_"),
        Ty::Waker => s.push_str("Waker_"),
        Ty::Fd => s.push_str("Fd_"),
        Ty::Group => s.push_str("Group_"),
        Ty::Mem(_) => s.push_str("Mem_"),
        Ty::NewQueue => s.push_str("NewQueue_"),
        Ty::NewSlots => s.push_str("NewSlots_"),
        Ty::Answer(_) => s.push_str("Ans_"),
        Ty::Fixed(it) => {
            let _ = write!(s, "{it}_");
        }
        Ty::Float(ft) => {
            let _ = write!(s, "{ft}_");
        }
        Ty::Simd(n, lane) => _ = write!(s, "Simd{}x{}_", n.known(), lane.name()),
        Ty::Mask(n, lane) => _ = write!(s, "Mask{}x{}_", n.known(), lane.name()),
        Ty::Param(n) => {
            let _ = write!(s, "P_{}{n}", n.len());
        }
        Ty::Named(n, _, args) => {
            let _ = write!(s, "{}{}", n.len(), n.as_str());
            list(s, args);
        }
        Ty::Atomic(t) => {
            s.push_str("Atomic_");
            mangle_into(t, s);
        }
        Ty::Mutex(t) => {
            s.push_str("Mutex_");
            mangle_into(t, s);
        }
        Ty::Array(n, t) => {
            _ = write!(s, "Array{}_", n.known());
            mangle_into(t, s);
        }
        Ty::Boxed(_, t) => {
            s.push_str("Box_");
            mangle_into(t, s);
        }
        Ty::Borrow(Mutability::Mut, t, _) => {
            s.push_str("Mut_");
            mangle_into(t, s);
        }
        Ty::Borrow(Mutability::Shared, t, _) => {
            s.push_str("Ref_");
            mangle_into(t, s);
        }
        Ty::RRef(_, t) => {
            s.push_str("RRef_");
            mangle_into(t, s);
        }
        Ty::Slice(t) => {
            s.push_str("Slice_");
            mangle_into(t, s);
        }
        Ty::Ptr(_, t) => {
            s.push_str("Ptr_");
            mangle_into(t, s);
        }
        Ty::Gen(_, t) => {
            s.push_str("Gen_");
            mangle_into(t, s);
        }
        Ty::Rc(c, _, t) => {
            s.push_str(match c {
                Count::Plain => "Rc_",
                Count::Atomic => "Arc_",
            });
            mangle_into(t, s);
        }
        Ty::Cont(t, k) => {
            let _ = write!(s, "Cont_{k}_");
            mangle_into(t, s);
        }
        Ty::Queue(t, k) => {
            let _ = write!(s, "Queue_{k}_");
            mangle_into(t, s);
        }
        Ty::Slots(t, k) => {
            let _ = write!(s, "Slots_{k}_");
            mangle_into(t, s);
        }
        Ty::Dyn(_, m, _, f) => {
            let _ = write!(s, "Dyn{}_", if m.is_mut() { "Mut" } else { "" });
            list(s, &f.params);
            mangle_into(&f.ret, s);
        }
        Ty::Fn(f) => {
            s.push_str("Fn_");
            list(s, &f.params);
            mangle_into(&f.ret, s);
        }
        Ty::Owner(c, _, ts) => {
            let _ = write!(s, "Own_{c}_");
            list(s, ts);
        }
    }
}

/// `.` cannot occur in an identifier, so an instance never collides with a plain item name.
pub(super) fn mangle_inst(base: &str, args: &[Ty]) -> String {
    if args.is_empty() {
        return base.to_string();
    }
    let mut s = format!("{base}.");
    for a in args {
        mangle_into(a, &mut s);
    }
    s
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    pub(super) fn variant_layout(&self, e: LayoutId, vname: &str) -> Option<&VariantLayout> {
        let vs = self.layouts[e].variants();
        let mut by_name = self.variant_at.borrow_mut();
        let at = by_name.entry(e).or_insert_with(|| {
            let mut at = HashMap::with_capacity(vs.len());
            for (i, v) in vs.iter().enumerate() {
                at.entry(v.name.clone()).or_insert(i);
            }
            at
        });
        Some(&vs[*at.get(vname)?])
    }

    /// The layout of prelude enum `name<targs>` (`Option`, `Result`) and of its variant `vname`.
    pub(super) fn prelude_variant(
        &mut self,
        name: &str,
        targs: &[Ty],
        vname: &str,
    ) -> Res<(LayoutId, VariantLayout)> {
        let decl = (self.idx.enum_decl(name)).ok_or_else(|| format!("missing prelude `{name}`"))?;
        let e = self.ensure_enum_layout(decl, targs)?;
        let v = (self.variant_layout(e, vname))
            .ok_or_else(|| format!("missing `{name}::{vname}`"))?
            .clone();
        Ok((e, v))
    }

    /// Whether no value has type `ty` (holds a `!` by value or behind a pointer, or is an enum
    /// whose every variant does); a recursive cycle counts as inhabited.
    pub(super) fn uninhabited(&self, ty: &Ty) -> bool {
        let mut cut = usize::MAX;
        self.uninhabited_in(ty, &mut Vec::new(), &mut cut)
    }

    /// `uninhabited` with the named types under visit in `seen`. A named type's answer is kept
    /// in `drop_memo` unless its walk met a type under visit below it (`cut`: the lowest such
    /// position in `seen`), whose `false` stands for that cycle and would not be this type's
    /// answer asked alone; so a type nested `n` deep is walked once, not once per enclosing type.
    fn uninhabited_in(&self, ty: &Ty, seen: &mut Vec<Ty>, cut: &mut usize) -> bool {
        match ty {
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t) => self.uninhabited_in(t, seen, cut),
            // An empty array holds no element, so it has its one value whatever `T` is.
            Ty::Array(n, t) => n.known() > 0 && self.uninhabited_in(t, seen, cut),
            Ty::Named(n, _, args) => {
                let key = (ty.erase_regions(), DropQuery::Uninhabited);
                if let Some(&b) = self.drop_memo.borrow().get(&key) {
                    return b;
                }
                if let Some(at) = seen.iter().position(|s| s == ty) {
                    *cut = (*cut).min(at);
                    return false;
                }
                let at = seen.len();
                seen.push(ty.clone());
                let mut sub_cut = usize::MAX;
                let res = match self.idx.enum_decl(n) {
                    Some(e) => {
                        let sub = subst_for(&e.tparams, args);
                        (e.variants.iter()).all(|v| {
                            v.fields.iter().any(|(t, _)| {
                                self.uninhabited_in(&t.subst_ty(&sub), seen, &mut sub_cut)
                            })
                        })
                    }
                    None => (self.idx.fields_at(n, args)).is_some_and(|fs| {
                        (fs.iter()).any(|t| self.uninhabited_in(t, seen, &mut sub_cut))
                    }),
                };
                seen.pop();
                if sub_cut < at {
                    *cut = (*cut).min(sub_cut);
                } else {
                    self.drop_memo.borrow_mut().insert(key, res);
                }
                res
            }
            scalar_ty!() => matches!(ty, Ty::Never),
            Ty::Slice(..)
            | Ty::Atomic(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..)
            | Ty::Mem(_)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => false,
        }
    }

    /// Whether destroying a value of `ty` runs code (glue, a release or a free).
    pub(super) fn needs_destroy_call(&self, ty: &Ty) -> bool {
        self.drop_query(ty, DropQuery::Destroy)
    }

    /// Whether `ty` holds an arena owner or an `Rc`, so that moving it out of a place leaves the
    /// place empty; it implies `needs_destroy_call`.
    pub(super) fn has_arena_owner(&self, ty: &Ty) -> bool {
        self.drop_query(ty, DropQuery::ArenaOwner)
    }

    /// Whether dropping a value of `ty` without a `destroy` releases an arena (R-Owner clause
    /// 10): it is one, or holds one in a mutex, or in a struct, an enum or an array that needs
    /// no `destroy`, whose glue then does nothing else.
    pub(super) fn drops_arena(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Owner(RegionClass::Arena, ..) => true,
            Ty::Mutex(inner) => self.drops_arena(inner),
            Ty::Named(..) | Ty::Array(..) => {
                self.has_arena_owner(ty) && !self.idx.destroy_calls(ty)
            }
            _ => false,
        }
    }

    /// The fields of the struct of type `ty` at `place` that drop as `drops_arena` says, in
    /// declaration order: what dropping it partly initialised releases.
    pub(super) fn field_drops(&self, place: &Place, ty: &Ty) -> Vec<(Place, Ty)> {
        let (Ty::Named(n, _, args), MirTy::Struct(layout)) = (ty, place.ty) else {
            return Vec::new();
        };
        if self.idx.struct_decl(n).is_none() {
            return Vec::new();
        }
        let tys = self.layouts[layout].fields();
        (self.idx.fields_at(n, args).unwrap_or_default().into_iter())
            .zip(tys)
            .enumerate()
            .filter(|(_, (t, _))| self.drops_arena(t))
            .map(|(i, (t, m))| (place.clone().project(PlaceElem::Field(i, *m)), t))
            .collect()
    }

    fn drop_query(&self, ty: &Ty, q: DropQuery) -> bool {
        let key = (ty.erase_regions(), q);
        if let Some(&b) = self.drop_memo.borrow().get(&key) {
            return b;
        }
        let b = match q {
            DropQuery::Destroy => self.idx.destroy_calls(ty) || self.has_arena_owner(ty),
            DropQuery::ArenaOwner => self.arena_owner_in(ty, &mut HashSet::new(), &mut false),
            DropQuery::Uninhabited => self.uninhabited(ty),
        };
        self.drop_memo.borrow_mut().insert(key, b);
        b
    }

    /// `has_arena_owner`, through fields, payloads and mutexes; a type met again adds nothing
    /// and marks the walk `cut`. A named type's answer is kept in `drop_memo` when it is `true`
    /// or its walk was not cut (a `false` met again may stand for a type still being walked), so
    /// a type nested `n` deep is walked once, not once per enclosing type.
    fn arena_owner_in(&self, ty: &Ty, seen: &mut HashSet<Ty>, cut: &mut bool) -> bool {
        match ty {
            Ty::Owner(RegionClass::Arena, ..) | Ty::Rc(..) => true,
            Ty::Mutex(inner) | Ty::Array(_, inner) => self.arena_owner_in(inner, seen, cut),
            Ty::Named(n, _, args) => {
                let key = (ty.erase_regions(), DropQuery::ArenaOwner);
                if let Some(&b) = self.drop_memo.borrow().get(&key) {
                    return b;
                }
                if !seen.insert(key.0.clone()) {
                    *cut = true;
                    return false;
                }
                let mut sub_cut = false;
                let b = (self.idx.fields_at(n, args)).is_some_and(|fs| {
                    fs.iter()
                        .any(|t| self.arena_owner_in(t, seen, &mut sub_cut))
                });
                if b || !sub_cut {
                    self.drop_memo.borrow_mut().insert(key, b);
                } else {
                    *cut = true;
                }
                b
            }
            inert_ty!()
            | Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..)
            | Ty::Boxed(..)
            | Ty::Dyn(..) => false,
        }
    }

    pub(super) fn is_bitcopy_type(&self, ty: &Ty) -> bool {
        // Per instance: a generic struct or enum is `copy` where its arguments are (R-Kinds).
        matches!(ty, Ty::Named(..)) && self.idx.is_copy_with(ty, TParams::NONE)
    }

    /// The position of the first of `items` that `name_of` names `name`, through `by_name`'s
    /// index of the list, made at its first lookup.
    pub(super) fn named<T>(
        &self,
        items: &'p [T],
        name_of: impl Fn(&'p T) -> &'p str,
        name: &str,
    ) -> Option<usize> {
        let mut by_name = self.by_name.borrow_mut();
        let at = by_name
            .entry((items.as_ptr() as usize, items.len()))
            .or_insert_with(|| {
                let mut at = HashMap::with_capacity(items.len());
                for (i, t) in items.iter().enumerate() {
                    at.entry(name_of(t)).or_insert(i);
                }
                at
            });
        at.get(name).copied()
    }

    /// Op `name` of effect `e`.
    pub(super) fn op_of(
        &self,
        e: &'p crate::syntax::EffectDecl,
        name: &str,
    ) -> Option<(usize, &'p crate::syntax::OpDecl)> {
        let i = self.named(&e.ops, |o| o.name.as_str(), name)?;
        Some((i, &e.ops[i]))
    }

    /// The clause of handler `h` for op `op`.
    pub(super) fn clause_of(&self, h: &'p HandlerDecl, op: &str) -> Option<&'p Clause> {
        let i = self.named(&h.clauses, |c| c.op.as_str(), op)?;
        Some(&h.clauses[i])
    }

    /// Op `op_name` of effect `eff_name` instantiated at `eff_args`: its declaration, parameter
    /// types and result type.
    pub(super) fn op_subst_for(
        &self,
        eff_name: &str,
        eff_args: &[Ty],
        op_name: &str,
    ) -> Option<(&'p crate::syntax::OpDecl, Vec<Ty>, Ty)> {
        let e = self.idx.effect_decl(eff_name)?;
        let (_, op) = self.op_of(e, op_name)?;
        let mut full: Vec<Ty> = eff_args.to_vec();
        crate::syntax::fill_type_defaults(&e.tparams, &mut full);
        let sub = subst_for(&e.tparams, &full);
        let params = op.params.iter().map(|p| p.ty.subst_ty(&sub)).collect();
        let ret = op.ret.subst_ty(&sub);
        Some((op, params, ret))
    }

    /// How parameter type `ty`, lowered to `mty`, may alias for a call: the checker's
    /// `Index::param_alias`, on a parameter lowered to a pointer or a view.
    pub(super) fn param_alias(&self, ty: &Ty, mty: &MirTy) -> Alias {
        if !matches!(mty, MirTy::Ptr | MirTy::Struct(LayoutId::VIEW)) {
            return Alias::May;
        }
        self.idx.param_alias(ty)
    }

    /// Declaration `name`'s layout at `args`, reserved and laid out by `lay_out` when it has
    /// none (a field reaching the declaration itself meets the reserved row).
    fn decl_layout(
        &mut self,
        name: &str,
        args: &[Ty],
        lay_out: impl FnOnce(&mut Self, LayoutId, &[Ty]) -> Res<()>,
    ) -> Res<LayoutId> {
        let key_args: Vec<Ty> = args.iter().map(Ty::erase_regions).collect();
        let mname = mangle_inst(name, &key_args);
        let key = LayoutKey::Decl(mname.clone());
        if let Some(id) = self.layouts.get(&key) {
            return Ok(id);
        }
        let id = self.layouts.reserve(Some(key), mname);
        lay_out(self, id, &key_args)?;
        Ok(id)
    }

    pub(super) fn ensure_struct_layout(&mut self, s: &'p StructDecl, args: &[Ty]) -> Res<LayoutId> {
        self.decl_layout(&s.name, args, |cx, id, args| {
            let sub = subst_for(&s.tparams, args);
            let mut fields = Vec::with_capacity(s.fields.len());
            for f in &s.fields {
                fields.push(cx.mir_ty(&f.ty.subst_ty(&sub), f.ty_span)?);
            }
            (cx.layouts).define(id, Shape::Struct(fields), Align::floor(s.align) as usize);
            Ok(())
        })
    }

    pub(super) fn ensure_enum_layout(&mut self, e: &'p EnumDecl, args: &[Ty]) -> Res<LayoutId> {
        self.decl_layout(&e.name, args, |cx, id, args| {
            let sub = subst_for(&e.tparams, args);
            let mut variants = Vec::with_capacity(e.variants.len());
            for v in &e.variants {
                let mut fields = Vec::with_capacity(v.fields.len());
                for (ft, fspan) in &v.fields {
                    let t = ft.subst_ty(&sub);
                    let m = cx.mir_ty(&t, *fspan)?;
                    fields.push(if crate::check::never_null(&t) {
                        VariantField::NonNull
                    } else {
                        VariantField::Value(m)
                    });
                }
                variants.push((v.name.clone(), fields));
            }
            (cx.layouts).define(id, Shape::Enum(variants), Align::floor(e.align) as usize);
            Ok(())
        })
    }

    pub(super) fn mir_ty(&mut self, ty: &Ty, span: Span) -> Res<MirTy> {
        Ok(match ty {
            Ty::Unit | Ty::Never => MirTy::Unit,
            Ty::Int => MirTy::Int,
            Ty::Bool => MirTy::Bool,
            // An `i32` holding a scalar value, compared unsigned (R-Char).
            Ty::Char => MirTy::Fixed(IntTy::U32),
            Ty::Str => MirTy::Str,
            Ty::Named(n, _, args) => {
                if let Some(&t) = self.named.get(ty) {
                    return Ok(t);
                }
                let id = if let Some(s) = self.idx.struct_decl(n) {
                    self.ensure_struct_layout(s, args)?
                } else if let Some(e) = self.idx.enum_decl(n) {
                    self.ensure_enum_layout(e, args)?
                } else {
                    // Never laid out, so never emitted: as unusable as an undeclared type.
                    self.decl_layout(n, args, |_, _, _| Ok(()))?
                };
                self.named.insert(ty.clone(), MirTy::Struct(id));
                MirTy::Struct(id)
            }
            Ty::Param(_) => return Err(outside("generic type", span)),
            Ty::Dyn(_, _, _, f) => {
                for p in &f.params {
                    let _ = self.mir_ty(p, span)?;
                }
                let _ = self.mir_ty(&f.ret, span)?;
                MirTy::Ptr
            }
            Ty::Boxed(_, inner) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Ptr
            }
            Ty::Borrow(_, inner, _) if matches!(**inner, Ty::Slice(..)) => {
                MirTy::Struct(LayoutId::VIEW)
            }
            Ty::Slice(..) => return Err(outside("unsized `Slice`", span)),
            Ty::Borrow(_, inner, _) | Ty::RRef(_, inner) | Ty::Ptr(_, inner) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Ptr
            }
            Ty::Mem(_) => MirTy::Struct(LayoutId::MEM),
            Ty::Owner(RegionClass::Arena | RegionClass::Tracked, ..) => MirTy::Arena,
            Ty::Owner(RegionClass::Pool, ..) => MirTy::Pool,
            Ty::Gen(_, inner) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Int
            }
            Ty::Rc(_, _, inner) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Ptr
            }
            Ty::Fn(f) => {
                for cp in &f.caps {
                    for (t, s) in &cp.effect_args {
                        let _ = self.mir_ty(t, *s)?;
                    }
                }
                for p in &f.params {
                    let _ = self.mir_ty(p, span)?;
                }
                let _ = self.mir_ty(&f.ret, span)?;
                MirTy::Struct(LayoutId::CLOSURE)
            }
            Ty::Cont(inner, _) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Ptr
            }
            Ty::Queue(inner, _) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Struct(LayoutId::QUEUE)
            }
            Ty::NewQueue => MirTy::Struct(LayoutId::QUEUE),
            Ty::Fd => MirTy::Int,
            // A group is its table's slot and generation, as a key is (rt.c `weir_rt_slot_group`).
            Ty::Waker | Ty::Group => MirTy::Struct(LayoutId::WAKER),
            Ty::Atomic(inner) => self.mir_ty(inner, span)?,
            Ty::Mutex(inner) => {
                let inner_mty = self.mir_ty(inner, span)?;
                MirTy::Struct(self.ensure_mutex_layout(inner, inner_mty))
            }
            Ty::Slots(inner, _) => {
                let _ = self.mir_ty(inner, span)?;
                MirTy::Struct(LayoutId::SLOTS)
            }
            Ty::NewSlots => MirTy::Struct(LayoutId::SLOTS),
            Ty::Fixed(it) => MirTy::Fixed(*it),
            Ty::Float(ft) => MirTy::Float(*ft),
            // W-Type bounds a vector to `SIMD_MAX_BYTES`, so its lane count fits.
            Ty::Simd(n, lane) => MirTy::Simd(n.known() as u32, *lane),
            // A byte array is a `MirTy::Bytes` (ruling 4 of decision 14974): laid out as an
            // array of `u8` (`Index::layout`), its locals, `byval` copies and frame fields
            // 16-aligned for the allocators carved from them (`mir::BYTES_ALIGN`).
            Ty::Array(n, t) if **t == Ty::Fixed(IntTy::U8) => MirTy::Bytes(n.known()),
            // W-Type bounds the length to `BYTES_MAX`.
            Ty::Array(n, t) => {
                let elem = self.mir_ty(t, span)?;
                MirTy::Struct(self.layouts.array(elem, n.known()))
            }
            Ty::Mask(n, lane) => MirTy::Mask(n.known() as u32, *lane),
            Ty::Answer(_) | Ty::Error => return Err(outside("abstract answer type", span)),
        })
    }

    pub(super) fn ensure_pool_caps_layout(&mut self, count: usize) -> LayoutId {
        (self.layouts).keyed_struct(LayoutKey::PoolCaps(count), || {
            (format!("pool_caps.{count}"), vec![MirTy::Ptr; count])
        })
    }

    pub(super) fn ensure_mutex_layout(&mut self, inner: &Ty, inner_mty: MirTy) -> LayoutId {
        (self.layouts).keyed_struct(LayoutKey::Mutex(inner_mty), || {
            let name = format!("mutex.{}", mangle_ty(inner));
            (name, vec![MirTy::Int, inner_mty])
        })
    }
}
