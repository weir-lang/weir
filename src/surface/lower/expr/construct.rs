//! Struct literals, variants, `new`, field projections, and closure literals at closure-trait
//! bounds, which are struct literals too (surface.md §5, §7).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::apply::FnBound;
use super::resolve::{ALLOC, missing_cap};
use super::{BodyLowerer, Local, region_core_name};
use crate::prelude::HEAP;
use crate::surface::SRule;
use crate::surface::lower::caps::{CapEffect, CapEntry, CapScope};
use crate::surface::lower::closure::{self, Capture, Closure, Mode, NOTE};
use crate::surface::lower::env::rows::{RowImpl, norm};
use crate::surface::lower::env::{Env, TraitImplInfo, first_index, subst_for};
use crate::surface::lower::ity::{ICapParam, IRegion, ISubst, ITy, member_ty};
use crate::surface::lower::ty::{RowSite, TyScope, lower_row};
use crate::surface::nav::Target;
use crate::surface::read::ast;
use crate::syntax::{
    AMBIENT, Block, CapArg, CapArgKind, CapParam, DynHolds, Expr, ExprKind, FieldInit, Guard, HOME,
    IntTy, Moved, Mutability, NewInit, Param, Span, Ty, TypeParam,
};
use crate::syntax::{CLOSURE_STRUCT, RootEffect};

/// A `new` whose `Alloc` waits on its box's region: `finalize_expr_ast` picks the capability
/// serving `region` once inference settles it, among those `serving` in scope at the `new`.
pub(super) struct PendingAlloc {
    region: IRegion,
    serving: Vec<(String, CapArgKind)>,
}

/// A struct or enum instantiated at a literal: its type arguments, its home when it is homed,
/// the substitution of the arguments for its type parameters, and the type itself.
struct Nominal {
    targs: Vec<(ITy, Span)>,
    home: Option<IRegion>,
    sub: ISubst,
    ty: ITy,
}

/// The one region binder of `binders`, a boxed closure type's, that its parameter type `et`
/// names: the region a written borrow there elides (`lower_fn_ty`), else `None`.
fn elided_binder(binders: &[String], et: &ITy) -> Option<String> {
    let named = std::cell::RefCell::new(Vec::new());
    et.map_regions(&|r| {
        if let IRegion::Named(n) = r
            && binders.contains(n)
        {
            named.borrow_mut().push(n.clone());
        }
        r.clone()
    });
    let mut named = named.into_inner();
    named.dedup();
    match &named[..] {
        [one] => Some(one.clone()),
        _ => None,
    }
}

impl BodyLowerer<'_> {
    /// The type of `self.field` in a handler clause or `finally`: a field of the handler's state.
    pub(super) fn state_field_ty(&mut self, field: &str, span: Span) -> ITy {
        let found = self.clause_ctx.as_ref().and_then(|c| {
            c.fields
                .iter()
                .find(|p| p.name == field)
                .map(|p| (c.handler.clone(), ITy::from_ty(&p.ty)))
        });
        let Some((handler, ty)) = found else {
            return ITy::Error;
        };
        self.env
            .nav
            .record_use(span, Target::Field(handler, field.to_string()));
        ty
    }

    pub(super) fn project_field_ty(&mut self, base_ty: &ITy, field: &str, span: Span) -> ITy {
        let mut cur = self.infer.shallow_resolve(base_ty);
        while let ITy::Borrow(_, inner, _)
        | ITy::Rc(_, _, inner)
        | ITy::RRef(_, inner)
        | ITy::Boxed(_, inner) = cur
        {
            cur = self.infer.shallow_resolve(inner);
        }
        // A slice view's only field is its length (`s.len`, surface.md §4).
        if let ITy::Slice(_) = cur
            && field == "len"
        {
            return ITy::Fixed(IntTy::Usize);
        }
        if let ITy::Named(sname, home, args) = cur
            && let Some(sd) = self.env.decls.struct_decl(sname)
        {
            let sub = subst_for(&sd.tparams, args);
            if let Some(f) = sd.fields.iter().find(|p| p.name == field) {
                let ft = member_ty(&f.ty, &sub, home.as_ref());
                let target = Target::Field(sname.clone(), field.to_string());
                self.env.nav.record_use(span, target);
                self.env.check_field_vis(sname, field, span);
                return ft;
            }
        }
        ITy::Error
    }

    /// Struct or enum `name` with `tparams` at a literal: written type arguments `targs` or
    /// fresh ones, and, homed, its home where it is placed or a fresh region; unified with what
    /// the context expects.
    fn instantiate_nominal(
        &mut self,
        name: &str,
        tparams: &[TypeParam],
        targs: Option<&[ast::Ty]>,
        placed_region: Option<IRegion>,
        span: Span,
        expected: Option<&ITy>,
    ) -> Nominal {
        let targs: Vec<(ITy, Span)> = match targs {
            Some(ts) => ts.iter().map(|t| (self.lower_ity(t), t.span)).collect(),
            None => {
                let arity = TypeParam::types(tparams).count();
                self.fresh_targs(arity, span)
            }
        };
        let home = (self.env.decls.is_homed(name)).then(|| {
            placed_region.unwrap_or_else(|| self.infer.fresh_reg(self.caps.ambient_region()))
        });
        let targ_tys: Vec<ITy> = targs.iter().map(|(t, _)| t.clone()).collect();
        let sub = ISubst::new(subst_for(tparams, &targ_tys));
        let ty = ITy::Named(name.to_string(), home.clone(), targ_tys);
        self.unify_expected(expected, &ty);
        Nominal {
            targs,
            home,
            sub,
            ty,
        }
    }

    /// The struct `Self` names, in an `impl` of one.
    pub(super) fn self_struct(&self) -> Option<String> {
        self.self_head().filter(|h| self.env.decls.is_struct(h))
    }

    /// A literal of struct `sname` at `at` outside its module, when it has a private field
    /// (surface.md §11): `S-Name` at each private field it names, else at its name, with the
    /// struct's constructors.
    fn check_literal_vis(&mut self, sname: &str, at: &ast::Ident, fields: &[ast::FieldInit]) {
        let Some(vis) = self.env.scope.hidden_fields(sname, at.span.file).cloned() else {
            return;
        };
        let mut named = false;
        for fi in fields {
            named |= self.env.check_field_vis(sname, &fi.name.name, fi.name.span);
        }
        if named {
            return;
        }
        let module = self.env.scope.module_display(vis.file);
        let list = (vis.private.iter())
            .map(|f| {
                format!(
                    "`{}`",
                    crate::surface::read::parse::tuple_field_index(f).unwrap_or(f)
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let mut msg = format!(
            "`{}` is built only in module `{module}`: its field{} {list} {} private",
            vis.name,
            if vis.private.len() == 1 { "" } else { "s" },
            if vis.private.len() == 1 { "is" } else { "are" },
        );
        if let Some(c) = self.env.decls.constructors(sname).first() {
            msg.push_str(&format!("; call `{}::{c}`", vis.name));
        }
        self.err(SRule::Name, at.span, msg);
    }

    /// `N(a, …)`, `N` (written `path`) the struct `st`: of a tuple struct, the literal
    /// `N { _0: a, … }` (surface.md §5), its operands evaluated left to right; `S-Type` for
    /// another number of operands, a capability list, or a struct whose fields have names.
    pub(super) fn lower_tuple_struct_lit(
        &mut self,
        st: &str,
        path: &[ast::Ident],
        (targs, caps): (Option<&[ast::Ty]>, Option<&[CapArg]>),
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let shown = self.env.scope.declared_name(st);
        let refused = match self.env.decls.tuple_arity(st) {
            _ if caps.is_some() => Some(format!(
                "`{shown}(…)` builds a struct, which takes no capability list"
            )),
            Some(n) if n != args.len() => Some(format!(
                "tuple struct `{shown}` has {n} field{}; `{shown}(…)` gives {}",
                if n == 1 { "" } else { "s" },
                args.len()
            )),
            Some(_) => None,
            // A struct with fields private here is built by its module's functions: its
            // fields are not named to a reader who cannot write them.
            None if self.env.scope.hidden_fields(st, span.file).is_some() => Some(format!(
                "struct `{shown}` names its fields, so `{shown}(…)` builds none: build it with what its module offers"
            )),
            None => {
                let fields = (self.env.decls.struct_decl(st).into_iter())
                    .flat_map(|sd| sd.fields.iter().map(|f| format!("{}: …", f.name)))
                    .collect::<Vec<_>>()
                    .join(", ");
                Some(format!(
                    "struct `{shown}` names its fields, so its value is written with them: `{shown} {{ {fields} }}`"
                ))
            }
        };
        if let Some(msg) = refused {
            self.err(SRule::Type, span, msg);
            for a in args {
                let _ = self.lower_expr(a, None);
            }
            return self.error_node(span);
        }
        let fields: Vec<ast::FieldInit> = (args.iter().enumerate())
            .map(|(i, a)| ast::FieldInit {
                name: ast::Ident {
                    name: format!("_{i}"),
                    span: Span {
                        hi: a.span.lo,
                        ..a.span
                    },
                },
                value: a.clone(),
            })
            .collect();
        self.lower_struct_lit(path, targs, &fields, None, span, expected)
    }

    pub(super) fn lower_struct_lit(
        &mut self,
        path: &[ast::Ident],
        targs: Option<&[ast::Ty]>,
        fields: &[ast::FieldInit],
        placed_region: Option<IRegion>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let self_struct = match path {
            [one] if one.name == "Self" => self.self_struct().map(|name| ast::Ident {
                name,
                span: one.span,
            }),
            _ => None,
        };
        let Some(ident) = self_struct.or_else(|| self.env.resolve_item_path(path)) else {
            return self.error_node(span);
        };
        let sname = ident.name.clone();
        let Some(sd) = self.env.decls.struct_decl(&sname).cloned() else {
            let msg = format!("unknown struct `{sname}`");
            match path {
                [one] if self.env.has_import(one) => self.env.unresolved(one, msg),
                _ => self.err(SRule::Name, ident.span, msg),
            }
            return self.error_node(span);
        };
        self.check_literal_vis(&sname, &ident, fields);

        let inst =
            self.instantiate_nominal(&sname, &sd.tparams, targs, placed_region, span, expected);
        let mut core_fields = Vec::with_capacity(sd.fields.len());
        let field_ix = first_index(&sd.fields, |p| &p.name);
        for fi in fields {
            let fdecl = field_ix.get(fi.name.name.as_str()).map(|&i| &sd.fields[i]);
            if fdecl.is_some() {
                self.env.nav.record_use(
                    fi.name.span,
                    Target::Field(sname.clone(), fi.name.name.clone()),
                );
            }
            let f_exp = fdecl.map(|p| {
                self.infer
                    .resolve(&member_ty(&p.ty, &inst.sub, inst.home.as_ref()))
            });
            let before = self.before();
            let (val_expr, val_ty) = self.lower_expr(&fi.value, f_exp.as_ref());
            // The field's type as the struct declares it, as a callee's parameter is read.
            let (mut val_expr, val_ty) = match fdecl {
                Some(p) => {
                    let declared = ITy::from_ty(&p.ty);
                    self.weaken_arg(&declared, &sd.tparams, before, val_expr, val_ty)
                }
                None => (val_expr, val_ty),
            };
            if let Some(fe) = &f_exp {
                self.infer.unify(fe, &val_ty);
            }
            // An owned struct's owner field owns its home (core.md R-Home clause 15): a new
            // owner is bound first, so the home is a region the literal's types can name.
            let owner = fdecl.is_some_and(|p| matches!(p.ty, crate::syntax::Ty::Owner(..)));
            if owner && self.env.decls.owns_home(&sname) {
                val_expr = self.hoist_borrowed_temp(before, val_expr, &val_ty, fi.value.span);
                if let ExprKind::Var(x) = &val_expr.kind
                    && let ITy::Named(n, Some(_), targs) = &inst.ty
                {
                    let homed =
                        ITy::Named(n.clone(), Some(IRegion::Named(x.clone())), targs.clone());
                    self.infer.unify(&inst.ty, &homed);
                }
            }
            core_fields.push(FieldInit {
                name: fi.name.name.clone(),
                span: fi.name.span,
                value: val_expr,
            });
        }
        // Each defaulted field the literal does not give reads its default's `const`, after the
        // fields given (surface.md §3); a field given is never replaced.
        if let Some(defaults) = self.env.decls.field_defaults(&sname) {
            for (name, core) in defaults.iter() {
                if fields.iter().any(|fi| fi.name.name == *name) {
                    continue;
                }
                // A lifted constant already has its declared field type. It cannot depend on
                // a type parameter, so filling it contributes no inference constraints.
                let (value, _) = self.lower_const_use(core, ident.span, None);
                core_fields.push(FieldInit {
                    name: name.clone(),
                    span: ident.span,
                    value,
                });
            }
        }

        let resolved_ty = self.infer.resolve(&inst.ty);
        let resolved_targs: Vec<(ITy, Span)> = (inst.targs.into_iter())
            .map(|(t, s)| (self.infer.resolve(&t), s))
            .collect();
        let expr = self.mk(
            ExprKind::StructLit(sname, Vec::new(), core_fields),
            span,
            resolved_ty.clone(),
        );
        self.per.targs_itys.insert(expr.id, resolved_targs);
        (expr, resolved_ty)
    }

    pub(super) fn lower_new(
        &mut self,
        cap: Option<&CapArg>,
        path: &[ast::Ident],
        targs: Option<&[ast::Ty]>,
        init: &ast::NewInit,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // `new S { … }` -> `new[c] S<τ̄> { … }` and `new V(…)` -> `new[c] V<τ̄>(…)`, `c` the
        // `Alloc` capability §7 resolves
        let (exp_inner, exp_reg) = self.expected_box(expected);
        let (core_cap, cap_region, pending) = self.box_alloc(cap, exp_reg, span);

        let (lit_expr, lit_ty) = match init {
            ast::NewInit::Struct(fields) => self.lower_struct_lit(
                path,
                targs,
                fields,
                Some(cap_region.clone()),
                span,
                exp_inner.as_ref(),
            ),
            ast::NewInit::Variant(args) => {
                let vname = match path {
                    [id] => self.env.lookup_in_file(id.span.file, id),
                    _ => self.resolve_variant_path(path).map(|(_, v)| v),
                };
                let Some(vname) = vname.filter(|v| self.env.decls.is_variant(v)) else {
                    if path.iter().any(|s| self.env.report.ambiguous_at(s.span)) {
                        return self.error_node(span);
                    }
                    let last = path.last().expect("a `new` path");
                    let msg = format!("`{}` is not a variant", last.name);
                    self.err(SRule::Name, last.span, msg);
                    return self.error_node(span);
                };
                self.lower_variant_construct(
                    &vname,
                    targs,
                    None,
                    args.as_deref().unwrap_or(&[]),
                    args.is_none(),
                    Some(cap_region.clone()),
                    span,
                    exp_inner.as_ref(),
                )
            }
        };
        let lit_id = lit_expr.id;
        let (name, core_init) = match lit_expr.kind {
            ExprKind::StructLit(sname, _, fields) => (sname, NewInit::Struct(fields)),
            ExprKind::Call { callee, args, .. } => (callee, NewInit::Variant(Some(args))),
            ExprKind::Var(v) => (v, NewInit::Variant(None)),
            _ => return (lit_expr, ITy::Error),
        };
        let resolved_targs = self.per.targs_itys.remove(&lit_id).unwrap_or_default();
        let alloc = (core_cap, cap_region, pending);
        let init = (name, resolved_targs, core_init);
        self.finish_new(alloc, init, lit_ty, span, expected)
    }

    /// `Box::new(e)` -> `new[c] (e)`: `e`'s value moved into a box of its type, `c` the
    /// `Alloc` capability §7 resolves, as for `new S { … }`.
    pub(super) fn lower_box_new(
        &mut self,
        cap: Option<&CapArg>,
        arg: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (exp_inner, exp_reg) = self.expected_box(expected);
        let alloc = self.box_alloc(cap, exp_reg, span);
        let (value, ty) = self.lower_expr(arg, exp_inner.as_ref());
        let init = (String::new(), Vec::new(), NewInit::Value(Box::new(value)));
        self.finish_new(alloc, init, ty, span, expected)
    }

    /// An expected box type's contents and region, read as far as inference has them.
    fn expected_box(&mut self, expected: Option<&ITy>) -> (Option<ITy>, Option<IRegion>) {
        match expected.map(|t| self.infer.shallow_resolve(t)) {
            Some(ITy::Boxed(r, inner)) => {
                (Some((**inner).clone()), Some(self.infer.resolve_reg(r)))
            }
            _ => (None, None),
        }
    }

    /// The `new` boxing a value of type `ty` made by `init` (its name, type arguments and
    /// operands) through `alloc`, `box_alloc`'s answer.
    fn finish_new(
        &mut self,
        (cap, region, pending): (CapArg, IRegion, Option<PendingAlloc>),
        (name, targs, init): (String, Vec<(ITy, Span)>, NewInit),
        ty: ITy,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let box_ty = ITy::Boxed(region, Box::new(ty));
        self.unify_expected(expected, &box_ty);
        let resolved_box = self.infer.resolve(&box_ty);
        let kind = ExprKind::New {
            cap,
            name,
            targs: Vec::new(),
            init,
        };
        let expr = self.mk(kind, span, resolved_box.clone());
        self.per.targs_itys.insert(expr.id, targs);
        if let Some(p) = pending {
            self.per.pending_allocs.insert(expr.id, p);
        }
        (expr, resolved_box)
    }

    /// The `Alloc` a box allocated here takes, and the box's region (surface.md §7): `cap` when
    /// written; else the one serving the expected region `exp_reg`. With none expected yet and
    /// none serving the ambient region, the region is a variable, and the `Alloc` serving it is
    /// chosen at finalize (`PendingAlloc`), among those in scope here, once inference has
    /// settled where the value flows (S-Cap if none serves it).
    fn box_alloc(
        &mut self,
        cap: Option<&CapArg>,
        exp_reg: Option<IRegion>,
        span: Span,
    ) -> (CapArg, IRegion, Option<PendingAlloc>) {
        let ambient = self.caps.ambient_region().to_string();
        let serving: Vec<(String, CapArgKind)> = (self.caps.iter_live())
            .filter(|c| c.effect == ALLOC)
            .filter_map(|c| Some((c.region.clone()?, c.arg_kind.clone())))
            .collect();
        match (cap, exp_reg) {
            (Some(c), _) => (c.clone(), IRegion::Named(self.alloc_cap_region(c)), None),
            (None, Some(IRegion::Named(r))) => match self.resolve_alloc_cap(Some(&r), span) {
                Some((ca, reg)) => (ca, IRegion::Named(reg), None),
                None => (missing_cap(span), IRegion::Named(r), None),
            },
            (None, _) if serving.iter().any(|(r, _)| *r == ambient) => {
                let (ca, reg) = (self.resolve_alloc_cap(None, span)).expect("an ambient `Alloc`");
                (ca, IRegion::Named(reg), None)
            }
            (None, var) => {
                let rho = var.unwrap_or_else(|| self.infer.fresh_reg(&ambient));
                let pending = PendingAlloc {
                    region: rho.clone(),
                    serving,
                };
                (missing_cap(span), rho, Some(pending))
            }
        }
    }

    /// `dyn [mut] |…| …`, or a closure literal where a `Box<dyn …>` is expected (`written` is
    /// `None`): the closure boxed by `dyn[a] [mut] …`, `a` the `Alloc` `new` would take, `mut`
    /// as written, else as expected (surface.md §5).
    pub(super) fn lower_dyn(
        &mut self,
        written: Option<Mutability>,
        closure: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let exp = expected.map(|t| self.infer.shallow_resolve(t).clone());
        let (exp_reg, exp_mut, exp_holds, exp_fn) = match exp {
            Some(ITy::Dyn(r, m, h, f)) => {
                (Some(self.infer.resolve_reg(&r)), Some(m), Some(h), Some(*f))
            }
            _ => (None, None, None, None),
        };
        let mutability = written.or(exp_mut).unwrap_or(Mutability::Shared);
        // Whether it may hold a borrow is its expected type's, else none (R-Dyn clause 3).
        let holds = exp_holds.unwrap_or(DynHolds::Owned);
        let (cap, region, pending) = self.box_alloc(None, exp_reg, span);
        let ast::ExprKind::Closure {
            rparams,
            params,
            ret,
            row,
            body,
            moves,
        } = &closure.kind
        else {
            unreachable!("`dyn` boxes a closure literal")
        };
        let (core_closure, closure_ty) = self.lower_closure(
            rparams,
            params,
            ret.as_ref(),
            row,
            moves,
            body,
            closure.span,
            exp_fn.as_ref(),
        );
        let fn_ty = match closure_ty {
            ITy::Fn(rps, caps, ps, r, _, _) => ITy::Fn(rps, caps, ps, r, None, false),
            t => t,
        };
        let ty = ITy::Dyn(region, mutability, holds, Box::new(fn_ty));
        self.unify_expected(expected, &ty);
        let resolved = self.infer.resolve(&ty);
        let expr = self.mk(
            ExprKind::Dyn {
                cap,
                mutability,
                holds,
                closure: Box::new(core_closure),
            },
            span,
            resolved.clone(),
        );
        if let Some(p) = pending {
            self.per.pending_allocs.insert(expr.id, p);
        }
        (expr, resolved)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_variant_construct(
        &mut self,
        vname: &str,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        bare: bool,
        placed_region: Option<IRegion>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let Some((en_name, v_idx)) = self.env.decls.variant(vname).cloned() else {
            return self.error_node(span);
        };
        let ed = (self.env.decls.enum_decl(&en_name).expect("declared")).clone();
        let vdecl = ed.variants[v_idx].clone();

        let inst =
            self.instantiate_nominal(&en_name, &ed.tparams, targs, placed_region, span, expected);
        let mut core_args = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let f_exp = (vdecl.fields.get(i)).map(|(ft, _)| {
                self.infer
                    .resolve(&member_ty(ft, &inst.sub, inst.home.as_ref()))
            });
            let (ae, at) = self.lower_expr(a, f_exp.as_ref());
            if let Some(fe) = &f_exp {
                self.infer.unify(fe, &at);
            }
            core_args.push(ae);
        }

        let resolved_ty = self.infer.resolve(&inst.ty);
        let resolved_targs: Vec<(ITy, Span)> = (inst.targs.into_iter())
            .map(|(t, s)| (self.infer.resolve(&t), s))
            .collect();
        let core_caps = caps.map(|cs| cs.to_vec()).unwrap_or_default();

        // Nullary non-generic variant without `()` or `[]` emits `ExprKind::Var(vname)`
        if bare && resolved_targs.is_empty() && core_caps.is_empty() && core_args.is_empty() {
            self.typed(ExprKind::Var(vname.to_string()), span, resolved_ty)
        } else {
            let expr = self.mk(
                ExprKind::Call {
                    callee: vname.to_string(),
                    targs: Vec::new(),
                    caps: core_caps,
                    args: core_args,
                },
                span,
                resolved_ty.clone(),
            );
            self.per.targs_itys.insert(expr.id, resolved_targs);
            (expr, resolved_ty)
        }
    }

    /// The `Alloc` a `new` with an inferred region takes: the innermost one in scope at the `new`
    /// serving the region its box settled in (the ambient one when nothing fixed it).
    pub(super) fn settle_alloc(&mut self, p: PendingAlloc, span: Span) -> CapArg {
        let target = self.infer.finalize_reg(&p.region);
        match p.serving.into_iter().find(|(r, _)| *r == target) {
            Some((_, kind)) => CapArg { kind, span },
            None => {
                self.no_alloc(&target, span);
                missing_cap(span)
            }
        }
    }
}

/// The parts of a closure literal `|x̄| body`.
pub(super) struct ClosureLit<'e> {
    pub(super) rparams: &'e [ast::Ident],
    pub(super) params: &'e [ast::Param],
    pub(super) ret: Option<&'e ast::Ty>,
    pub(super) row: &'e [ast::RowAtom],
    pub(super) moves: &'e [(ast::Ident, Option<ast::Guard>)],
    pub(super) body: &'e ast::Expr,
}

/// One captured local while its body waits to settle: its surface name, field, placeholder,
/// form and type.
pub(super) struct PendingCapture {
    name: String,
    field: String,
    placeholder: String,
    mode: Mode,
    ty: ITy,
}

/// A closure literal at a closure-trait bound, lowered: a record `lower_fn_closure` fills and
/// `take_fn_closures` settles once the enclosing body is finished, its items emitted by
/// `close`.
pub(super) struct PendingClosure {
    pub(super) name: String,
    pub(super) trait_core: String,
    pub(super) tparams: Vec<TypeParam>,
    pub(super) captures: Vec<PendingCapture>,
    pub(super) home: Option<IRegion>,
    pub(super) params: Vec<(Param, ITy)>,
    pub(super) args: Vec<ITy>,
    pub(super) body: Block,
    pub(super) span: Span,
    /// The capabilities of its associated row, and its own stand-in's (design decision 74).
    pub(super) caps: Vec<CapParam>,
}

impl BodyLowerer<'_> {
    /// Undoes the closure literals lowered after the first `keep` (a `peek`'s rollback): their
    /// structs and impls are forgotten and their names reused (`LowerMark`), so the literal
    /// lowered again where it is used is the only one, settled with its own nodes.
    pub(super) fn drop_fn_closures(&mut self, keep: usize) {
        let dropped = (self.fn_closures.drain(keep..)).map(|p| (p.name, p.trait_core));
        self.env.decls.retract_closures(dropped);
    }

    /// Reports a name a closure's parameter pattern binds that another of its `params` has too:
    /// `body` opens with one `let` a pattern (`|p| e`, surface.md §5), which would shadow it. Two
    /// plain parameters of one name are Core W's W-Name.
    fn report_shared_binders(&mut self, params: &[ast::Param], body: &ast::Expr) {
        let ast::ExprKind::Block(b) = &body.kind else {
            return;
        };
        let mut seen: HashSet<&str> = params.iter().map(|p| p.name.name.as_str()).collect();
        for s in &b.stmts {
            let ast::Stmt::LetPat { pattern, init, .. } = s else {
                return;
            };
            if !matches!(&init.kind, ast::ExprKind::Name(n) if n.name.starts_with("__arg")) {
                return;
            }
            let mut own = Vec::new();
            pattern.binders(&mut own);
            // A variant's name binds nothing.
            own.retain(|b| {
                let item = self.env.lookup_in_file(b.span.file, b);
                !item.is_some_and(|c| self.env.decls.is_variant(&c))
            });
            for b in &own {
                if seen.contains(b.name.as_str()) {
                    let msg = format!("`{}` is bound by two parameters of one closure", b.name);
                    self.err(SRule::Match, b.span, msg);
                }
            }
            seen.extend(own.iter().map(|b| b.name.as_str()));
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_closure(
        &mut self,
        rparams: &[ast::Ident],
        params: &[ast::Param],
        ret: Option<&ast::Ty>,
        row: &[ast::RowAtom],
        moves: &[(ast::Ident, Option<ast::Guard>)],
        body: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let exp_resolved = expected.map(|t| self.infer.shallow_resolve(t));
        let (exp_rps, exp_caps, exp_pts, exp_ret) = match &exp_resolved {
            Some(ITy::Fn(rps, caps, pts, r, _, _)) => (
                Some(rps.clone()),
                Some(caps.clone()),
                Some(pts.clone()),
                Some((**r).clone()),
            ),
            _ => (None, None, None, None),
        };

        let mut core_rparams = Vec::new();
        let mut taken = HashSet::new();
        for rp in rparams {
            taken.insert(rp.name.clone());
            core_rparams.push(rp.name.clone());
        }
        for p in params {
            taken.insert(p.name.name.clone());
        }
        self.report_shared_binders(params, body);

        let mut cap_binders: Vec<Option<Span>> = Vec::new();
        let mut icaps: Vec<ICapParam> = if !row.is_empty() {
            let region = |n: &str| region_core_name(&self.locals, &self.caps, n);
            let sc = TyScope::new(&self.tparams)
                .with_self(self.self_ty.as_ref())
                .with_regions(&region);
            let (cs, _) = lower_row(self.env, row, sc, &mut taken, RowSite::Closure);
            cap_binders = cs.iter().map(|c| c.binder).collect();
            cs.iter().map(ICapParam::from_cap_param).collect()
        } else {
            exp_caps.unwrap_or_default()
        };
        if core_rparams.is_empty()
            && let Some(erps) = &exp_rps
        {
            core_rparams.clone_from(erps);
        }

        let mut core_params = Vec::new();
        let mut param_tys = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let exp_pt = exp_pts.as_ref().and_then(|pts| pts.get(i));
            let pty = match &p.ty {
                // A written `&[T]` where the expected type binds the region it elides takes
                // that binder (`lower_fn_ty`): the literal is as general as its type.
                Some(t) => match (&exp_rps, exp_pt) {
                    (Some(erps), Some(et))
                        if rparams.is_empty() && matches!(t.kind, ast::TyKind::Borrow { .. }) =>
                    {
                        match elided_binder(erps, et) {
                            Some(b) => ITy::from_ty(&self.lower_written_ty_in(t, Some(&b))),
                            None => self.lower_ity(t),
                        }
                    }
                    _ => self.lower_ity(t),
                },
                None => match exp_pt {
                    Some(et) => et.clone(),
                    None => self.infer.fresh_var(p.span, true),
                },
            };
            if let Some(et) = exp_pts.as_ref().and_then(|pts| pts.get(i)) {
                self.infer.unify(et, &pty);
            }
            let resolved_pty = self.infer.resolve(&pty);
            param_tys.push(resolved_pty);
            core_params.push(Param {
                name: p.name.name.clone(),
                ty: Ty::Unit,
                held: false,
                keep: false,
                group: None,
                mutable: false,
                out: p.out,
                span: p.span,
                ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
            });
        }

        let ret_ty = match ret {
            Some(t) => self.lower_ity(t),
            None => match &exp_ret {
                Some(er) => er.clone(),
                None => self.infer.fresh_var(span, true),
            },
        };
        if let Some(er) = &exp_ret {
            self.infer.unify(er, &ret_ty);
        }

        // A `move(…)` list names outer locals; its guards are written where the literal is,
        // and run in the task before its body (core.md R-Held clauses 4, 9).
        let core_moves: Vec<Moved> = moves
            .iter()
            .map(|(id, g)| {
                let guard = g.as_ref().map(|g| match g {
                    ast::Guard::Block(b) => {
                        let saved_moved = self.caps.moved();
                        let (gb, _) = self.lower_block(b, Some(&ITy::Unit));
                        self.caps.restore(saved_moved);
                        Guard::Block(gb)
                    }
                    ast::Guard::Canonical(c) => Guard::Canonical(self.var_name(c), c.span),
                });
                Moved {
                    name: self.var_name(id),
                    span: id.span,
                    guard,
                }
            })
            .collect();
        let prev_ret = std::mem::replace(&mut self.ret_ty, ret_ty.clone());
        let prev_in_closure = std::mem::replace(&mut self.in_closure, true);
        let saved_loops = std::mem::take(&mut self.loops);
        // A closure's capabilities come from its own row or expected type, not the function's.
        let fn_row = self.fn_row.take();
        let outer_unit = self.closure_unit.replace(span);
        let surface: Vec<String> = icaps.iter().map(|c| c.name.clone()).collect();
        for c in &mut icaps {
            c.name = self.unshadowed_cap(&c.name);
        }
        self.push_scope();
        self.caps
            .bind_icap_params(self.env, &icaps, &surface, &cap_binders);
        let twice = super::listed_twice(params.iter().map(|p| p.name.name.as_str()));
        for ((p, pt), cp) in params.iter().zip(&param_tys).zip(&mut core_params) {
            let (name, at) = (&p.name.name, Some(p.name.span));
            cp.name = self.bind_listed_param(&twice, name, at, pt.clone());
        }

        let (core_body, body_ty) = match &body.kind {
            ast::ExprKind::Block(b) => self.lower_block_in_current_scope(b, Some(&ret_ty)),
            _ => {
                let (be, bt) = self.lower_scoped(body, Some(&ret_ty));
                let b = self.mk_block(Vec::new(), Some(Box::new(be)), body.span, body.span);
                (b, bt)
            }
        };
        self.infer.unify(&ret_ty, &body_ty);
        self.settle_open_option_tries();
        self.pop_scope();
        for m in &core_moves {
            self.caps.mark_moved(&m.name);
        }
        self.loops = saved_loops;
        self.fn_row = fn_row;
        self.closure_unit = outer_unit;
        self.ret_ty = prev_ret;
        self.in_closure = prev_in_closure;

        for c in &mut icaps {
            for (t, _) in &mut c.effect_args {
                *t = self.infer.resolve(t);
            }
        }
        for pt in &mut param_tys {
            *pt = self.infer.resolve(pt);
        }
        let resolved_ret = self.infer.resolve(&ret_ty);
        let fn_ty = ITy::Fn(
            core_rparams.clone(),
            icaps.clone(),
            param_tys.clone(),
            Box::new(resolved_ret.clone()),
            None,
            true,
        );
        self.unify_expected(expected, &fn_ty);
        let core_caps = icaps
            .iter()
            .map(|c| crate::syntax::CapParam {
                name: c.name.clone(),
                effect: c.effect.clone(),
                region: c.region.as_ref().map(|r| self.infer.finalize_reg(r)),
                bound: c.bound.clone(),
                span: c.span,
                binder: None,
                effect_args: Vec::new(),
                reserve: false,
            })
            .collect();
        let expr = self.mk(
            ExprKind::Closure {
                rparams: core_rparams,
                caps: core_caps,
                params: core_params,
                ret: Ty::Unit,
                body: core_body,
                moves: core_moves,
            },
            span,
            fn_ty.clone(),
        );
        self.per
            .closure_itys
            .insert(expr.id, (icaps, param_tys, resolved_ret));
        (expr, fn_ty)
    }

    /// A closure literal at a closure-trait bound `FnK<Ā, R>` (surface.md §5, decision 4078):
    /// the struct `Clo__N<T̄>` of its captures, `T̄` the enclosing item's type parameters they and
    /// the trait's arguments name, with a canonical impl whose `call` is the body (both emitted
    /// by `close`), and the value `Clo__N { … }`. The body is lowered here with no
    /// capability in scope and each enclosing local named by a placeholder; its uses decide
    /// each capture's form (`closure::Mode`).
    pub(super) fn lower_fn_closure(
        &mut self,
        bound: FnBound,
        lit: ClosureLit<'_>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (ret_ty, arg_tys) = bound.args.split_last().expect("a closure trait has `R`");
        let trait_name = format!("Fn{}", arg_tys.len());
        if !lit.rparams.is_empty() || !lit.row.is_empty() || !lit.moves.is_empty() {
            let msg = format!(
                "a closure passed for an `{trait_name}` bound writes no region parameters, row or `move(…)` list; {NOTE}"
            );
            self.err(SRule::Type, span, msg);
        }
        if lit.params.len() != arg_tys.len() {
            let msg = format!(
                "this closure takes {} parameters; the bound `{trait_name}` takes {}",
                lit.params.len(),
                arg_tys.len()
            );
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        let mut param_tys = Vec::new();
        for (p, a) in lit.params.iter().zip(arg_tys) {
            if let Some(t) = &p.ty {
                let written = self.lower_ity(t);
                if !self.infer.unify(a, &written) {
                    let msg = format!(
                        "this parameter is written `{}`, but the bound `{trait_name}` passes it `{}`",
                        self.infer.zonk_lossy(&written),
                        self.infer.zonk_lossy(a)
                    );
                    self.err(SRule::Type, t.span, msg);
                }
            }
            param_tys.push(a.clone());
        }
        if let Some(t) = lit.ret {
            let written = self.lower_ity(t);
            if !self.infer.unify(ret_ty, &written) {
                let msg = format!(
                    "this closure's result is written `{}`, but the bound `{trait_name}` wants `{}`",
                    self.infer.zonk_lossy(&written),
                    self.infer.zonk_lossy(ret_ty)
                );
                self.err(SRule::Type, t.span, msg);
            }
        }

        // The enclosing locals, innermost binding of each name, and what the body sees instead.
        let mut visible: HashMap<String, Local> = HashMap::new();
        for scope in &self.locals {
            visible.extend(scope.iter().map(|(n, l)| (n.clone(), l.clone())));
        }
        let errors = self.errors.len();
        let caps = std::mem::replace(&mut self.caps, CapScope::new());
        // A closure trait with an associated row: the body may perform the effects in scope,
        // each through a capability of its own its puller supplies (design decision 74).
        let assoc = self.env.rows.has_row(&bound.trait_core);
        let mut row_scope = match assoc {
            true => self.closure_row_scope(&caps),
            false => Vec::new(),
        };
        let hidden: Vec<String> = (caps.iter_live())
            .filter_map(|c| c.name.clone())
            .filter(|n| assoc && !n.starts_with("__"))
            .collect();
        let outer_hidden = std::mem::replace(&mut self.closure_hidden, hidden);
        let start = self.expr_itys.len() as u32;
        let fn_row = self.fn_row.take();
        let outer_unit = self.closure_unit.replace(span);
        let clause_ctx = self.clause_ctx.take();
        let loops = std::mem::take(&mut self.loops);
        let outer_ret = std::mem::replace(&mut self.ret_ty, ret_ty.clone());
        let outer_in_closure = std::mem::replace(&mut self.in_closure, true);
        self.push_scope();
        let mut placeholders: HashMap<String, (String, String, ITy)> = HashMap::new();
        for (name, l) in visible {
            let ph = format!("{}{}", closure::PLACEHOLDER, l.core);
            placeholders.insert(ph.clone(), (name.clone(), l.core.clone(), l.ty.clone()));
            let shadow = Local { core: ph, ..l };
            self.locals.last_mut().expect("scope").insert(name, shadow);
        }
        let mut params = Vec::new();
        let twice = super::listed_twice(lit.params.iter().map(|p| p.name.name.as_str()));
        for (p, t) in lit.params.iter().zip(&param_tys) {
            let (name, at) = (&p.name.name, Some(p.name.span));
            let core = self.bind_listed_param(&twice, name, at, t.clone());
            let param = Param {
                name: core,
                ty: Ty::Unit,
                held: false,
                keep: false,
                group: None,
                mutable: false,
                out: false,
                span: p.span,
                ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
            };
            params.push((param, t.clone()));
        }
        let body = lit.body;
        let (block, body_ty) = match &body.kind {
            ast::ExprKind::Block(b) => self.lower_block_in_current_scope(b, Some(ret_ty)),
            _ => {
                let (be, bt) = self.lower_scoped(body, Some(ret_ty));
                let b = self.mk_block(Vec::new(), Some(Box::new(be)), body.span, body.span);
                (b, bt)
            }
        };
        if !self.infer.unify(ret_ty, &body_ty) {
            self.in_place_step(&trait_name, arg_tys, ret_ty, &body_ty, body.span);
        }
        self.settle_open_option_tries();
        let mut used = std::collections::HashSet::new();
        super::super::rows::caps_used(&block, &mut used);
        used.extend(self.deferred_caps_since(start));
        self.closure_drop_free(&block, &param_tys, &mut row_scope, &mut used);
        let row_caps: Vec<CapParam> = (row_scope.into_iter())
            .filter(|(syn, _)| used.contains(syn))
            .map(|(syn, effect)| {
                // A message names it by its effect, as a copy's (`rows::instantiate`).
                self.cap_names.push((syn.clone(), effect.clone()));
                CapParam {
                    name: syn,
                    effect,
                    region: None,
                    bound: Default::default(),
                    span,
                    binder: None,
                    effect_args: Vec::new(),
                    reserve: false,
                }
            })
            .collect();
        self.pop_scope();
        self.ret_ty = outer_ret;
        self.in_closure = outer_in_closure;
        self.loops = loops;
        self.clause_ctx = clause_ctx;
        self.fn_row = fn_row;
        self.closure_unit = outer_unit;
        self.caps = caps;
        self.closure_hidden = outer_hidden;
        self.note_closure_errors(errors);

        let uses = closure::uses(&block, &|x| placeholders.contains_key(x), &|id| {
            self.copied(self.ity(id))
        });
        for at in &uses.selfs {
            let msg =
                format!("a closure passed for an `{trait_name}` bound cannot name `self`; {NOTE}");
            self.err(SRule::Type, *at, msg);
        }
        let mut captures = Vec::new();
        for ph in &uses.order {
            let (name, core, ty) = placeholders[ph].clone();
            let u = &uses.of[ph];
            if let Some(at) = u.moved {
                let msg = format!(
                    "this moves the captured `{name}`: a closure passed for an `{trait_name}` bound copies or borrows what it captures, never moves it (there is no `FnOnce`)"
                );
                self.err(SRule::Type, at, msg);
            }
            let mode = match (u.written, self.copied(&ty)) {
                (true, _) => Mode::Mut,
                (false, true) => Mode::Copy,
                (false, false) => Mode::Shared,
            };
            captures.push(PendingCapture {
                name,
                field: core,
                placeholder: ph.clone(),
                mode,
                ty,
            });
        }
        let home = self.capture_home(&captures, span);

        // The struct is generic in what its fields, the trait's arguments and its body name: a
        // type parameter only the body names (`T::tick(y)`, `let z: Option<T> = None`) is one
        // its impl's clause names, so its row is the impl's parameter's, not a fixed effect.
        let mut named = Vec::new();
        let mut open = false;
        let body = (self.expr_itys[start as usize..].iter()).chain(
            (self.per.targs_itys.iter())
                .filter(|(id, _)| id.local >= start)
                .flat_map(|(_, ts)| ts.iter().map(|(t, _)| t)),
        );
        let fields = captures.iter().map(|c| &c.ty);
        for t in fields.chain(&bound.args).chain(body) {
            self.ity_params(t, &mut named, &mut open);
        }
        if open {
            named = TypeParam::types(&self.tparam_decls)
                .map(|tp| tp.name.clone())
                .collect();
        }
        let tparams = closure::struct_tparams(&self.tparam_decls, &named);
        self.next_c += 1;
        // Uppercase, as Core W parses a struct literal; no surface name holds `__`.
        let name = format!("{CLOSURE_STRUCT}{}_{}", self.item_id.0, self.next_c);
        // A message names its type as Rust's do (decision 4537), and its impl's handler as an
        // `impl` is written.
        self.env
            .records
            .local(name.clone(), "{closure}".to_string());
        let handler_name = format!("{}__{name}", bound.trait_core);
        self.env.records.local(
            handler_name.clone(),
            format!("impl {trait_name} for {{closure}}"),
        );
        let (settled, home_name) = self.settle_captures(&captures, home.as_ref());
        let decl = Closure::struct_decl(&name, &tparams, &settled, span);
        self.env.decls.declare_struct(name.clone(), Arc::new(decl));
        let trait_args = (bound.args.iter())
            .map(|t| self.infer.zonk(t).unwrap_or(Ty::Error))
            .collect();
        let info = TraitImplInfo {
            handler_name,
            target_ty: Closure::self_ty(&name, &tparams, home_name.is_some()),
            tparams: tparams.clone(),
            trait_args,
            span,
            unwritten: false,
        };
        (self.env.decls.impls_mut(bound.trait_core.clone())).push(info);
        let mut row_caps = row_caps;
        if assoc {
            let target = Closure::self_ty(&name, &tparams, home_name.is_some());
            self.closure_row_impl(
                &bound.trait_core,
                &name,
                target,
                &tparams,
                &mut row_caps,
                span,
            );
        }

        let targs: Vec<(ITy, Span)> = (TypeParam::types(&tparams))
            .map(|tp| (ITy::Param(tp.name.clone()), span))
            .collect();
        let ty = ITy::Named(
            name.clone(),
            home.clone(),
            targs.iter().map(|(t, _)| t.clone()).collect(),
        );
        let mut fields = Vec::new();
        for c in &captures {
            let var = self.mk(ExprKind::Var(c.field.clone()), span, c.ty.clone());
            let value = match c.mode {
                Mode::Copy => var,
                Mode::Shared | Mode::Mut => {
                    let m = match c.mode {
                        Mode::Mut => Mutability::Mut,
                        Mode::Copy | Mode::Shared => Mutability::Shared,
                    };
                    let bty = ITy::Borrow(m, Box::new(c.ty.clone()), None);
                    self.mk(ExprKind::Borrow(m, Box::new(var)), span, bty)
                }
            };
            fields.push(FieldInit {
                name: c.field.clone(),
                span,
                value,
            });
        }
        let expr = self.mk(
            ExprKind::StructLit(name.clone(), Vec::new(), fields),
            span,
            ty.clone(),
        );
        self.per.targs_itys.insert(expr.id, targs);
        self.unify_expected(expected, &ty);
        self.fn_closures.push(PendingClosure {
            name,
            trait_core: bound.trait_core,
            tparams,
            captures,
            home,
            params,
            args: bound.args,
            body: block,
            span,
            caps: row_caps,
        });
        (expr, ty)
    }

    /// A closure at bound `trait_name`, whose arguments are `args` and result `ret`, answered
    /// `body_ty`: where the bound takes two arguments, the first `&mut B`, and wants `Unit` or
    /// `Result<Unit, X>`, and the body answers the next accumulator (`B`, or for `try_fold`'s
    /// shape `Option<B>` or `Result<B, _>`), the closure is a step written as Rust's `fold` and
    /// `try_fold` take it, and `S-Type` names the in-place shape std's take (std/iter.weir
    /// `fold`, decision 10544). Any other mismatch is the checker's `W-Type`.
    fn in_place_step(
        &mut self,
        trait_name: &str,
        args: &[ITy],
        ret: &ITy,
        body_ty: &ITy,
        at: Span,
    ) {
        let [first, _] = args else { return };
        let ITy::Borrow(Mutability::Mut, acc, _) = self.infer.resolve(first) else {
            return;
        };
        let want = self.infer.resolve(ret);
        let got = self.infer.resolve(body_ty);
        let (shape, want) = match &want {
            ITy::Unit if self.answers(&got, &acc) => ("`|acc, x| { *acc = … }`", "Unit".into()),
            ITy::Named(n, _, a) if n == "Result" && matches!(&a[..], [ITy::Unit, _]) => {
                let next = match &got {
                    ITy::Named(g, _, ga) if g == "Option" || g == "Result" => ga[0].clone(),
                    _ => got.clone(),
                };
                if !self.answers(&next, &acc) {
                    return;
                }
                let err = match self.infer.resolve(&a[1]) {
                    ITy::Var(_) => "_".to_string(),
                    e => self.infer.zonk_lossy(&e).to_string(),
                };
                let shape = "`|acc, x| { *acc = …; Ok(()) }`, or a `for` loop with `?`";
                (shape, format!("Result<Unit, {err}>"))
            }
            _ => return,
        };
        let msg = format!(
            "this step answers the next accumulator, and its bound `{trait_name}` wants `{want}`: it is passed its accumulator by `&mut` to write in place, as std's `fold`, `try_fold` and `reduce` take their step; write {shape}"
        );
        self.err(SRule::Type, at, msg);
    }

    /// Whether a body answering `t` (or a borrow of it, as `a +% x` with `a: &mut B` types)
    /// answers an accumulator of type `acc`; the inference table is left as it was.
    fn answers(&mut self, t: &ITy, acc: &ITy) -> bool {
        let t = match t {
            ITy::Borrow(_, inner, _) => inner.as_ref(),
            t => t,
        };
        let snap = self.infer.snapshot();
        let same = self.infer.unify_up_to_regions(t, acc);
        self.infer.rollback_to(snap);
        same
    }

    /// Whether a value of type `t` is `copy`, an unsettled integer literal's included.
    fn copied(&self, t: &ITy) -> bool {
        self.infer.is_literal(t) || self.ity_is_copy(t)
    }

    /// The region a closure literal's struct is homed in (R-Home): the one its captures' types
    /// name besides `heap`, which its fields then name `home`; `None` when they name none. A
    /// struct has one home, so captures in two regions are `S-Type`.
    fn capture_home(&mut self, captures: &[PendingCapture], span: Span) -> Option<IRegion> {
        let found = std::cell::RefCell::new(Vec::new());
        for c in captures {
            let ty = self.infer.resolve(&c.ty);
            ty.map_regions(&|r| {
                found.borrow_mut().push((r.clone(), c.name.clone()));
                r.clone()
            });
        }
        let heap = IRegion::Named(HEAP.to_string());
        let found: Vec<(IRegion, String)> = (found.into_inner().into_iter())
            .filter(|(r, _)| self.infer.resolve_reg(r) != heap)
            .collect();
        let ((home, first), rest) = found.split_first()?;
        if let Some((r, other)) = rest.iter().find(|(r, _)| !self.infer.unify_reg(home, r)) {
            let region = |r: &IRegion| match self.infer.finalize_reg(r) {
                n if n == crate::syntax::AMBIENT => "the function's own region".to_string(),
                n => format!("region `{n}`"),
            };
            let (a, b) = (region(home), region(r));
            let msg = format!(
                "this closure captures `{first}`, which lives in {a}, and `{other}`, in {b}; a closure's captures share one region, its home (R-Home)"
            );
            self.err(SRule::Type, span, msg);
        }
        Some(home.clone())
    }

    /// `captures` as the struct's fields hold them, settled, with region `home` written
    /// `home`; and that region's name.
    pub(super) fn settle_captures(
        &self,
        captures: &[PendingCapture],
        home: Option<&IRegion>,
    ) -> (Vec<Capture>, Option<String>) {
        let home = home.map(|h| self.infer.finalize_reg(h));
        let settled = (captures.iter())
            .map(|c| {
                let ty = self.infer.zonk_lossy(&c.ty);
                Capture {
                    field: c.field.clone(),
                    placeholder: c.placeholder.clone(),
                    mode: c.mode,
                    ty: match &home {
                        Some(h) => ty.subst_region(h, HOME),
                        None => ty,
                    },
                }
            })
            .collect();
        (settled, home)
    }

    /// The type parameters `t` names, settled as far as inference has; `open` when a variable
    /// is still unsolved (an integer literal's settles to a scalar).
    fn ity_params(&self, t: &ITy, out: &mut Vec<String>, open: &mut bool) {
        match self.infer.shallow_resolve(t) {
            ITy::Param(p) => {
                if !out.contains(p) {
                    out.push(p.clone());
                }
            }
            v @ ITy::Var(_) => *open |= !self.infer.is_literal(v),
            r => {
                r.any_child(|c| {
                    self.ity_params(c, out, open);
                    false
                });
            }
        }
    }

    /// Binds, for a closure body at a trait with an associated row, one capability per effect
    /// `outer` has in scope that an associated row may hold: not an effect at other than its
    /// defaults (R-Canon clause 2), which a trait always is (its `Self` has none), nor one whose
    /// ops lend. An `Alloc` or `Free` serves the closure's own `_`, which an installation binds
    /// to the region its puller's capability serves (R-Canon clause 8). Each, with its effect,
    /// as the clause's capability parameter when the body uses it.
    fn closure_row_scope(&mut self, outer: &CapScope) -> Vec<(String, String)> {
        let mut out: Vec<(String, String)> = Vec::new();
        for c in outer.iter_live() {
            let effect = c.effect.name().to_string();
            let lends = (self.env.decls.effect(&effect))
                .is_some_and(|ed| ed.ops.iter().any(|o| matches!(o.ret, Ty::Borrow(..))));
            if lends
                || c.args != self.env.decls.effect_iargs(&effect, Vec::new())
                || out.iter().any(|(_, e)| *e == effect)
            {
                continue;
            }
            debug_assert!(
                !self.env.decls.is_trait(&effect),
                "trait capability `{effect}` at its defaults"
            );
            let syn = format!("__cr_{}", effect.replace("__", "_"));
            let region = matches!(c.effect, CapEffect::Root(r) if r.serves_region())
                .then(|| AMBIENT.to_string());
            self.caps.bind(
                self.env,
                CapEntry {
                    arg_kind: CapArgKind::Name(syn.clone()),
                    name: Some(syn.clone()),
                    effect: c.effect.clone(),
                    args: c.args.clone(),
                    region,
                    owner_local: None,
                    binder: None,
                },
            );
            out.push((syn, effect));
        }
        out
    }

    /// Adds `Free` to a closure body's row when the body binds a value whose destruction may
    /// free (`ty_may_free`), or whose type is not settled at the literal (a later argument may
    /// make it a `String`), and its row holds no `Alloc`: the implicit drops, elaborated after
    /// the row is settled, take it as the innermost `Free` in scope (R-DropRow clause 9). The
    /// `Free` is `row`'s, or a fresh one where the scope at the literal holds an `Alloc` only.
    fn closure_drop_free(
        &self,
        block: &Block,
        param_tys: &[ITy],
        row: &mut Vec<(String, String)>,
        used: &mut std::collections::HashSet<String>,
    ) {
        let (alloc, free) = (RootEffect::Alloc.name(), RootEffect::Free.name());
        let serving = |e: &str| row.iter().find(|(_, x)| x == e).map(|(s, _)| s.clone());
        let (held_free, held_alloc) = (serving(free), serving(alloc));
        if held_free.is_none() && held_alloc.is_none()
            || held_alloc.is_some_and(|a| used.contains(&a))
        {
            return;
        }
        let mut tys: Vec<&ITy> = param_tys.iter().collect();
        crate::check::walk_block(block, &mut |e: &Expr| {
            if let ExprKind::Var(x) = &e.kind
                && !x.starts_with(closure::PLACEHOLDER)
            {
                tys.push(self.ity(e.id));
            }
        });
        let mut seen = Vec::new();
        let frees = tys.into_iter().any(|t| {
            let mut open = false;
            self.ity_params(t, &mut Vec::new(), &mut open);
            open || self.ty_may_free(&self.infer.zonk_lossy(t), &mut seen)
        });
        if !frees {
            return;
        }
        match held_free {
            Some(f) => {
                used.insert(f);
            }
            None => {
                let syn = format!("__cr_{free}");
                used.insert(syn.clone());
                row.push((syn, free.to_string()));
            }
        }
    }

    /// Whether destroying a value of type `t` may free: it is or holds a box, `Rc`, boxed
    /// closure or region owner, or a struct whose `drop` block takes an `Alloc` or `Free`, or a
    /// type parameter with a `drops` bound. Type arguments count as held, so a `copy`
    /// declaration (`Option`, `copy` when its argument is) frees what its arguments free.
    /// `seen` holds the declarations on the walk, so a recursive type ends.
    fn ty_may_free(&self, t: &Ty, seen: &mut Vec<String>) -> bool {
        match t {
            Ty::Boxed(..) | Ty::Rc(..) | Ty::Dyn(..) | Ty::Owner(..) => true,
            Ty::Array(_, t) | Ty::Atomic(t) | Ty::Mutex(t) => self.ty_may_free(t, seen),
            Ty::Param(p) => (self.tparam_decls.iter())
                .any(|tp| tp.name == *p && tp.bound.drops.as_ref().is_some_and(|d| !d.is_empty())),
            Ty::Named(n, _, args) => {
                if seen.iter().any(|s| s == n) {
                    return false;
                }
                seen.push(n.to_string());
                let fields: Vec<&Ty> =
                    match (self.env.decls.struct_decl(n), self.env.decls.enum_decl(n)) {
                        (Some(s), _) => {
                            let glue = (self.env.decls.drop_caps(n).into_iter().flatten())
                                .any(|c| Env::is_region_effect(&c.effect));
                            if glue {
                                return true;
                            }
                            s.fields.iter().map(|f| &f.ty).collect()
                        }
                        (None, Some(e)) => (e.variants.iter())
                            .flat_map(|v| v.fields.iter().map(|(t, _)| t))
                            .collect(),
                        (None, None) => Vec::new(),
                    };
                (args.iter().chain(fields)).any(|t| self.ty_may_free(t, seen))
            }
            _ => false,
        }
    }

    /// Registers closure `name`'s impl of `trait_core` (its struct `target` over `tparams`):
    /// its row, the effects `caps` give, each stand-in of the enclosing item's a parameter's
    /// row; `caps` gains the impl's own stand-in, which lets a copy take any wider row.
    fn closure_row_impl(
        &mut self,
        trait_core: &str,
        name: &str,
        target: Ty,
        tparams: &[TypeParam],
        caps: &mut Vec<CapParam>,
        span: Span,
    ) {
        let handler = format!("{trait_core}__{name}");
        let env = &mut *self.env;
        let own = env.rows.closure_stand_in(&mut env.decls, &handler);
        let cur = self.env.rows.current().clone();
        let mut fixed = Vec::new();
        let mut params: Vec<(String, String)> = Vec::new();
        let mut env0 = HashMap::new();
        for c in caps.iter() {
            let of: Vec<&String> = (cur.rows.iter())
                .filter(|(p, r)| r.contains(&c.effect) && tparams.iter().any(|tp| tp.name == **p))
                .map(|(p, _)| p)
                .collect();
            if of.is_empty() {
                fixed.push(c.effect.clone());
            }
            for p in of {
                if !params.iter().any(|(q, _)| q == p) {
                    params.push((p.clone(), cur.traits[p].clone()));
                    env0.insert(p.clone(), cur.rows[p].clone());
                }
            }
        }
        caps.push(CapParam {
            name: "__row".to_string(),
            effect: own.clone(),
            region: None,
            bound: Default::default(),
            span,
            binder: None,
            effect_args: Vec::new(),
            reserve: false,
        });
        let imp = RowImpl {
            handler,
            target,
            tparams: tparams.to_vec(),
            fixed: norm(fixed),
            params,
            env0,
            own,
            closure: true,
        };
        self.env.rows.add_impl(trait_core.to_string(), imp);
    }

    /// Ends each `S-Cap` reported since `from`, inside a closure-trait literal's body, with
    /// why no capability reaches it.
    pub(super) fn note_closure_errors(&mut self, from: usize) {
        for e in &mut self.errors[from..] {
            if e.rule == SRule::Cap && !e.msg.ends_with(NOTE) {
                e.msg.push_str("; ");
                e.msg.push_str(NOTE);
            }
        }
    }
}
