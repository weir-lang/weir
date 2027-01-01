//! Struct literals, variants, `new`, field projections, and closure literals at closure-trait
//! bounds, which are struct literals too (surface.md §5, §7).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::apply::FnBound;
use super::resolve::{ALLOC, missing_cap};
use super::{BodyLowerer, Local, PlaceUse, const_path, region_core_name};
use crate::prelude::HEAP;
use crate::surface::SRule;
use crate::surface::lower::caps::{CapEffect, CapEntry, CapFrom, CapScope};
use crate::surface::lower::closure::{self, Capture, Closure, Mode, NOTE, Outside};
use crate::surface::lower::env::rows::{RowImpl, norm};
use crate::surface::lower::env::{Env, Made, TraitImplInfo, first_index, subst_for};
use crate::surface::lower::ity::{ICapParam, IRegion, ISubst, ITy, member_ty};
use crate::surface::lower::ty::{RowSite, TyScope, lower_row};
use crate::surface::nav::Target;
use crate::surface::read::ast;
use crate::syntax::{
    AMBIENT, Block, CapArg, CapArgKind, CapParam, Destr, DynHolds, Expr, ExprKind, FieldInit,
    Guard, HOME, IntTy, MatchArm, MatchMode, Moved, Mutability, NewInit, Param, ParamSort, Span,
    Stmt, StructDecl, Ty, TypeParam, VariantPat,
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
    /// struct's constructors. Whether it was reported.
    fn check_literal_vis(
        &mut self,
        sname: &str,
        at: &ast::Ident,
        fields: &[ast::FieldInit],
    ) -> bool {
        let Some(vis) = self.env.scope.hidden_fields(sname, at.span.file).cloned() else {
            return false;
        };
        let mut named = false;
        for fi in fields {
            named |= self.env.check_field_vis(sname, &fi.name.name, fi.name.span);
        }
        if named {
            return true;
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
        true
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
        let init = ast::FieldInits { fields, base: None };
        self.lower_struct_lit(path, targs, &init, None, span, expected)
    }

    /// `S { f: e, …, ..base }`, `S` a struct, or `V { f: e, … }`, `V` a variant with named fields
    /// (surface.md §5).
    pub(super) fn lower_struct_lit(
        &mut self,
        path: &[ast::Ident],
        targs: Option<&[ast::Ty]>,
        init: &ast::FieldInits,
        placed_region: Option<IRegion>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let fields = &init.fields;
        let self_struct = match path {
            [one] if one.name == "Self" => self.self_struct().map(|name| ast::Ident {
                name,
                span: one.span,
            }),
            _ => None,
        };
        let Some(ident) = self_struct.or_else(|| self.resolve_item_path(path)) else {
            return self.error_node(span);
        };
        let sname = ident.name.clone();
        if self.env.decls.is_variant(&sname) {
            let targs = (targs, placed_region);
            return self.lower_named_variant(&ident, targs, init, span, expected);
        }
        let Some(sd) = self.env.decls.struct_decl(&sname).cloned() else {
            if path.iter().any(|s| self.env.report.ambiguous_at(s.span)) {
                return self.error_node(span);
            }
            let hint = self.env.variant_hint(path);
            let msg = format!("unknown struct or variant `{sname}`{hint}");
            match path {
                [one] if self.env.has_import(one) => self.env.unresolved(one, msg),
                _ => self.err(SRule::Name, ident.span, msg),
            }
            return self.error_node(span);
        };
        let hidden = self.check_literal_vis(&sname, &ident, fields);

        let inst =
            self.instantiate_nominal(&sname, &sd.tparams, targs, placed_region, span, expected);
        let mut core_fields = Vec::with_capacity(sd.fields.len());
        let field_ix = first_index(&sd.fields, |p| &p.name);
        for fi in fields {
            let fdecl = field_ix.get(fi.name.name.as_str()).map(|&i| &sd.fields[i]);
            let of = (sname.as_str(), &sd.tparams[..]);
            let (mut val_expr, val_ty) =
                self.lower_field_value(of, &inst, fdecl.map(|p| &p.ty), fi);
            // An owned struct's owner field owns its home (core.md R-Home clause 15): a new
            // owner is bound first, so the home is a region the literal's types can name.
            let owner = fdecl.is_some_and(|p| matches!(p.ty, crate::syntax::Ty::Owner(..)));
            if owner && self.env.decls.owns_home(&sname) {
                val_expr = self.hoist_borrowed_temp(val_expr, &val_ty, fi.value.span);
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
        if let Some(base) = &init.base {
            if hidden {
                let ty = self.infer.resolve(&inst.ty);
                return (self.error_node(span).0, ty);
            }
            return self.lower_update(&sd, inst, core_fields, base, span);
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

        self.struct_value(sname, inst, core_fields, span)
    }

    /// The literal of struct `sname` at `inst`, its fields lowered.
    fn struct_value(
        &mut self,
        sname: String,
        inst: Nominal,
        fields: Vec<FieldInit>,
        span: Span,
    ) -> (Expr, ITy) {
        let resolved_ty = self.infer.resolve(&inst.ty);
        let resolved_targs: Vec<(ITy, Span)> = (inst.targs.into_iter())
            .map(|(t, s)| (self.infer.resolve(&t), s))
            .collect();
        let kind = ExprKind::StructLit(sname, Vec::new(), fields);
        let expr = self.mk(kind, span, resolved_ty.clone());
        self.per.targs_itys.insert(expr.id, resolved_targs);
        (expr, resolved_ty)
    }

    /// The value a literal of `owner`, a struct or a variant with type parameters `tparams`,
    /// gives field `fi`, declared of type `declared`; none where `owner` has no such field.
    fn lower_field_value(
        &mut self,
        (owner, tparams): (&str, &[TypeParam]),
        inst: &Nominal,
        declared: Option<&Ty>,
        fi: &ast::FieldInit,
    ) -> (Expr, ITy) {
        let Some(declared) = declared else {
            return self.lower_expr(&fi.value, None);
        };
        let target = Target::Field(owner.to_string(), fi.name.name.clone());
        self.env.nav.record_use(fi.name.span, target);
        let wanted = member_ty(declared, &inst.sub, inst.home.as_ref());
        let wanted = self.infer.resolve(&wanted);
        let (value, ty) = self.lower_expr(&fi.value, Some(&wanted));
        // The field's type as its owner declares it, as a callee's parameter is read.
        let (value, ty) = self.weaken_arg(&ITy::from_ty(declared), tparams, value, ty);
        self.infer.unify(&wanted, &ty);
        (value, ty)
    }

    /// `let __uN = e;` pushed to `out`, `e` of type `ty` written at `of`, and `__uN`.
    fn bind_operand(&mut self, e: Expr, ty: ITy, of: Span, out: &mut Vec<Stmt>) -> Expr {
        self.next_b += 1;
        let name = format!("__u{}", self.next_b);
        self.made.push(Made::Temp {
            name: name.clone(),
            of,
        });
        out.push(Stmt::Let {
            name: name.clone(),
            ty: None,
            ty_span: Span::default(),
            init: e,
            span: of,
        });
        self.mk(ExprKind::Var(name), of, ty)
    }

    /// Whether nothing tells where `e` is evaluated: a value written out that holds no struct,
    /// whose drop an operand that ends the block after it would run.
    fn stays(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::StructLit(..) => false,
            ExprKind::ArrayLit(es) | ExprKind::Call { args: es, .. } => {
                e.is_constant(&|n| self.env.decls.is_variant(n)) && es.iter().all(|e| self.stays(e))
            }
            _ => e.is_constant(&|n| self.env.decls.is_variant(n)),
        }
    }

    /// `e` after `stmts`, in a block of its own when there are any.
    fn after(&mut self, stmts: Vec<Stmt>, (e, ty): (Expr, ITy), span: Span) -> (Expr, ITy) {
        if stmts.is_empty() {
            return (e, ty);
        }
        let block = self.mk_block(stmts, Some(Box::new(e)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }

    /// `V { f: e, … }`, `V` the variant `v` names: `V(e, …)` in declared order, the operands bound
    /// first, as written, where that is another order (surface.md §5).
    fn lower_named_variant(
        &mut self,
        v: &ast::Ident,
        (targs, placed_region): (Option<&[ast::Ty]>, Option<IRegion>),
        init: &ast::FieldInits,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let vname = v.name.as_str();
        let (en, at) = self.env.decls.variant(vname).expect("a variant").clone();
        let ed = (self.env.decls.enum_decl(&en).expect("declared")).clone();
        let vdecl = &ed.variants[at];
        let shown = self.env.variant_shown(vname);
        let refused = match (&vdecl.fields[..], &init.base) {
            ([], _) => Some(format!(
                "variant `{shown}` has no fields: its value is its name, `{shown}`"
            )),
            (fields, _) if vdecl.names.is_empty() => Some(format!(
                "variant `{shown}` has fields by position: write `{shown}({})`",
                vec!["…"; fields.len()].join(", ")
            )),
            (_, Some(_)) => Some(format!(
                "`..base` gives a struct's other fields, and `{shown}` is a variant, which a value \
                 of `{}` may not hold: `match` on it and give each field",
                self.env.scope.declared_name(&en)
            )),
            _ => None,
        };
        if let Some(msg) = refused {
            self.err(SRule::Type, span, msg);
            for fi in &init.fields {
                let _ = self.lower_expr(&fi.value, None);
            }
            return self.error_node(span);
        }
        let inst = self.instantiate_nominal(&en, &ed.tparams, targs, placed_region, span, expected);
        // The fields given, as written, each with its place in the payload.
        let mut given: Vec<(usize, Expr, ITy, Span)> = Vec::with_capacity(init.fields.len());
        let mut failed = false;
        for fi in &init.fields {
            let name = &fi.name.name;
            let i = vdecl.names.iter().position(|n| n == name);
            let declared = i.map(|i| &vdecl.fields[i].0);
            let (value, ty) = self.lower_field_value((vname, &ed.tparams), &inst, declared, fi);
            let msg = match i {
                None => format!("variant `{shown}` has no field `{name}`"),
                Some(i) if given.iter().any(|g| g.0 == i) => {
                    format!("field `{name}` is given twice")
                }
                Some(i) => {
                    given.push((i, value, ty, fi.value.span));
                    continue;
                }
            };
            self.err(SRule::Name, fi.name.span, msg);
            failed = true;
        }
        let ty = self.infer.resolve(&inst.ty);
        let mut args: Vec<Option<Expr>> = Vec::new();
        args.resize_with(vdecl.fields.len(), || None);
        for (name, core) in self
            .env
            .decls
            .field_defaults(vname)
            .iter()
            .flat_map(|d| d.iter())
        {
            let i = (vdecl.names.iter().position(|n| n == name)).expect("a declared field");
            if given.iter().all(|g| g.0 != i) {
                args[i] = Some(self.lower_const_use(core, v.span, None).0);
            }
        }
        // A name declared twice is W-Name there: its second field, which no literal gives, is no
        // error of its own here.
        for (i, n) in vdecl.names.iter().enumerate() {
            if vdecl.names[..i].contains(n) {
                args[i] = Some(self.endless(span).0);
            }
        }
        let missing: Vec<String> = (vdecl.names.iter().enumerate())
            .filter(|(i, _)| args[*i].is_none() && given.iter().all(|g| g.0 != *i))
            .map(|(_, n)| format!("`{n}`"))
            .collect();
        if !missing.is_empty() {
            let msg = format!(
                "this `{shown}` literal does not give field{} {}",
                if missing.len() == 1 { "" } else { "s" },
                missing.join(", ")
            );
            self.err(SRule::Type, span, msg);
            failed = true;
        }
        if failed {
            return (self.error_node(span).0, ty);
        }
        let moving = given.iter().filter(|(_, e, ..)| !self.stays(e));
        let as_declared = moving.map(|g| g.0).is_sorted();
        let mut stmts = Vec::new();
        for (i, e, ty, of) in given {
            args[i] = Some(if as_declared || self.stays(&e) {
                e
            } else {
                self.bind_operand(e, ty, of, &mut stmts)
            });
        }
        let call = ExprKind::Call {
            callee: vname.to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args: args.into_iter().flatten().collect(),
        };
        let expr = self.mk(call, span, ty.clone());
        let targs = (inst.targs.into_iter())
            .map(|(t, s)| (self.infer.resolve(&t), s))
            .collect();
        self.per.targs_itys.insert(expr.id, targs);
        self.after(stmts, (expr, ty), span)
    }

    /// `S { f: e, …, ..base }`, `given` its fields lowered at `inst`: every other field of `sd`
    /// read from `base` where each is `copy`, else `base` taken apart as `let S { g, .. } = base;`
    /// takes it (surface.md §5).
    fn lower_update(
        &mut self,
        sd: &StructDecl,
        inst: Nominal,
        mut given: Vec<FieldInit>,
        base: &ast::Expr,
        span: Span,
    ) -> (Expr, ITy) {
        let shown = self.env.scope.declared_name(&sd.name).to_string();
        let taken: Vec<&Param> = (sd.fields.iter())
            .filter(|p| given.iter().all(|g| g.name != p.name))
            .collect();
        let refused = if self.env.decls.tuple_arity(&sd.name).is_some() {
            Some(format!(
                "tuple struct `{shown}` has no field to name beside `..base`: build it with `{shown}(…)`"
            ))
        } else if taken.is_empty() {
            Some(format!(
                "this `{shown}` literal gives every field, so `..base` gives none: drop it"
            ))
        } else {
            None
        };
        let (at, at_ty) = {
            // A value of `S`, whose home and type arguments are its own but where a field taken
            // names them.
            let home = inst
                .home
                .as_ref()
                .map(|_| self.infer.fresh_reg(self.caps.ambient_region()));
            let held: Vec<ITy> = taken.iter().map(|p| ITy::from_ty(&p.ty)).collect();
            let targs = (sd.tparams.iter().zip(&inst.targs))
                .map(|(tp, (t, _))| {
                    if held.iter().any(|h| h.names_param(&|p| p == tp.name)) {
                        t.clone()
                    } else {
                        self.infer.fresh_var(base.span, false)
                    }
                })
                .collect();
            let wanted = ITy::Named(sd.name.clone(), home, targs);
            match &base.kind {
                ast::ExprKind::Index { .. } | ast::ExprKind::Unary(ast::UnOp::Deref, _) => {
                    self.lower_field_base(base, PlaceUse::Read)
                }
                _ => self.lower_place(base, PlaceUse::Read, Some(&wanted)),
            }
        };
        let ty = self.infer.resolve(&inst.ty);
        if let Some(msg) = refused {
            self.err(SRule::Type, base.span, msg);
            return (self.error_node(span).0, ty);
        }
        let found = self.infer.resolve(&at_ty);
        let home = match &found {
            ITy::Named(n, home, args) if *n == sd.name => {
                for (a, (t, _)) in args.iter().zip(&inst.targs) {
                    self.infer.unify(t, a);
                }
                home.clone()
            }
            ITy::Var(_) if self.infer.unify(&inst.ty, &found) => inst.home.clone(),
            ITy::Error => return (self.error_node(span).0, ty),
            // The fields given run, then `base`, which never gives the others.
            ITy::Never => {
                let mut stmts = Vec::new();
                for g in &mut given {
                    if !self.stays(&g.value) {
                        self.bind_field(g, &mut stmts);
                    }
                }
                let block = self.mk_block(stmts, Some(Box::new(at)), span, span);
                return self.typed(ExprKind::Block(block), span, ITy::Never);
            }
            other => {
                let default = self.infer.literal_default(other);
                let other = default.as_ref().unwrap_or(other);
                let mut held = other;
                let mut stars = String::new();
                while let ITy::Borrow(_, t, _) | ITy::Boxed(_, t) | ITy::Rc(_, _, t) = held {
                    stars.push('*');
                    held = t;
                }
                let msg = match (held, super::apply::written(base)) {
                    (ITy::Named(n, ..), Some(e)) if *n == sd.name => format!(
                        "`..` gives the other fields of a `{shown}`, and `{e}` is a `{other}`: write `..{stars}{e}`"
                    ),
                    (ITy::Named(n, ..), None) if *n == sd.name => format!(
                        "`..` gives the other fields of a `{shown}`, and this is a `{other}`: write `{stars}` before it"
                    ),
                    _ => format!(
                        "`..` gives the other fields of a `{shown}`, and this is a `{other}`"
                    ),
                };
                self.err(SRule::Type, base.span, msg);
                return (self.error_node(span).0, ty);
            }
        };
        let mut tys = Vec::with_capacity(taken.len());
        for p in &taken {
            let of_base = member_ty(&p.ty, &inst.sub, home.as_ref());
            let wanted = member_ty(&p.ty, &inst.sub, inst.home.as_ref());
            self.infer.unify(&wanted, &of_base);
            tys.push(self.infer.resolve(&of_base));
        }
        let mut stmts = Vec::new();
        // Taken apart, `base` is consumed whole. Of a `linear` struct read in place nothing would
        // consume it; behind a borrow or in a field it cannot be, and each field moved says so.
        // A field of `self`, a handler's state or the value dropped, is a local of `finally` and
        // of a `drop` block (R-With clause 12).
        let state = matches!(&at.kind, ExprKind::Field(b, _)
            if matches!(&b.kind, ExprKind::Var(x) if x == "self"));
        let whole = state || !matches!(at.kind, ExprKind::Field(..) | ExprKind::Deref(..));
        let copies = tys.iter().all(|t| self.ity_is_copy(t));
        if sd.destr != Destr::Linear && (copies || !whole) {
            let place = if self.is_local_place(&at) || const_path(&at).is_some() {
                at
            } else {
                for g in &mut given {
                    if !self.stays(&g.value) {
                        self.bind_field(g, &mut stmts);
                    }
                }
                self.held_place(at, &mut stmts)
            };
            for (p, t) in taken.iter().zip(tys) {
                let from = self.place_again(&place);
                let value = self.mk(
                    ExprKind::Field(Box::new(from), p.name.clone()),
                    base.span,
                    t,
                );
                given.push(FieldInit {
                    name: p.name.clone(),
                    span: base.span,
                    value,
                });
            }
            let lit = self.struct_value(sd.name.clone(), inst, given, span);
            return self.after(stmts, lit, span);
        }
        if !whole {
            // The move that a `linear` base would need, alone: the checker refuses it there.
            self.bind_operand(at, at_ty, base.span, &mut stmts);
            let never = self.endless(span);
            return self.after(stmts, never, span);
        }
        if let Some(msg) = self.glue_refuses(sd, &given, base) {
            self.err(SRule::Match, base.span, msg);
            return (self.error_node(span).0, ty);
        }
        for g in &mut given {
            if !self.stays(&g.value) {
                self.bind_field(g, &mut stmts);
            }
        }
        let scrutinee = match &at.kind {
            ExprKind::Var(x) => {
                self.caps.mark_moved(x);
                at
            }
            _ if state => at,
            _ => self.bind_operand(at, at_ty, base.span, &mut stmts),
        };
        // `match base { S(__wM, __uN, …) => S { f: __uK, g: __uN, … } }`: `__wM` drops what the
        // literal replaces where the arm ends, as a `_` over it does.
        let mut binders = Vec::with_capacity(sd.fields.len());
        let mut tys = taken.iter().zip(tys).peekable();
        for p in &sd.fields {
            let Some((_, t)) = tys.next_if(|(taken, _)| taken.name == p.name) else {
                binders.push((self.fresh_w(), base.span));
                continue;
            };
            self.next_b += 1;
            let name = format!("__u{}", self.next_b);
            binders.push((name.clone(), base.span));
            given.push(FieldInit {
                name: p.name.clone(),
                span: base.span,
                value: self.mk(ExprKind::Var(name), base.span, t),
            });
        }
        let (body, ty) = self.struct_value(sd.name.clone(), inst, given, span);
        let arm = MatchArm {
            pats: vec![VariantPat {
                variant: sd.name.clone(),
                variant_span: base.span,
                has_parens: true,
                binders,
            }],
            body,
            span,
        };
        let apart = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: Box::new(scrutinee),
            arms: vec![arm],
        };
        let out = self.typed(apart, span, ty);
        self.after(stmts, out, span)
    }

    /// `loop {}` at `span`: a value of any type that is never made.
    fn endless(&mut self, span: Span) -> (Expr, ITy) {
        let body = self.mk_block(Vec::new(), None, span, span);
        self.typed(ExprKind::Loop(None, body), span, ITy::Never)
    }

    /// Binds the value of `field` ahead of the literal it is in.
    fn bind_field(&mut self, field: &mut FieldInit, stmts: &mut Vec<Stmt>) {
        let of = field.value.span;
        let ty = self.ity(field.value.id).clone();
        let unit = self.mk(ExprKind::Unit, of, ITy::Unit);
        let value = std::mem::replace(&mut field.value, unit);
        field.value = self.bind_operand(value, ty, of, stmts);
    }

    /// Why `..base` may not take a struct `sd` that declares `drop` apart, beside the fields
    /// `given`: outside its module, or where a field it replaces may own something, which the
    /// pattern `S { g, .. }` would drop unseen (`matches::glue_kept`).
    fn glue_refuses(
        &self,
        sd: &StructDecl,
        given: &[FieldInit],
        base: &ast::Expr,
    ) -> Option<String> {
        if !self.env.decls.has_drop_caps(&sd.name) {
            return None;
        }
        let shown = self.env.scope.declared_name(&sd.name);
        let home = self.env.scope.home_file(&sd.name)?;
        if home != base.span.file {
            let module = self.env.scope.module_display(home);
            return Some(format!(
                "`{shown}` declares `drop` in module `{module}`, which alone takes one apart, and `..` moves fields out of this one that are not `copy`: build the new value with what the module offers"
            ));
        }
        let old = given
            .iter()
            .find(|g| !self.ity_is_copy(self.ity(g.value.id)))?;
        Some(format!(
            "`..` takes this `{shown}` apart, which runs no drop glue for it, and its old `{0}` would be dropped unseen: take it apart by a pattern that names each field that is not `copy` (`{0}: _{0}` drops it where the scope ends)",
            old.name
        ))
    }

    /// `e` as a place that is read more than once: the value it is rooted at is held in a local
    /// first, its `let` pushed to `stmts`.
    fn held_place(&mut self, mut e: Expr, stmts: &mut Vec<Stmt>) -> Expr {
        if self.is_local_place(&e) {
            return e;
        }
        e.kind = match e.kind {
            ExprKind::Field(b, f) => ExprKind::Field(Box::new(self.held_place(*b, stmts)), f),
            ExprKind::Deref(b, caps) => ExprKind::Deref(Box::new(self.held_place(*b, stmts)), caps),
            kind => {
                let (ty, of) = (self.ity(e.id).clone(), e.span);
                return self.bind_operand(Expr { kind, ..e }, ty, of, stmts);
            }
        };
        e
    }

    /// `e`, a place or a path of a `const`, once more.
    fn place_again(&mut self, e: &Expr) -> Expr {
        let kind = match &e.kind {
            ExprKind::Field(b, f) => ExprKind::Field(Box::new(self.place_again(b)), f.clone()),
            ExprKind::Deref(b, caps) => {
                ExprKind::Deref(Box::new(self.place_again(b)), caps.clone())
            }
            kind => kind.clone(),
        };
        let ty = self.ity(e.id).clone();
        self.mk(kind, e.span, ty)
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
            ast::NewInit::Named(fields) => self.lower_struct_lit(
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
            // Operands or a struct's `..base` evaluated first: the value is made, then moved in.
            kind @ (ExprKind::Block(_) | ExprKind::Match { .. }) => {
                let value = Expr { kind, ..lit_expr };
                (String::new(), NewInit::Value(Box::new(value)))
            }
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
        let vdecl = &ed.variants[v_idx];
        if !vdecl.names.is_empty() {
            let msg = format!(
                "variant `{0}` names its fields, so its value is written with them: `{0} {{ {1} }}`",
                self.env.variant_shown(vname),
                vdecl
                    .names
                    .iter()
                    .map(|n| format!("{n}: …"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            self.err(SRule::Type, span, msg);
            for a in args {
                let _ = self.lower_expr(a, None);
            }
            return self.error_node(span);
        }

        let inst =
            self.instantiate_nominal(&en_name, &ed.tparams, targs, placed_region, span, expected);
        let mut core_args = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let Some((declared, _)) = vdecl.fields.get(i) else {
                core_args.push(self.lower_expr(a, None).0);
                continue;
            };
            let wanted = member_ty(declared, &inst.sub, inst.home.as_ref());
            let wanted = self.infer.resolve(&wanted);
            let (value, ty) = self.lower_expr(a, Some(&wanted));
            // As a named field's (`lower_field_value`).
            let (value, ty) = self.weaken_arg(&ITy::from_ty(declared), &ed.tparams, value, ty);
            self.infer.unify(&wanted, &ty);
            core_args.push(value);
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
    pub(super) shows: Option<IRegion>,
    pub(super) outside: Outside,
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

    /// Reports `|x| with H { … }` with `H` a handler: the `with` after a closure's parameters is
    /// its row, whose names are effects, so the `with` that installs one is braced.
    pub(super) fn installs_in_row(&mut self, row: &[ast::RowAtom], body: &ast::Expr) -> bool {
        let ([atom], ast::ExprKind::Block(_)) = (row, &body.kind) else {
            return false;
        };
        let (name, file) = (&atom.atom.name, atom.span.file);
        let core = (self.env.scope.item_named(file, &name.name))
            .map_or(name.name.as_str(), |e| &e.core_name);
        if atom.name.is_some()
            || !atom.atom.module.is_empty()
            || !self.env.decls.has_handler(core)
            || self.env.peek_effect_in(file, &name.name)
        {
            return false;
        }
        let msg = format!(
            "`{}` is a handler, and the `with` after a closure's parameters is its row, which names effects: brace the body to install it, `{{ with {} {{ … }} }}`",
            name.name, name.name
        );
        let start = Span {
            hi: atom.with.lo,
            ..atom.with
        };
        let end = Span {
            lo: body.span.hi,
            ..body.span
        };
        let mut e = crate::surface::SurfaceError::new(SRule::Name, name.span, msg);
        e.fix = Some(Box::new(crate::surface::EditFix {
            title: "brace the closure's body".to_string(),
            applicable: true,
            edits: vec![(start, "{ ".to_string()), (end, " }".to_string())],
        }));
        self.errors.push(e);
        true
    }

    /// Reports a name a parameter's pattern binds that another of the `params` has too: `body`
    /// opens with one `let` a pattern (`|p| e`, surface.md §5), which would shadow it. Two plain
    /// parameters of one name are Core W's W-Name.
    pub fn report_shared_binders(&mut self, params: &[ast::Param], body: &ast::Block) {
        let mut seen: HashSet<&str> = params.iter().map(|p| p.name.name.as_str()).collect();
        for s in &body.stmts {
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
                    let msg = format!("`{}` is bound by two of the parameters", b.name);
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
        if let ast::ExprKind::Block(b) = &body.kind {
            self.report_shared_binders(params, b);
        }

        let mut cap_binders: Vec<Option<Span>> = Vec::new();
        let mut icaps: Vec<ICapParam> = if !row.is_empty() {
            let region = |n: &str| region_core_name(&self.locals, &self.caps, n);
            let sc = TyScope::new(&self.tparams)
                .with_self(self.self_ty.as_ref())
                .with_regions(&region);
            let (cs, _) = lower_row(self.env, row, sc, &mut taken, RowSite::Closure);
            cap_binders = cs.iter().map(|c| c.binder).collect();
            let mut caps: Vec<ICapParam> = cs.iter().map(ICapParam::from_cap_param).collect();
            // An atom that writes no bound has the one the expected type gives it: that of the
            // type's atom of the same effect, the first of the first.
            for (i, c) in cs
                .iter()
                .enumerate()
                .filter(|(_, c)| c.bound.span.is_none())
            {
                let before = cs[..i].iter().filter(|b| b.effect == c.effect).count();
                let mut of = (exp_caps.iter().flatten()).filter(|e| e.effect == c.effect);
                if let Some(e) = of.nth(before) {
                    caps[i].bound.clone_from(&e.bound);
                }
            }
            caps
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
        let visible = self.visible();
        let errors = self.errors.len();
        let binders = self.regions_around(&visible);
        let within = self.caps.enclosed();
        let caps = std::mem::replace(&mut self.caps, within);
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
        let state_hidden = std::mem::replace(&mut self.state_hidden, self.self_state);
        self.push_scope();
        let mut placeholders: HashMap<String, (String, String, ITy)> = HashMap::new();
        // A closure around this one that its body calls is written again there, over the locals
        // it sees, which a later binder may hide here.
        super::named_closure::each_seen(&visible, &mut |name, l| {
            let ph = format!("{}{}", closure::PLACEHOLDER, l.core);
            placeholders.insert(ph, (name.to_string(), l.core.clone(), l.ty.clone()));
        });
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
        self.state_hidden = state_hidden;
        self.loops = loops;
        self.clause_ctx = clause_ctx;
        self.fn_row = fn_row;
        self.closure_unit = outer_unit;
        self.caps = caps;
        self.closure_hidden = outer_hidden;
        self.note_closure_errors(errors);

        let body = crate::syntax::Child::Block(&block);
        let uses = closure::uses(body, &|x| placeholders.contains_key(x), &|id| {
            let ty = self.ity(id);
            match self.infer.shallow_resolve(ty) {
                ITy::Borrow(Mutability::Mut, ..) => closure::Taken::Reborrowed,
                _ if self.copied(ty) => closure::Taken::Copied,
                _ => closure::Taken::Moved,
            }
        });
        let mut captures = Vec::new();
        for ph in &uses.order {
            let (name, core, ty) = placeholders[ph].clone();
            let u = &uses.of[ph];
            if let Some(at) = self.names_owner(ph, &ty, &block) {
                self.captures_owner(&name, &ty, at);
            } else if let Some(at) = u.moved {
                let msg = format!(
                    "this moves the captured `{name}`: a closure passed for an `{trait_name}` bound copies or borrows what it captures, never moves it (there is no `FnOnce`)"
                );
                self.err(SRule::Type, at, msg);
            }
            let lent = !u.whole
                && matches!(
                    self.infer.shallow_resolve(&ty),
                    ITy::Borrow(Mutability::Mut, ..)
                );
            let mode = match (u.written, self.copied(&ty)) {
                (true, _) => Mode::Mut,
                (false, _) if lent => Mode::Lent,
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
        let outside = Outside {
            binders,
            served: self.region_served(&row_caps),
        };
        let home = self.capture_home(&captures, outside.served.as_deref(), span);
        // Where a capability of the row serves a region, that is what the declaration's `_`
        // is, whatever its struct shows.
        let shows = match (&home, &outside.served) {
            (None, None) => self.region_shown(ret_ty),
            _ => None,
        };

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
        // The parameters whose row the body performs: one calls their impl.
        let performs = |p: &str| {
            let row = self.env.rows.current().rows.get(p);
            row.is_some_and(|r| row_caps.iter().any(|c| r.contains(&c.effect)))
        };
        let called: Vec<String> = TypeParam::types(&self.tparam_decls)
            .filter(|tp| performs(&tp.name))
            .map(|tp| tp.name.clone())
            .collect();
        // A bound kept names its trait's arguments: `F: Fn(T) -> U` names `T` and `U`.
        let mut at = 0;
        while let Some(p) = named.get(at).cloned() {
            at += 1;
            for tp in (self.tparam_decls.iter()).filter(|tp| tp.name == p && called.contains(&p)) {
                for (t, _) in tp.bound.canon.iter().flat_map(|c| &c.args) {
                    self.ity_params(&ITy::from_ty(t), &mut named, &mut open);
                }
            }
        }
        let tparams = closure::impl_tparams(&self.tparam_decls, &named, &called);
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
        let decl = Closure::struct_decl(&name, &tparams, &settled, shows.is_some(), span);
        self.env.decls.declare_struct(name.clone(), Arc::new(decl));
        let trait_args = (bound.args.iter())
            .map(|t| self.infer.zonk(t).unwrap_or(Ty::Error))
            .collect();
        let shown = shows.as_ref().map(|r| self.infer.finalize_reg(r));
        let homed = home_name.map(|_| AMBIENT);
        let target = Closure::self_ty(&name, &tparams, homed, shown.as_deref());
        let info = TraitImplInfo {
            handler_name,
            target_ty: target.clone(),
            tparams: tparams.clone(),
            trait_args,
            span,
            unwritten: false,
        };
        (self.env.decls.impls_mut(bound.trait_core.clone())).push(info);
        let mut row_caps = row_caps;
        if assoc {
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
            .chain(
                shows
                    .iter()
                    .map(|r| (ITy::RRef(r.clone(), Box::new(ITy::Unit)), span)),
            )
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
                Mode::Lent => {
                    let to = match self.infer.shallow_resolve(&c.ty) {
                        ITy::Borrow(_, t, _) => (**t).clone(),
                        t => t.clone(),
                    };
                    let bty = ITy::Borrow(Mutability::Shared, Box::new(to.clone()), None);
                    let place = self.mk(ExprKind::Deref(Box::new(var), Vec::new()), span, to);
                    let lend = ExprKind::Borrow(Mutability::Shared, Box::new(place));
                    self.mk(lend, span, bty)
                }
                Mode::Shared | Mode::Mut => {
                    let m = match c.mode {
                        Mode::Mut => Mutability::Mut,
                        _ => Mutability::Shared,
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
            shows,
            outside,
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
    pub(super) fn copied(&self, t: &ITy) -> bool {
        self.infer.is_literal(t) || self.ity_is_copy(t)
    }

    /// The region a closure literal's struct is homed in (R-Home): the one its captures' types
    /// name besides `heap`, which its fields then name `home`, or `heap` where they name it and
    /// the row's capabilities serve it (`served`), whose name in the handler is `_`; `None` when
    /// they name neither. A struct has one home, so captures in two regions are `S-Type`.
    fn capture_home(
        &mut self,
        captures: &[PendingCapture],
        served: Option<&str>,
        span: Span,
    ) -> Option<IRegion> {
        let found = std::cell::RefCell::new(Vec::new());
        for c in captures {
            let ty = self.infer.resolve(&c.ty);
            ty.map_regions(&|r| {
                found.borrow_mut().push((r.clone(), c.name.clone()));
                r.clone()
            });
        }
        let heap = IRegion::Named(HEAP.to_string());
        let (in_heap, found): (Vec<_>, Vec<(IRegion, String)>) =
            (found.into_inner().into_iter()).partition(|(r, _)| self.infer.resolve_reg(r) == heap);
        let Some(((home, first), rest)) = found.split_first() else {
            return (served == Some(HEAP) && !in_heap.is_empty()).then_some(heap);
        };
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

    /// Reports that a closure passed for an `Fn` bound names, at `at`, the region of the owner
    /// `name`, of type `ty`, that it captures.
    pub(super) fn captures_owner(&mut self, name: &str, ty: &ITy, at: Span) {
        let mut msg = format!(
            "this closure allocates in the region of `{name}`, which it captures: a closure passed for an `Fn` bound holds its captures in a struct, and an owner is named through a local; write a `for` loop"
        );
        // Only the owner itself is entered (R-Owner).
        if matches!(self.infer.shallow_resolve(ty), ITy::Owner(..)) {
            msg.push_str(&format!(
                ", or put `with {name} {{ … }}` around the call and allocate with `Box::new` or `Buf::new` here, by the `Alloc` it is then given"
            ));
        }
        self.err(SRule::Type, at, msg);
    }

    /// Where the closure body `body` first names the region of its captured local `ph`, of type
    /// `ty`, if that owns or borrows an owner.
    fn names_owner(&mut self, ph: &str, ty: &ITy, body: &Block) -> Option<Span> {
        if !self.names_region(ty) {
            return None;
        }
        let mut found: Option<(u32, Span)> = None;
        crate::check::walk_block(body, &mut |e: &Expr| {
            let id = e.id.local;
            if found.is_some_and(|(at, _)| at < id) {
                return;
            }
            let named = std::cell::Cell::new(false);
            self.infer.resolve(self.ity(e.id)).map_regions(&|r| {
                if matches!(self.infer.resolve_reg(r), IRegion::Named(n) if n == ph) {
                    named.set(true);
                }
                r.clone()
            });
            if named.get() {
                found = Some((id, e.span));
            }
        });
        found.map(|(_, at)| at)
    }

    /// The regions other than `_` in scope where a closure literal is written, whose locals are
    /// `visible`: the enclosing item's region parameters, the locals that own or borrow an owner
    /// or an owned struct, what the capabilities in scope serve.
    fn regions_around(&self, visible: &HashMap<String, Local>) -> Vec<String> {
        let mut out: Vec<String> = (self.tparam_decls.iter())
            .filter(|tp| tp.bound.sort == ParamSort::Region)
            .map(|tp| tp.name.clone())
            .collect();
        for (name, l) in visible {
            let t = match self.infer.shallow_resolve(&l.ty) {
                ITy::Borrow(_, t, _) => self.infer.shallow_resolve(t),
                t => t,
            };
            let owns = match t {
                ITy::Owner(..) => true,
                ITy::Named(n, ..) => self.env.decls.owns_home(n),
                _ => false,
            };
            if owns {
                out.push(name.clone());
            }
        }
        let served = self.caps.iter_live().filter_map(|c| c.region.clone());
        out.extend(served.filter(|r| r != AMBIENT && !closure::is_fixed_region(r)));
        out
    }

    /// The region the capabilities `row` of a closure serve where it is written: what the
    /// innermost `Alloc` in scope serves, or `_` for an effect whose ops name that one. `None`
    /// when none serves a region.
    fn region_served(&self, row: &[CapParam]) -> Option<String> {
        if row.iter().any(|c| Env::is_region_effect(&c.effect)) {
            return Some(self.caps.served_region().unwrap_or(AMBIENT).to_string());
        }
        let ambient = |t: &Ty| {
            let mut rs = Vec::new();
            t.regions(&mut rs);
            rs.iter().any(|r| r == AMBIENT)
        };
        let names_it = |c: &CapParam| {
            (self.env.decls.effect(&c.effect)).is_some_and(|e| {
                (e.ops.iter()).any(|o| ambient(&o.ret) || o.params.iter().any(|p| ambient(&p.ty)))
            })
        };
        row.iter().any(names_it).then(|| AMBIENT.to_string())
    }

    /// The region a closure `p` frees in that has a `Free` and no `Alloc` in its row: that of
    /// the first value it binds whose destruction may free.
    pub(super) fn region_freed(&self, p: &PendingClosure) -> Option<String> {
        let has = |e: RootEffect| p.caps.iter().any(|c| c.effect == e.name());
        if !has(RootEffect::Free) || has(RootEffect::Alloc) {
            return None;
        }
        let mut binds = Vec::new();
        crate::check::walk_block(&p.body, &mut |e: &Expr| {
            if matches!(&e.kind, ExprKind::Var(x) if !x.starts_with(closure::PLACEHOLDER)) {
                binds.push(e.id.local);
            }
        });
        binds.sort_unstable();
        let binds = binds.into_iter().map(|id| &self.expr_itys[id as usize]);
        (p.params.iter().map(|(_, t)| t).chain(binds)).find_map(|t| {
            let t = self.infer.zonk_lossy(t);
            let mut rs = Vec::new();
            t.regions(&mut rs);
            (self.ty_may_free(&t, &mut Vec::new()) && !rs.is_empty()).then(|| rs.swap_remove(0))
        })
    }

    /// The first region `ret`, a closure's result, names of those its struct can show
    /// (`Closure::shows`), as far as inference has it.
    fn region_shown(&self, ret: &ITy) -> Option<IRegion> {
        let found = std::cell::RefCell::new(None);
        self.infer.resolve(ret).map_regions(&|r| {
            if let IRegion::Named(n) = self.infer.resolve_reg(r)
                && n != AMBIENT
                && !closure::is_fixed_region(&n)
            {
                found.borrow_mut().get_or_insert(IRegion::Named(n));
            }
            r.clone()
        });
        found.into_inner()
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
    /// ops lend. An `Alloc` or `Free` serves the region `outer` allocates in, which the
    /// closure's handler names `_` and an installation binds to the region its puller's
    /// capability serves (R-Canon clause 8). Each, with its effect, as the clause's capability
    /// parameter when the body uses it.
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
                .then(|| outer.served_region().unwrap_or(AMBIENT).to_string());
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
                    from: CapFrom::Stands(c.instance()),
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
    /// why no capability reaches it; one that shows which does (`same_caps`) needs no more.
    pub(super) fn note_closure_errors(&mut self, from: usize) {
        for e in &mut self.errors[from..] {
            if e.rule == SRule::Cap && e.notes.is_empty() && !e.msg.ends_with(NOTE) {
                e.msg.push_str("; ");
                e.msg.push_str(NOTE);
            }
        }
    }
}
