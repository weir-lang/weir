//! Reflection (systems.md §12.5, §12.13): `comptime for` field and variant loops, `x.[f]`,
//! `match &x { [v](p) => e₁, _ => e₂ }`, reflected literals `T { [f]: e }` and
//! `[v] { [f]: e }`, `comptime match`, a binder's `.name` and `.index`, and
//! `type_name::<T>()`.

use super::{BodyLowerer, LoopInfo, ReflectBinder};
use crate::surface::SRule;
use crate::surface::lower::env::TParamBinder;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::syntax::{
    Expr, ExprKind, FieldClause, IntTy, LoopDomain, Mutability, ReflectQuery, Span, Ty,
};

/// What `x.f` on a loop binder `x` reads: `.name` or `.index`.
fn query(binder: &str, field: &str) -> Option<ReflectQuery> {
    match field {
        "name" => Some(ReflectQuery::Name(binder.to_string())),
        "index" => Some(ReflectQuery::Index(binder.to_string())),
        _ => None,
    }
}

impl BodyLowerer<'_> {
    /// The innermost `comptime for` binder named `name` that no local of that name shadows.
    pub(super) fn reflect_binder(&self, name: &str) -> Option<&ReflectBinder> {
        if self.local(name).is_some() {
            return None;
        }
        self.reflect_binders.iter().rev().find(|b| b.name == name)
    }

    /// The binder `id` names, of the sort `field` asks for, its use recorded; `S-Name` naming
    /// what it must be when it is none, and what it is when it is the other sort.
    fn use_reflect_binder(&mut self, id: &ast::Ident, field: bool) -> Option<ReflectBinder> {
        let msg = match self.reflect_binder(&id.name).cloned() {
            Some(b) if b.field == field => {
                self.env.nav.record_use(id.span, b.target());
                return Some(b);
            }
            Some(_) if field => format!(
                "`{}` is a variant binder, which names a variant, not a field",
                id.name
            ),
            Some(_) => format!(
                "`{}` is a field binder, which names a field, not a variant: `[v] {{}}`, `[v] {{ [f]: e }}`, `[v](p)` and `v.fields()` take the binder of `comptime for v in variants::<T>()` or `comptime match`",
                id.name
            ),
            None => {
                let what = if field { "field" } else { "variant" };
                format!(
                    "`{}` is no {what} binder of an enclosing `comptime for`",
                    id.name
                )
            }
        };
        self.err(SRule::Name, id.span, msg);
        None
    }

    /// Whether `p`, a type parameter of the body, is a field binder's type whose domain
    /// reflects trait `trait_core` (a concrete domain reflects every trait its fields have).
    pub(super) fn field_binder_reflects(&self, p: &str, trait_core: &str) -> bool {
        (self.reflect_binders.iter().rev())
            .find(|b| b.field && b.name == p)
            .is_some_and(|b| {
                (b.traits.as_ref()).is_none_or(|ts| ts.iter().any(|t| t == trait_core))
            })
    }

    /// The traits a `comptime for` over `ty` lets its field binders' types take canonically:
    /// a type parameter's `reflect(B̄)`, `None` (all) for a concrete type.
    fn domain_traits(&self, ty: &Ty) -> Option<Vec<String>> {
        let Ty::Param(p) = ty else { return None };
        let found = self.reflect_tparams.iter().find(|(n, _)| n == p);
        Some(found.map_or_else(Vec::new, |(_, ts)| ts.clone()))
    }

    /// `comptime for var in domain { body }`: `body`, of type `Unit`, once per variant or field;
    /// a field binder names its field's type in the body (W-FieldLoop).
    pub(super) fn lower_field_loop(
        &mut self,
        var: &ast::Ident,
        domain: &ast::FieldDomain,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (core_domain, traits, field, of) = match domain {
            ast::FieldDomain::Variants(t) => {
                let ty = self.lower_written_ty(t);
                let traits = self.domain_traits(&ty);
                let of = ITy::from_ty(&ty);
                (LoopDomain::Variants(ty, t.span), traits, false, of)
            }
            ast::FieldDomain::Fields(t) => {
                let ty = self.lower_written_ty(t);
                let traits = self.domain_traits(&ty);
                let of = ITy::from_ty(&ty);
                (LoopDomain::Fields(ty, t.span), traits, true, of)
            }
            ast::FieldDomain::VariantFields(v) => {
                let Some(b) = self.use_reflect_binder(v, false) else {
                    return self.error_node(span);
                };
                (
                    LoopDomain::VariantFields(v.name.clone(), v.span),
                    b.traits,
                    true,
                    b.of,
                )
            }
        };
        self.push_scope();
        let binder = ReflectBinder {
            name: var.name.clone(),
            at: var.span,
            field,
            traits,
            of,
        };
        self.env.nav.record_decl(binder.target(), var.span);
        self.reflect_binders.push(binder);
        if field {
            self.tparams.push(var.name.clone());
            self.env.scope.add_tparam_binder(TParamBinder {
                scope: body.span,
                name: var.name.clone(),
                at: var.span,
            });
        }
        self.loops.push(LoopInfo {
            label: None,
            break_ty: ITy::Unit,
            broken: false,
            shared_else: false,
            named: None,
        });
        let (block, body_ty) = self.lower_block_in_current_scope(body, Some(&ITy::Unit));
        self.infer.unify(&ITy::Unit, &body_ty);
        self.loops.pop();
        if field {
            self.tparams.pop();
        }
        self.reflect_binders.pop();
        self.pop_scope();
        self.unify_expected(expected, &ITy::Unit);
        let kind = ExprKind::FieldLoop {
            var: var.name.clone(),
            var_span: var.span,
            domain: core_domain,
            body: block,
        };
        self.typed(kind, span, ITy::Unit)
    }

    /// `T { [f]: value }` or `[v] { [f]: value }`: a value of the reflected type, `value`
    /// lowered once with the field binder `f` naming its field's type (W-FieldLoop clause 5).
    /// No exit targets the literal. `[v] {}` (no clause) is the variant, which Core W checks.
    pub(super) fn lower_reflect_lit(
        &mut self,
        domain: &ast::FieldDomain,
        clause: Option<&(ast::Ident, Box<ast::Expr>)>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (core_domain, traits, of) = match domain {
            ast::FieldDomain::Fields(t) => {
                let ty = self.lower_written_ty(t);
                let traits = self.domain_traits(&ty);
                let of = ITy::from_ty(&ty);
                (LoopDomain::Fields(ty, t.span), traits, of)
            }
            ast::FieldDomain::VariantFields(v) => {
                let Some(b) = self.use_reflect_binder(v, false) else {
                    return self.error_node(span);
                };
                (
                    LoopDomain::VariantFields(v.name.clone(), v.span),
                    b.traits,
                    b.of,
                )
            }
            ast::FieldDomain::Variants(t) => {
                let msg = "a reflected literal builds a struct `T { [f]: e }` or a variant `[v] { [f]: e }`";
                self.err(SRule::Type, t.span, msg);
                return self.error_node(span);
            }
        };
        let Some((field, value)) = clause else {
            self.unify_expected(expected, &of);
            let kind = ExprKind::ReflectLit {
                domain: core_domain,
                clause: None,
            };
            return self.typed(kind, span, of);
        };
        self.push_scope();
        let binder = ReflectBinder {
            name: field.name.clone(),
            at: field.span,
            field: true,
            traits,
            of: of.clone(),
        };
        self.env.nav.record_decl(binder.target(), field.span);
        self.reflect_binders.push(binder);
        self.tparams.push(field.name.clone());
        self.env.scope.add_tparam_binder(TParamBinder {
            scope: value.span,
            name: field.name.clone(),
            at: field.span,
        });
        let fty = ITy::Param(field.name.clone());
        let (pre, ex, _) = self.lower_stmt_expr(value, Some(&fty));
        let block = self.mk_block(pre, Some(Box::new(ex)), value.span, value.span);
        self.tparams.pop();
        self.reflect_binders.pop();
        self.pop_scope();
        self.unify_expected(expected, &of);
        let kind = ExprKind::ReflectLit {
            domain: core_domain,
            clause: Some(FieldClause {
                field: field.name.clone(),
                field_span: field.span,
                value: block,
            }),
        };
        self.typed(kind, span, of)
    }

    /// `comptime match [&|&mut] x { [v](p) => e }` (and `match r` for `r` a borrow, which
    /// matches `&*r`): `e` once, for the variant `x` holds, `v` binding the variants of `x`'s
    /// type and `p` a borrow of `x` (W-FieldLoop clause 6).
    pub(super) fn lower_reflect_match(
        &mut self,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
        arm: &ast::Arm,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let ast::Pattern::Reflect {
            variant, binder, ..
        } = &arm.pattern
        else {
            let msg = "a `comptime match` has one arm, `[v](p) => …` or `[v] => …`";
            self.err(SRule::Match, arm.pattern.span(), msg);
            return self.error_node(span);
        };
        let Some((scrut_expr, scrut_ty, mutability)) = self.reflect_scrutinee(borrow, scrutinee)
        else {
            return self.error_node(span);
        };
        let traits = match self.infer.resolve(&scrut_ty) {
            ITy::Param(p) => self.domain_traits(&Ty::Param(p)),
            _ => None,
        };
        let vbind = ReflectBinder {
            name: variant.name.clone(),
            at: variant.span,
            field: false,
            traits,
            of: scrut_ty.clone(),
        };
        self.env.nav.record_decl(vbind.target(), variant.span);
        self.reflect_binders.push(vbind);
        self.push_scope();
        let core_binder = binder.as_ref().map(|p| {
            let ty = ITy::Borrow(mutability, Box::new(scrut_ty.clone()), None);
            (self.bind_local(&p.name, Some(p.span), ty), p.span)
        });
        let (arm_e, arm_ty) = self.lower_scoped(&arm.body, expected);
        self.pop_scope();
        self.reflect_binders.pop();
        self.unify_expected(expected, &arm_ty);
        let kind = ExprKind::ReflectMatch {
            mutability,
            scrutinee: Box::new(scrut_expr),
            variant: variant.name.clone(),
            variant_span: variant.span,
            binder: core_binder,
            arm: Box::new(arm_e),
        };
        self.typed(kind, span, arm_ty)
    }

    /// The place a by-borrow reflection `match` reads, its type and the borrow's mutability:
    /// `&x`/`&mut x` as written, or `r` a borrow matched as `&*r`; else `S-Type`.
    fn reflect_scrutinee(
        &mut self,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
    ) -> Option<(Expr, ITy, Mutability)> {
        let (e, t) = self.lower_place_or_expr(scrutinee);
        if let Some(m) = borrow {
            return Some((e, t, m));
        }
        match self.infer.resolve(&t) {
            ITy::Borrow(m, inner, _) => {
                let inner = *inner;
                let deref = self.mk(
                    ExprKind::Deref(Box::new(e), Vec::new()),
                    scrutinee.span,
                    inner.clone(),
                );
                Some((deref, inner, m))
            }
            other => {
                let msg = format!(
                    "a `[v](p)` match is by borrow: write `match &x`, or match a borrow (this is `{other}`)"
                );
                self.err(SRule::Type, scrutinee.span, msg);
                None
            }
        }
    }

    /// `x.[f]`: the place of field `f` under `x` (auto-dereferenced, as `x.g`), of type `f`.
    pub(super) fn lower_reflect_field(
        &mut self,
        base: &ast::Expr,
        f: &ast::Ident,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (base_expr, _) = self.lower_place_or_expr(base);
        if self.use_reflect_binder(f, true).is_none() {
            return self.error_node(span);
        }
        let ty = ITy::Param(f.name.clone());
        self.unify_expected(expected, &ty);
        let kind = ExprKind::ReflectField(Box::new(base_expr), f.name.clone());
        self.typed(kind, span, ty)
    }

    /// `b.name` (`Str`) or `b.index` (`usize`) on a loop binder `b`; `None` when `base` names
    /// no binder.
    pub(super) fn lower_binder_query(
        &mut self,
        base: &ast::Expr,
        field: &ast::Ident,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let ast::ExprKind::Name(id) = &base.kind else {
            return None;
        };
        let b = self.reflect_binder(&id.name)?.clone();
        self.env.nav.record_use(id.span, b.target());
        let Some(q) = query(&id.name, &field.name) else {
            let msg = format!(
                "a `comptime for` binder has `.name` and `.index`, not `.{}`",
                field.name
            );
            self.err(SRule::Type, field.span, msg);
            return Some(self.error_node(span));
        };
        let ty = match q {
            ReflectQuery::Name(_) => ITy::Str,
            _ => ITy::Fixed(IntTy::Usize),
        };
        self.unify_expected(expected, &ty);
        Some(self.typed(ExprKind::Reflect(q), span, ty))
    }

    /// `type_name::<T>()`: `T`'s declared name (`Str`).
    pub(super) fn lower_type_name(
        &mut self,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (Some([t]), []) = (targs, args) else {
            let msg = "`type_name` takes one type argument and no arguments: `type_name::<T>()`";
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        };
        let ty = self.lower_written_ty(t);
        self.unify_expected(expected, &ITy::Str);
        let kind = ExprKind::Reflect(ReflectQuery::TypeName(ty, t.span));
        self.typed(kind, span, ITy::Str)
    }

    /// `match &x { [v](p) => e₁, _ => e₂ }` (also `&mut x`, `[v]` without `(p)`, and `match r`
    /// for `r` a borrow, which matches `&*r`): `e₁` when `x` holds the variant `v` stands for,
    /// with `p` a borrow of `x`, else `e₂`.
    pub(super) fn lower_variant_match(
        &mut self,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
        arms: &[ast::Arm],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let shape = match arms {
            [first, second] => match (&first.pattern, &second.pattern) {
                (
                    ast::Pattern::Reflect {
                        variant, binder, ..
                    },
                    ast::Pattern::Wildcard(_),
                ) => Some((variant, binder.as_ref(), first, second)),
                _ => None,
            },
            _ => None,
        };
        let Some((variant, binder, then_arm, else_arm)) = shape else {
            let msg = "a `[v](p)` arm is the first of exactly two, the second `_ => …`";
            self.err(SRule::Match, span, msg);
            return self.error_node(span);
        };
        let Some((scrut_expr, scrut_ty, mutability)) = self.reflect_scrutinee(borrow, scrutinee)
        else {
            return self.error_node(span);
        };
        if self.use_reflect_binder(variant, false).is_none() {
            return self.error_node(span);
        }
        let arm_exp = match expected {
            Some(e) => e.clone(),
            None => self.infer.fresh_var(span, false),
        };
        let saved_moved = self.caps.moved();
        self.push_scope();
        let core_binder = binder.map(|p| {
            let ty = ITy::Borrow(mutability, Box::new(scrut_ty.clone()), None);
            (self.bind_local(&p.name, Some(p.span), ty), p.span)
        });
        let (then_e, then_ty) = self.lower_scoped(&then_arm.body, Some(&arm_exp));
        self.pop_scope();
        let then_moved = self.caps.end_branch(saved_moved);
        let (else_e, else_ty) = self.lower_scoped(&else_arm.body, Some(&arm_exp));
        self.caps.join(then_moved);
        let joined = match (&then_ty, &else_ty) {
            (ITy::Never, o) | (o, ITy::Never) => o.clone(),
            (a, b) => {
                self.infer.unify(a, b);
                self.infer.resolve(a)
            }
        };
        self.unify_expected(expected, &joined);
        let kind = ExprKind::VariantMatch {
            mutability,
            scrutinee: Box::new(scrut_expr),
            variant: variant.name.clone(),
            variant_span: variant.span,
            binder: core_binder,
            then: Box::new(then_e),
            otherwise: Box::new(else_e),
        };
        self.typed(kind, span, joined)
    }
}
