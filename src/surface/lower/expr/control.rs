//! Control flow (surface.md §5): `if`, `loop`, `while`, `for` over a range, a `Buf<T>`,
//! `[T]` or `[T; N]` borrow, a view's `chunks_exact(N)` or an `Iterator`, range values,
//! `return` and `break` values, and `?`.

use std::collections::HashSet;

use super::resolve::MISSING_CAP;
use super::types::{Shape, View};
use super::{BodyLowerer, LoopInfo, OPEN_OPTION_TRY};
use crate::surface::lower::Made;
use crate::surface::lower::env::ty_head;
use crate::surface::lower::ity::ITy;
use crate::surface::nav::{Target, TryExit};
use crate::surface::read::ast;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::{
    AMBIENT, ArrayOp, Expr, ExprId, ExprKind, IntTy, Lockstep, MatchArm, MatchMode, Mutability,
    RootEffect, Span, Stmt, Ty, VariantPat,
};

/// A conversion `?` makes: wrap the error by `variant` (a Core W name) of enum type `target`.
struct Conversion {
    variant: String,
    target: ITy,
}

/// What a `for` loop iterates: a range `lo..hi` (`inclusive`: `..=`), or the elements of a
/// `Buf<T>`, `[T]` or `[T; N]` place `base` (`view`), borrowed `&` or `&mut` (`mutable`).
#[derive(Clone)]
pub(super) enum ForSource<'a> {
    Range {
        lo: &'a ast::Expr,
        hi: &'a ast::Expr,
        inclusive: bool,
    },
    Buf {
        base: &'a ast::Expr,
        mutable: bool,
        view: View,
    },
}

impl BodyLowerer<'_> {
    /// The `return`s `?` made in this body (`lower_try`), error exits for drop elaboration.
    pub(super) fn take_try_exits(&mut self) -> HashSet<ExprId> {
        std::mem::take(&mut self.per.try_exits)
    }

    /// `e?` with `e: Result<T, X>`, in a function or closure whose result type is `Result<U, D>`:
    /// `match e { Ok(__v) => __v, Err(__e) => return Err(__e) }`, `__e` wrapped by `D`'s
    /// conversion variant `from V(X)` when `X` is not `D` (`converting_return`), Rust's rule.
    /// Elsewhere `match e { Ok(__v) => __v, Err(__e) => c.throw(__e) }`, `c` the `Throw<X>`
    /// capability §7 resolves; with none, `c.throw(D::V(__e))` for the one `D` among the
    /// `Throw<D>` in scope with a conversion variant `from V(X)` (`converting_throw`).
    /// With `e: Option<T>` (`lower_try_option`), in code returning an `Option`,
    /// `match e { Some(__v) => __v, None => return None }`. Where the `?` is expected to give a
    /// type in a region (`let b: Buf<u8> in s = d.read_all(p)?`) and `e`'s payload names a
    /// region its call leaves open (a region parameter only the callee's result names), `e` is
    /// lowered expecting its payload to be that type and is bound first, `let __qN = e;`, whose
    /// type its `let` writes, so the call's region is the expected one (decision 10800) in the
    /// surface's capabilities and in Core W.
    pub(super) fn lower_try(
        &mut self,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // The operand is lowered once; its type picks the form.
        let (scrut_expr, scrut_ty, held) = match self.try_operand_hint(inner, span, expected) {
            Some(hint) => self.hold_operand(inner, &hint),
            None => {
                let scrut_var = self.infer.fresh_var(span, false);
                let (e, t) = self.lower_expr(inner, Some(&scrut_var));
                self.infer.unify(&scrut_var, &t);
                (e, t, None)
            }
        };
        if let ITy::Named(n, _, args) = self.infer.shallow_resolve(&scrut_ty)
            && n == "Option"
            && let [payload] = &args[..]
        {
            let payload = payload.clone();
            let out = self.lower_try_option(scrut_expr, payload, span, expected);
            return self.held_by(held, out, span);
        }
        let ok_ty = match expected {
            Some(exp) if !matches!(exp, ITy::Unit | ITy::Never) => exp.clone(),
            _ => self.infer.fresh_var(span, false),
        };
        // Neither an `Option` nor a `Result`, nor a type inference may still make one.
        let other = match self.infer.shallow_resolve(&scrut_ty) {
            ITy::Var(_) | ITy::Error | ITy::Never => false,
            ITy::Named(n, ..) => n != "Result",
            _ => true,
        };
        if other {
            let msg = format!(
                "`?` takes an `Option` or a `Result`, and this is `{}`",
                self.infer.zonk_lossy(&scrut_ty)
            );
            self.err(SRule::Type, inner.span, msg);
            return self.error_node(span);
        }
        let err_ty = self.infer.fresh_var(span, true);
        let res_ty = ITy::result(ok_ty.clone(), err_ty.clone());
        self.infer.unify(&res_ty, &scrut_ty);
        let ret = self.infer.resolve(&self.ret_ty.clone());
        let exit = match &ret {
            ITy::Named(n, _, rargs) if n == "Result" && rargs.len() == 2 => {
                let d = rargs[1].clone();
                Err(self.converting_return(&err_ty, &d, &ret, span))
            }
            _ => {
                let err_now = self.infer.resolve(&err_ty);
                let throw_args = (self.env.decls).effect_iargs("Throw", vec![err_now.clone()]);
                Ok(match self.try_perform_cap("Throw", &throw_args, span) {
                    Ok(cap) => (cap, None),
                    Err(err) => {
                        let from = self.errors.len();
                        let out = self.converting_throw(err, &throw_args, &err_now, span);
                        if self.open_closure_result(&ret) {
                            let shown = self.infer.zonk_lossy(&err_now);
                            let how = format!(
                                "`?` returns its `Err` from a closure whose result type is a `Result`, and nothing has fixed this closure's yet: write it, `|…| -> Result<…, {shown}> {{ … }}`"
                            );
                            for e in &mut self.errors[from..] {
                                e.advice = Some(how.clone());
                            }
                        }
                        out
                    }
                })
            }
        };
        let ok_ty = self.infer.resolve(&ok_ty);
        let err_ty = self.infer.resolve(&err_ty);
        let v_expr = self.mk(ExprKind::Var("__v".into()), span, ok_ty.clone());
        let mut e_var = self.mk(ExprKind::Var("__e".into()), span, err_ty);
        let wrap = match &exit {
            Ok((_, wrap)) | Err(wrap) => wrap.as_ref(),
        };
        if let Some(Conversion { variant, target }) = wrap {
            e_var = self.wrap_variant(variant.clone(), target.clone(), e_var, span);
        }
        let throw = match exit {
            Ok((cap, _)) => {
                let throw = ExprKind::Perform {
                    cap,
                    op: "throw".into(),
                    args: vec![e_var],
                };
                self.mk(throw, span, ITy::Never)
            }
            // `return Err(__e)`: an error exit (surface.md §9.3), which consumes the
            // abort-implicit slots it leaves as an abort would.
            Err(_) => {
                let ret = self.infer.resolve(&self.ret_ty.clone());
                let err = Box::new(self.wrap_variant("Err".into(), ret, e_var, span));
                let exit = self.mk(ExprKind::Return(Some(err)), span, ITy::Never);
                self.per.try_exits.insert(exit.id);
                self.made.push(Made::TryExit {
                    at: span,
                    none: false,
                });
                exit
            }
        };
        let arm = |variant: &str, binder: &str, body| MatchArm {
            pats: vec![VariantPat {
                variant: variant.into(),
                variant_span: span,
                binders: vec![(binder.into(), span)],
                has_parens: true,
            }],
            body,
            span,
        };
        let arms = vec![arm("Ok", "__v", v_expr), arm("Err", "__e", throw)];
        self.unify_expected(expected, &ok_ty);
        let scrutinee = Box::new(scrut_expr);
        let kind = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee,
            arms,
        };
        let out = self.typed(kind, span, ok_ty);
        self.held_by(held, out, span)
    }

    /// What the operand `inner` of `?` (the receiver of `.expect(…)`, `.unwrap()`) is lowered
    /// expecting when the whole is expected to give a type naming a region other than the
    /// ambient one (`Buf<u8> in s`, `Box<Int> in s`) and `inner`, a `Result` or an `Option`, has
    /// a payload naming a region nothing fixed: that type with the expected payload. Read off
    /// `inner`'s type alone, so the call it makes takes its region from the expected type as a
    /// `let` of it would (decision 10800); `hold_operand` then binds it.
    pub(super) fn try_operand_hint(
        &mut self,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<ITy> {
        let exp = expected.filter(|e| {
            let mut regions = Vec::new();
            self.infer.zonk_lossy(e).regions(&mut regions);
            regions.iter().any(|r| r != AMBIENT)
        })?;
        let result = self.peek(inner, |s, t| match s.infer.shallow_resolve(t) {
            ITy::Named(n, _, args)
                if matches!((n.as_str(), args.len()), ("Result", 2) | ("Option", 1))
                    && s.infer.holds_open_region(&args[0]) =>
            {
                Some(n == "Result")
            }
            _ => None,
        })?;
        Some(match result {
            true => ITy::result(exp.clone(), self.infer.fresh_var(span, false)),
            false => ITy::option(exp.clone()),
        })
    }

    /// `inner` lowered expecting `hint` (`try_operand_hint`), and bound first: `let __qN =
    /// inner;`, whose type `finalize_block_ast` writes, so Core W fixes the call's region from
    /// it. Answers `__qN`, its type and the `let`, for `held_by`, which ends the scope of
    /// temporaries begun here: those lowered between the two may use `__qN`.
    pub(super) fn hold_operand(
        &mut self,
        inner: &ast::Expr,
        hint: &ITy,
    ) -> (Expr, ITy, Option<Stmt>) {
        let (init, ty) = self.lower_expr(inner, Some(hint));
        self.infer.unify(hint, &ty);
        self.next_b += 1;
        let name = format!("__q{}", self.next_b);
        self.made.push(Made::Temp {
            name: name.clone(),
            of: inner.span,
        });
        self.held_lets.insert(name.clone());
        let var = self.mk(ExprKind::Var(name.clone()), inner.span, ty.clone());
        let bind = Stmt::Let {
            name,
            ty: None,
            ty_span: Span::default(),
            init,
            span: inner.span,
        };
        self.push_stmt();
        (var, ty, Some(bind))
    }

    /// `out` after `held`, the `let` `hold_operand` made, when there is one.
    pub(super) fn held_by(
        &mut self,
        held: Option<Stmt>,
        (e, ty): (Expr, ITy),
        span: Span,
    ) -> (Expr, ITy) {
        let Some(bind) = held else { return (e, ty) };
        let mut stmts = vec![bind];
        stmts.append(&mut self.pop_stmt());
        let block = self.mk_block(stmts, Some(Box::new(e)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }

    /// `?`'s second step (surface.md §5), once no `Throw<X>` is in scope (`missing`, the `S-Cap`
    /// that says so; `throw_args`, `Throw<X>`'s arguments): the `Throw<D>` capability of the one
    /// `D` in scope with a conversion variant of field type `X` (`err`), and that variant. Two
    /// such `D` are `S-Cap` naming each; none is `missing`.
    fn converting_throw(
        &mut self,
        missing: SurfaceError,
        throw_args: &[ITy],
        err: &ITy,
        span: Span,
    ) -> (String, Option<Conversion>) {
        let mut found: Vec<Conversion> = Vec::new();
        for c in self.caps.providing("Throw") {
            let [d] = &c.args[..] else { continue };
            let target = self.infer.resolve(d);
            let ITy::Named(dn, _, _) = &target else {
                continue;
            };
            let Some(convs) = self.env.decls.conversions(dn) else {
                continue;
            };
            let ed = &(self.env.decls.enum_decl(dn).expect("declared"));
            let variant = (convs.iter()).map(|&i| &ed.variants[i]).find(|v| {
                let field = ITy::from_ty(&v.fields[0].0);
                ITy::same_up_to_regions(std::slice::from_ref(err), std::slice::from_ref(&field))
            });
            let same_target = |f: &Conversion| {
                ITy::same_up_to_regions(
                    std::slice::from_ref(&f.target),
                    std::slice::from_ref(&target),
                )
            };
            if let Some(v) = variant
                && !found.iter().any(same_target)
            {
                let variant = v.name.clone();
                found.push(Conversion { variant, target });
            }
        }
        match <[Conversion; 1]>::try_from(found) {
            Ok([conv]) => {
                let args = (self.env.decls).effect_iargs("Throw", vec![conv.target.clone()]);
                let cap = self.perform_cap("Throw", &args, span);
                let at = Span {
                    lo: span.hi.saturating_sub(1),
                    ..span
                };
                let shown = self.shown_variant(&conv.variant);
                self.env.nav.record_conversion(at, shown, TryExit::Throws);
                (cap, Some(conv))
            }
            Err(found) if found.is_empty() => {
                self.push_missing(missing, "Throw", None, throw_args, None);
                (MISSING_CAP.to_string(), None)
            }
            Err(found) => {
                let shown = self.infer.zonk_lossy(err);
                let each: Vec<String> = (found.iter())
                    .map(|c| format!("`{}`", self.shown_variant(&c.variant)))
                    .collect();
                let first = self.shown_variant(&found[0].variant);
                let msg = format!(
                    "`?` could wrap this `{shown}` error by {}, a `Throw` of each enum being in scope; pick one with `.map_err(|e| {first}(e))?`",
                    each.join(" or ")
                );
                self.err(SRule::Cap, span, msg);
                (MISSING_CAP.to_string(), None)
            }
        }
    }

    /// The conversion `?` makes on its return path (surface.md §5) from error type `err` to `d`,
    /// the error type of `ret`, the enclosing function's `Result<U, D>`: none when `err` unifies
    /// with `d`, else `D`'s one conversion variant `from V(X)` of field type `X` = `err`;
    /// neither is `S-Type`, naming both types.
    fn converting_return(
        &mut self,
        err: &ITy,
        d: &ITy,
        ret: &ITy,
        span: Span,
    ) -> Option<Conversion> {
        let snap = self.infer.snapshot();
        if self.infer.unify_up_to_regions(err, d) {
            self.infer.commit(snap);
            return None;
        }
        self.infer.rollback_to(snap);
        let (e, target) = (self.infer.resolve(err), self.infer.resolve(d));
        let variant = match &target {
            ITy::Named(dn, _, _) => (self.env.decls.conversions(dn).cloned().unwrap_or_default())
                .into_iter()
                .map(|i| &(self.env.decls.enum_decl(dn).expect("declared")).variants[i])
                .find(|v| {
                    let field = ITy::from_ty(&v.fields[0].0);
                    ITy::same_up_to_regions(std::slice::from_ref(&e), std::slice::from_ref(&field))
                })
                .map(|v| v.name.clone()),
            _ => None,
        };
        let Some(variant) = variant else {
            let (shown_e, shown_d) = (self.infer.zonk_lossy(&e), self.infer.zonk_lossy(&target));
            let shown_ret = self.infer.zonk_lossy(ret);
            self.err(
                SRule::Type,
                span,
                format!(
                    "`?` returns this `{shown_e}` error as the `Err` of `{shown_ret}`, and `{shown_d}` is not `{shown_e}` and has no conversion variant `from V({shown_e})`: add one to `{shown_d}`, or convert with `.map_err(|e| …)?`"
                ),
            );
            return None;
        };
        let at = Span {
            lo: span.hi.saturating_sub(1),
            ..span
        };
        let shown = self.shown_variant(&variant);
        self.env.nav.record_conversion(at, shown, TryExit::Returns);
        Some(Conversion { variant, target })
    }

    /// Variant `core` as the program writes it: `DashboardError::Sql`.
    fn shown_variant(&self, core: &str) -> String {
        let (en, _) = &(self.env.decls.variant(core).expect("declared"));
        let v = self.env.decls.variant_name(core).unwrap_or(core);
        format!("{}::{v}", self.env.scope.declared_name(en))
    }

    /// `variant(e)`, variant `variant` of enum type `target` built around `e`.
    fn wrap_variant(&mut self, variant: String, target: ITy, e: Expr, span: Span) -> Expr {
        let ITy::Named(_, _, args) = &target else {
            unreachable!("`converting_throw` keeps only enum targets")
        };
        let targs = args.iter().map(|t| (t.clone(), span)).collect();
        let call = ExprKind::Call {
            callee: variant,
            targs: Vec::new(),
            caps: Vec::new(),
            args: vec![e],
        };
        let expr = self.mk(call, span, target);
        self.per.targs_itys.insert(expr.id, targs);
        expr
    }

    /// `e?` with `e: Option<T>` (`scrut`, of payload type `payload`), Rust's rule: in code whose
    /// result is an `Option`, `match e { Some(__v) => __v, None => return None }`, the `return`
    /// an error exit (surface.md §9.3) as a `?` on a `Result`'s is. Elsewhere
    /// `S-Type`, naming `.ok_or(err)?`, which throws `err` on `None` through `Throw` as `?` on a
    /// `Result` does; the arm then types as `T`, so the code after it reports nothing more.
    fn lower_try_option(
        &mut self,
        scrut: Expr,
        payload: ITy,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let ret = self.infer.resolve(&self.ret_ty.clone());
        let returns_option = matches!(&ret, ITy::Named(n, _, _) if n == "Option");
        let none_arm = if returns_option {
            let none = Self::name_ast("None", span);
            let ret_ty = self.ret_ty.clone();
            let (value, _) = self.lower_exit_value(Some(&none), Some(&ret_ty));
            let exit = self.mk(ExprKind::Return(value), span, ITy::Never);
            self.per.try_exits.insert(exit.id);
            self.made.push(Made::TryExit {
                at: span,
                none: true,
            });
            exit
        } else if self.open_closure_result(&ret) {
            self.err(SRule::Type, span, OPEN_OPTION_TRY);
            self.open_option_tries.push((span, self.ret_ty.clone()));
            self.mk(ExprKind::Unit, span, ITy::Error)
        } else {
            let msg = self.option_try_msg(&ret);
            self.err(SRule::Type, span, msg);
            self.mk(ExprKind::Unit, span, ITy::Error)
        };
        let payload = self.infer.resolve(&payload);
        let v_expr = self.mk(ExprKind::Var("__v".into()), span, payload.clone());
        let arms = vec![
            MatchArm {
                pats: vec![VariantPat {
                    variant: "Some".into(),
                    variant_span: span,
                    binders: vec![("__v".into(), span)],
                    has_parens: true,
                }],
                body: v_expr,
                span,
            },
            MatchArm {
                pats: vec![VariantPat {
                    variant: "None".into(),
                    variant_span: span,
                    binders: Vec::new(),
                    has_parens: false,
                }],
                body: none_arm,
                span,
            },
        ];
        self.unify_expected(expected, &payload);
        let kind = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: Box::new(scrut),
            arms,
        };
        self.typed(kind, span, payload)
    }

    /// `a ?? b` with `a: Option<T>` (surface.md §5, decision 14981): `match a { Some(__v) => __v,
    /// None => b }`, `b` lowered as that arm's body, so it runs only on `None`, may diverge, and
    /// its `return` or `?` is the enclosing code's. The expected `U` constrains
    /// the payload and then `b` (decision 14982); where `U` names a region
    /// other than the ambient one and `a`'s payload one its call leaves open, `a` is bound
    /// first, as `?`'s operand is (`try_operand_hint`, decision 10800).
    pub(super) fn lower_coalesce(
        &mut self,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        (op, grouped): (Span, bool),
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let want = match expected {
            Some(exp) if !matches!(exp, ITy::Unit | ITy::Never) => exp.clone(),
            _ => self.infer.fresh_var(span, false),
        };
        let opt = ITy::option(want.clone());
        let hint = (self.try_operand_hint(lhs, span, expected))
            .filter(|h| matches!(h, ITy::Named(n, _, _) if n == "Option"));
        let (scrut, scrut_ty, held) = match hint {
            Some(hint) => self.hold_operand(lhs, &hint),
            None => {
                // Not `opt`: a region the call's arguments fix is theirs, and a mismatch with
                // the expected type is the checker's `W-Type` at the call, as for `?`.
                let var = self.infer.fresh_var(span, false);
                let (e, t) = self.lower_expr(lhs, Some(&var));
                self.infer.unify(&var, &t);
                (e, t, None)
            }
        };
        let payload = match self.infer.shallow_resolve(&scrut_ty).clone() {
            ITy::Named(n, _, args) if n == "Option" && args.len() == 1 => {
                self.infer.unify(&want, &args[0]);
                args[0].clone()
            }
            ITy::Var(_) if self.infer.unify(&opt, &scrut_ty) => want,
            ITy::Error => ITy::Error,
            other => {
                let shown = match &other {
                    ITy::Var(_) => "no `Option`".to_string(),
                    _ => format!("`{}`", self.infer.zonk_lossy(&other)),
                };
                let fix = match &other {
                    ITy::Named(n, _, _) if n == "Result" => {
                        "on a `Result`, write `r.ok() ?? d`, or `r.unwrap_or(d)`"
                    }
                    _ if buf_get(&scrut) => BUF_GET,
                    ITy::Bool if !grouped && matches!(lhs.kind, ast::ExprKind::Binary(..)) => {
                        "`??` binds looser than a comparison and `&&`, so parenthesise the default, `a == (b ?? d)`"
                    }
                    _ => "`match` on the value instead",
                };
                let msg = format!("`??` takes an `Option` on its left, and this is {shown}: {fix}");
                self.err(SRule::Type, lhs.span, msg);
                ITy::Error
            }
        };
        let (none_body, none_ty) = self.lower_arm_body(rhs, &payload);
        // `a ?? b` of two `Option`s: the first that holds a value is `a.or(b)`.
        if !self.infer.unify(&payload, &none_ty)
            && let ITy::Named(n, _, args) = self.infer.shallow_resolve(&none_ty).clone()
            && n == "Option"
            && args.len() == 1
            && self.infer.unify(&payload, &args[0])
        {
            let of = self.infer.literal_default(&payload);
            let shown = self.infer.zonk_lossy(of.as_ref().unwrap_or(&payload));
            let msg = format!(
                "`a ?? d` is `a`'s payload or `d`, so `d` has type `{shown}`, and this is an `Option<{shown}>`: the first of two `Option`s that holds a value is `a.or(b)`, both evaluated, or `a.or_else(|| b)`"
            );
            let at = |lo: u32| Span { lo, hi: lo, ..span };
            let mut edits = vec![(op, ".or(".to_string()), (at(span.hi), ")".to_string())];
            if !grouped && !super::tight(lhs) {
                edits.insert(0, (at(lhs.span.lo), "(".to_string()));
                match op.lo == lhs.span.hi {
                    true => edits[1].1.insert(0, ')'),
                    false => edits.insert(1, (at(lhs.span.hi), ")".to_string())),
                }
            }
            let mut err = SurfaceError::new(SRule::Type, rhs.span, msg);
            err.fix = Some(Box::new(crate::surface::EditFix {
                title: "take the first that holds a value".to_string(),
                applicable: true,
                edits,
            }));
            self.errors.push(err);
            let out = self.error_node(span);
            return self.held_by(held, out, span);
        }
        let payload = self.infer.resolve(&payload);
        let v_expr = self.mk(ExprKind::Var("__v".into()), span, payload.clone());
        let arms = vec![
            MatchArm {
                pats: vec![VariantPat {
                    variant: "Some".into(),
                    variant_span: span,
                    binders: vec![("__v".into(), span)],
                    has_parens: true,
                }],
                body: v_expr,
                span,
            },
            MatchArm {
                pats: vec![VariantPat {
                    variant: "None".into(),
                    variant_span: span,
                    binders: Vec::new(),
                    has_parens: false,
                }],
                body: none_body,
                span,
            },
        ];
        self.unify_expected(expected, &payload);
        let kind = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: Box::new(scrut),
            arms,
        };
        let out = self.typed(kind, span, payload);
        self.held_by(held, out, span)
    }

    /// Whether `ret`, the resolved result type, is a closure literal's that nothing has fixed
    /// yet: there `?` cannot tell that it returns, and its message says to write the type.
    fn open_closure_result(&self, ret: &ITy) -> bool {
        self.in_closure && matches!(ret, ITy::Var(_))
    }

    /// `if cond { then } else { els }`; `els` is a block, or the `if` or `match` of an `else if`.
    pub(super) fn lower_if(
        &mut self,
        cond: &ast::Expr,
        then: &ast::Block,
        els: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let cond = self.lower_expr(cond, Some(&ITy::Bool));
        self.lower_if_on(cond, then, els, span, expected)
    }

    /// `lower_if` whose condition is lowered already, with its type.
    fn lower_if_on(
        &mut self,
        (cond_expr, cond_ty): (Expr, ITy),
        then: &ast::Block,
        els: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        self.infer.unify(&ITy::Bool, &cond_ty);
        match els {
            None => {
                // `if c { a }` -> `if c { a } else { () }` (`a` must be `Unit`)
                let saved_moved = self.caps.moved();
                let (then_b, then_ty) = self.lower_block(then, Some(&ITy::Unit));
                self.infer.unify(&ITy::Unit, &then_ty);
                self.caps.restore(saved_moved);
                let unit_expr = self.mk(ExprKind::Unit, span, ITy::Unit);
                let else_b = self.mk_block(Vec::new(), Some(Box::new(unit_expr)), span, span);
                self.unify_expected(expected, &ITy::Unit);
                self.typed(
                    ExprKind::If(Box::new(cond_expr), then_b, else_b),
                    span,
                    ITy::Unit,
                )
            }
            Some(els_expr) => {
                let branch_exp = match expected {
                    Some(e) => Some(e.clone()),
                    None => Some(self.infer.fresh_var(span, false)),
                };
                let saved_moved = self.caps.moved();
                let (then_b, then_ty) = self.lower_block(then, branch_exp.as_ref());
                let then_moved = self.caps.end_branch(saved_moved);
                let (else_b, else_ty) = match &els_expr.kind {
                    ast::ExprKind::Block(eb) => self.lower_block(eb, branch_exp.as_ref()),
                    // An `else if`'s condition runs only where the conditions before it failed,
                    // so its temporaries are its own, as a `while`'s are; an `else if let`'s
                    // live as long as what its pattern binds.
                    _ => {
                        let (e_inner, e_t) = match &els_expr.kind {
                            ast::ExprKind::If { cond, then, els } => {
                                let cond = self.lower_scoped(cond, Some(&ITy::Bool));
                                let (els, at) = (els.as_deref(), els_expr.span);
                                self.lower_if_on(cond, then, els, at, branch_exp.as_ref())
                            }
                            _ => self.lower_scoped(els_expr, branch_exp.as_ref()),
                        };
                        let b = self.mk_block(
                            Vec::new(),
                            Some(Box::new(e_inner)),
                            els_expr.span,
                            els_expr.span,
                        );
                        (b, e_t)
                    }
                };
                self.caps.join(then_moved);
                let joined = match (&then_ty, &else_ty) {
                    (ITy::Never, o) => o.clone(),
                    (o, ITy::Never) => o.clone(),
                    (a, b) => {
                        self.infer.unify(a, b);
                        self.infer.resolve(a)
                    }
                };
                self.unify_expected(expected, &joined);
                self.typed(
                    ExprKind::If(Box::new(cond_expr), then_b, else_b),
                    span,
                    joined,
                )
            }
        }
    }

    /// Enters a loop whose `break` value is a `break_ty`, declaring its label, when it has one,
    /// in the navigation index.
    fn enter_loop(&mut self, label: Option<&ast::Ident>, break_ty: ITy) {
        let shared_else = label.is_some_and(|l| l.name.starts_with(ast::ELSE));
        let label = label.map(|l| {
            let at = label_name(l.span);
            if !shared_else {
                self.env.nav.record_decl(Target::Label(at), at);
            }
            (l.name.clone(), at)
        });
        self.loops.push(LoopInfo {
            label,
            break_ty,
            broken: false,
            shared_else,
            named: None,
        });
    }

    /// The Core W label of a `break` or `continue` whose written label is `label`. One with none
    /// inside a shared `else`'s round names the loop it leaves, which is around that round.
    pub(super) fn exit_label(&mut self, label: Option<&ast::Ident>) -> Option<String> {
        if let Some(l) = label {
            return Some(l.name.clone());
        }
        if !self.loops.last()?.shared_else {
            return None;
        }
        let at = self.loops.iter().rposition(|li| !li.shared_else)?;
        let li = &mut self.loops[at];
        if li.label.is_none() && li.named.is_none() {
            li.named = Some(format!("__loop{at}"));
        }
        li.core_label()
    }

    /// The loop a `break` or `continue` leaves: the one `label` names, recorded as a use of its
    /// label, else the innermost.
    pub(super) fn exited_loop(&mut self, label: Option<&ast::Ident>) -> Option<&mut LoopInfo> {
        let Some(l) = label else {
            return self.loops.iter_mut().rev().find(|li| !li.shared_else);
        };
        let named = |li: &&mut LoopInfo| li.label.as_ref().is_some_and(|(n, _)| *n == l.name);
        let li = self.loops.iter_mut().rev().find(named)?;
        if let Some((_, at)) = &li.label
            && !li.shared_else
        {
            self.env
                .nav
                .record_use(label_name(l.span), Target::Label(*at));
        }
        Some(li)
    }

    pub(super) fn lower_loop(
        &mut self,
        label: Option<&ast::Ident>,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let break_ty = match expected {
            Some(e) if *e != ITy::Never => e.clone(),
            _ => self.infer.fresh_var(span, false),
        };
        self.enter_loop(label, break_ty.clone());
        let (b, _) = self.lower_block(body, None);
        let li = self.loops.pop().expect("entered above");
        let (core, broken) = (li.core_label(), li.broken);
        let out_ty = match self.infer.shallow_resolve(&break_ty) {
            // Nothing leaves it; a `break`'s type may still be unsolved, as a literal's is.
            ITy::Var(_) if !broken => ITy::Never,
            resolved => resolved.clone(),
        };
        self.typed(ExprKind::Loop(core, b), span, out_ty)
    }

    /// `while c { b }`: `loop { if c { b } else { break } }`.
    pub(super) fn lower_while(
        &mut self,
        label: Option<&ast::Ident>,
        cond: &ast::Expr,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // `while c { b }` -> `loop { if c { b } else { break } }`
        self.enter_loop(label, ITy::Unit);
        let (cond_expr, cond_ty) = self.lower_scoped(cond, Some(&ITy::Bool));
        self.infer.unify(&ITy::Bool, &cond_ty);
        let (then_b, then_ty) = self.lower_block(body, Some(&ITy::Unit));
        self.infer.unify(&ITy::Unit, &then_ty);
        let core = self.loops.pop().and_then(|li| li.core_label());

        let brk_expr = self.mk(ExprKind::Break(None, None), span, ITy::Never);
        let else_b = self.mk_block(Vec::new(), Some(Box::new(brk_expr)), span, span);
        let if_expr = self.mk(
            ExprKind::If(Box::new(cond_expr), then_b, else_b),
            span,
            ITy::Unit,
        );
        let loop_b = self.mk_block(Vec::new(), Some(Box::new(if_expr)), span, span);
        self.unify_expected(expected, &ITy::Unit);
        self.typed(ExprKind::Loop(core, loop_b), span, ITy::Unit)
    }

    /// `while let p = e { b }`: `loop { match e { p => { b }, _ => break } }`, `arms` those two;
    /// the `match` is the loop's whole body, so `e`'s temporaries are each round's.
    pub(super) fn lower_while_let(
        &mut self,
        label: Option<&ast::Ident>,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
        arms: &[ast::Arm],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        self.enter_loop(label, ITy::Unit);
        self.push_stmt();
        let form = ast::MatchForm::IfLet;
        let (step, _) = self.lower_match(borrow, scrutinee, arms, form, span, Some(&ITy::Unit));
        let pre = self.pop_stmt();
        let core = self.loops.pop().and_then(|li| li.core_label());

        let loop_b = self.mk_block(pre, Some(Box::new(step)), span, span);
        self.unify_expected(expected, &ITy::Unit);
        self.typed(ExprKind::Loop(core, loop_b), span, ITy::Unit)
    }

    /// The value of a `return` or `break`, checked against `target`, its function's result or
    /// its loop's; none is `()`.
    pub(super) fn lower_exit_value(
        &mut self,
        val: Option<&ast::Expr>,
        target: Option<&ITy>,
    ) -> (Option<Box<Expr>>, ITy) {
        let (ve, vt) = match val {
            Some(v) => {
                let (ve, vt) = self.lower_expr(v, target);
                // A `return`'s (or `break`'s) declared reference weakens as an argument does.
                let (ve, vt) = match target {
                    Some(t) => self.weaken_arg(t, &[], ve, vt),
                    None => (ve, vt),
                };
                (Some(Box::new(ve)), vt)
            }
            None => (None, ITy::Unit),
        };
        if let Some(t) = target {
            self.infer.unify(t, &vt);
        }
        (ve, vt)
    }

    /// `for var in source { body }`: a Core W counted `for` for a range and for a `Buf<T>`. A range
    /// binds `var` to the counter; a buffer binds it to the element borrow `&v[__i]` (`&mut v[__i]`)
    /// over the counter `__i` in `0..v.len`, whose length the loop reads once at entry.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_for(
        &mut self,
        label: Option<&ast::Ident>,
        var: &ast::Ident,
        source: ForSource<'_>,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (lo_expr, hi_expr, elem_ty, inclusive) = match source {
            ForSource::Range { lo, hi, inclusive } => {
                let (lo_expr, hi_expr, elem_ty) = self.lower_arith_operands(lo, hi, None);
                if matches!(self.infer.shallow_resolve(&elem_ty), ITy::Var(_))
                    && !self.infer.is_literal(&elem_ty)
                {
                    self.err(
                        SRule::Type,
                        span,
                        "range bound type in `for` is unknown; annotate",
                    );
                }
                (lo_expr, hi_expr, elem_ty, inclusive)
            }
            ForSource::Buf { base, ref view, .. } => {
                let zero = ast::Expr {
                    kind: ast::ExprKind::Int(0, Some(IntTy::Usize)),
                    span,
                };
                let len = ast::Expr {
                    kind: ast::ExprKind::Field(
                        Box::new(base.clone()),
                        ast::Ident {
                            name: "len".to_string(),
                            span,
                        },
                    ),
                    span,
                };
                // An array's length is its type's `N`.
                let len = Self::array_len_ast(view, span).unwrap_or(len);
                let (lo_expr, _) = self.lower_expr(&zero, None);
                let (hi_expr, _) = self.lower_expr(&len, None);
                (lo_expr, hi_expr, ITy::Fixed(IntTy::Usize), false)
            }
        };
        let resolved_elem = self.infer.shallow_resolve(&elem_ty).clone();
        self.enter_loop(label, ITy::Unit);
        self.push_scope();
        let mut stmts = Vec::new();
        let counter = if let ForSource::Buf {
            base,
            mutable,
            view,
        } = source
        {
            // `let x = &v[__i];` (`&mut v[__i]`): the element borrow, whose `requires __i < v.len`
            // the loop's facts discharge; `__i` is the counter.
            let counter = self.bind_local("__i", None, ITy::Fixed(IntTy::Usize));
            let idx = ast::Expr {
                kind: ast::ExprKind::Name(ast::Ident {
                    name: "__i".to_string(),
                    span,
                }),
                span,
            };
            let (elem, elem_ty) = match view.shape {
                Shape::Array { .. } => {
                    self.lower_array_borrow(mutable, base, view, &idx, span, None)
                }
                _ => self.lower_buf_borrow(mutable, base, view, &idx, span, None),
            };
            let name = self.bind_local(&var.name, Some(var.span), elem_ty);
            stmts.push(Stmt::Let {
                name,
                ty: None,
                ty_span: Span::default(),
                init: elem,
                span,
            });
            (counter, span)
        } else {
            // A synthetic counter spans the loop; its reads must not capture source identifiers.
            let at = (var.span != span).then_some(var.span);
            let name = self.bind_local(&var.name, at, resolved_elem);
            (name, var.span)
        };
        let (mut user_block, user_ty) = self.lower_block_in_current_scope(body, Some(&ITy::Unit));
        self.infer.unify(&ITy::Unit, &user_ty);
        stmts.append(&mut user_block.stmts);
        let body_block = self.mk_block(stmts, user_block.tail, body.span, body.end);
        self.pop_scope();
        let core = self.loops.pop().and_then(|li| li.core_label());
        let (var, var_span) = counter;
        let for_kind = ExprKind::For {
            label: core,
            var,
            var_span,
            lo: Box::new(lo_expr),
            hi: Box::new(hi_expr),
            inclusive,
            body: body_block,
        };
        self.unify_expected(expected, &ITy::Unit);
        self.typed(for_kind, span, ITy::Unit)
    }

    /// `for var in iter` without `..`: the counted loop over a `Buf<T>` or `[T]` borrow, the
    /// chunk loop of `s.chunks_exact(N)`, or else the pull loop over an `Iterator` value or a
    /// cursor; `&e` (`&mut e`) of any other type with an inherent `iter` (`iter_mut`) pulls
    /// `e.iter()` (`e.iter_mut()`), and `&e` of a type with neither form is `S-Type`.
    pub(super) fn lower_for_each(
        &mut self,
        label: Option<&ast::Ident>,
        var: &ast::Ident,
        iter: &ast::Expr,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let ast::ExprKind::MethodCall {
            recv,
            method,
            targs: None,
            args,
        } = &iter.kind
            && method.name == "chunks_exact"
        {
            return self.lower_for_chunks(label, var, recv, args, body, span, expected);
        }
        if let Some((held, range)) = self.state_range(iter) {
            let each = ast::ExprKind::ForEach {
                label: label.cloned(),
                var: var.clone(),
                iter: Box::new(range),
                body: body.clone(),
            };
            let whole = block(vec![held], Some(mk(each, span)), span);
            return self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected);
        }
        let (place, borrowed) = loop_source(iter);
        let view = self.view_of(place);
        let array = view.is_array();
        if let Shape::Range { inclusive } = view.shape {
            if borrowed.is_some() {
                let msg = "a range is a `copy` value, which a `for` counts through as it is: `for x in r`, without the borrow";
                self.err(SRule::Type, iter.span, msg);
                return self.error_node(span);
            }
            let counted = |r: &ast::Expr| {
                let end = |f: &str| {
                    let field = ast::ExprKind::Field(Box::new(r.clone()), ident(f, iter.span));
                    Box::new(mk(field, iter.span))
                };
                let each = ast::ExprKind::For {
                    label: label.cloned(),
                    var: var.clone(),
                    lo: end("start"),
                    hi: end("end"),
                    inclusive,
                    body: body.clone(),
                };
                mk(each, span)
            };
            if stable_path(iter) {
                return self.lower_expr(&counted(iter), expected);
            }
            self.next_b += 1;
            let c = format!("__c{}", self.next_b);
            self.made.push(Made::Temp {
                name: c.clone(),
                of: iter.span,
            });
            let each = counted(&name(&c, iter.span));
            let whole = block(vec![let_(&c, iter.clone(), iter.span)], Some(each), span);
            return self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected);
        }
        if !view.is_view() && !array {
            let borrowed = borrowed.or_else(|| self.held_borrow(place));
            if let Some(mutable) = borrowed
                && self.indexable(place, mutable)
            {
                self.next_b += 1;
                let (c, i) = (format!("__c{}", self.next_b), format!("__i{}", self.next_b));
                let made = Made::ForIter {
                    name: c.clone(),
                    iter: iter.span,
                    call: span,
                };
                self.made.push(made);
                let looped = indexed_loop((&c, &i), label, var, (place, mutable), body, span);
                return self.lower_expr(&looped, expected);
            }
            // `&e` (`&mut e`) whose type has an inherent `iter(&self)` (`iter_mut(&mut self)`:
            // `HashMap`) pulls its iterator or cursor; any other `iter` is pulled itself, but a
            // shared borrow, which no `next` can advance, is `S-Type` naming what its type lacks
            // (unless `e` is in error, which the pull reports).
            let cursor = match borrowed {
                Some(mutable) => match self.lends(place, mutable) {
                    Ok(()) => {
                        let m = if mutable { "iter_mut" } else { "iter" };
                        Some(method(place.clone(), m, Vec::new(), iter.span))
                    }
                    Err(None) => None,
                    Err(Some(shown)) => {
                        let msg = format!(
                            "`for … in &e` iterates a type with an inherent `iter(&self)` method or an indexed form (inherent `len()` and `get(i: usize)`), and `{shown}` has neither: give it an `iter(&self)` returning an iterator, or loop over an iterator written out"
                        );
                        self.err(SRule::Type, iter.span, msg);
                        return self.error_node(span);
                    }
                },
                None => None,
            };
            let source = cursor.as_ref().unwrap_or(iter);
            self.next_b += 1;
            let it = format!("__it{}", self.next_b);
            let made = Made::ForIter {
                name: it.clone(),
                iter: iter.span,
                call: span,
            };
            self.made.push(made);
            let pull = pull_loop(&it, label, var, source, body, span);
            return self.lower_expr(&pull, expected);
        }
        // An index can change in the body; read the source once, even for `&rows[i]`. A `Panic`
        // checks each read of a path no fact names, so the body may write it, as it may a local
        // it loops over.
        let unnamed = !array && !self.caps.has(RootEffect::Panic) && self.nameless(place);
        if (borrowed.is_some() || view.borrow.is_some()) && (!stable_path(place) || unnamed) {
            // A place that is a borrow is reborrowed: a borrow of it would be no view.
            let source = match (borrowed, view.borrow) {
                (Some(m), Some(_)) => reborrow(m, place, iter.span),
                (None, Some(m)) if unnamed => reborrow(m, place, iter.span),
                _ => iter.clone(),
            };
            self.next_b += 1;
            let c = format!("__c{}", self.next_b);
            self.made.push(Made::Temp {
                name: c.clone(),
                of: iter.span,
            });
            let each = mk(
                ast::ExprKind::ForEach {
                    label: label.cloned(),
                    var: var.clone(),
                    iter: Box::new(name(&c, iter.span)),
                    body: body.clone(),
                },
                span,
            );
            let whole = block(vec![let_(&c, source, iter.span)], Some(each), span);
            return self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected);
        }
        let Some(mutable) = borrowed.or(view.borrow) else {
            match view.shape {
                // An array of `copy` elements is iterated by value, as Rust 2021's: the array is
                // copied once into a local, `{ let c = a; for e in &c { let x = *e; body } }`, so
                // the body may write `a` and each `x` is the element as it was at entry.
                Shape::Array {
                    copy_elem: true, ..
                } => {
                    self.next_b += 1;
                    let (c, e) = (format!("__c{}", self.next_b), format!("__e{}", self.next_b));
                    self.made.push(Made::Temp {
                        name: c.clone(),
                        of: iter.span,
                    });
                    let (each_var, each_body) = match var.name.as_str() {
                        "_" => (var.clone(), body.clone()),
                        _ => {
                            let read = mk(
                                ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(name(&e, span))),
                                var.span,
                            );
                            let bind = ast::Stmt::Let {
                                name: var.clone(),
                                ty: None,
                                init: read,
                                span: var.span,
                            };
                            let inner = mk(ast::ExprKind::Block(body.clone()), body.span);
                            (
                                ident(&e, var.span),
                                block(vec![bind], Some(inner), body.span),
                            )
                        }
                    };
                    let lent = mk(
                        ast::ExprKind::Borrow(false, Box::new(name(&c, iter.span))),
                        iter.span,
                    );
                    let each = mk(
                        ast::ExprKind::ForEach {
                            label: label.cloned(),
                            var: each_var,
                            iter: Box::new(lent),
                            body: each_body,
                        },
                        span,
                    );
                    let whole = block(vec![let_(&c, iter.clone(), iter.span)], Some(each), span);
                    return self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected);
                }
                // An element type still open here (`[None, None]` before the write that fixes
                // it) does not yet say whether the elements are `copy`: the loop is decided
                // only from a known type, so the error says to write it.
                Shape::Array { .. } if self.elem_open(place) => {
                    let msg = "the element type of this array is not known at the loop, so whether `for x in a` gives each element's value (`copy` elements) or must borrow the array is not decided: write the array's type, `let a: [T; N] = …`";
                    self.err(SRule::Type, span, msg)
                }
                // No by-value iterator moves elements out of an array. Which borrow checks
                // depends on what the body does with `x`, so the help is words, no edit.
                Shape::Array { .. } => {
                    let msg = "an array of elements that are not `copy` is iterated by reference: `for x in &a` gives each element as `&T`, `for x in &mut a` as `&mut T` to change it";
                    self.err(SRule::Type, span, msg)
                }
                _ => self.err(
                    SRule::Type,
                    span,
                    "a `Buf` is iterated by reference: write `for x in &v`",
                ),
            }
            return self.error_node(span);
        };
        let source = ForSource::Buf {
            base: place,
            mutable,
            view,
        };
        self.lower_for(label, var, source, body, span, expected)
    }

    /// Whether `place` is a path from the `self` of a handler's clause or `finally`, or of a
    /// `drop` body: no fact names what it holds (core.md R-EntryFact), so a loop that must prove
    /// its reads binds the borrow first and its facts name the local.
    fn under_state(&self, place: &ast::Expr) -> bool {
        match &place.kind {
            ast::ExprKind::Name(id) => id.name == "self" && !self.in_method,
            ast::ExprKind::Field(base, _) => self.under_state(base),
            _ => false,
        }
    }

    /// A source `&place[lo..hi]`, `place` a path `under_state`, where no `Panic` checks the
    /// range: the `let` that binds `place`'s borrow, and the range of that local, whose bounds
    /// its facts prove.
    fn state_range(&mut self, e: &ast::Expr) -> Option<(ast::Stmt, ast::Expr)> {
        let ast::ExprKind::Borrow(mutable, range) = &e.kind else {
            return None;
        };
        let ast::ExprKind::Index {
            base,
            index: index @ ast::IndexArg::Range { .. },
        } = &range.kind
        else {
            return None;
        };
        if !self.under_state(base) || self.caps.has(RootEffect::Panic) {
            return None;
        }
        let view = self.view_of(base);
        if !view.is_view() {
            return None;
        }
        self.next_b += 1;
        let c = format!("__c{}", self.next_b);
        self.made.push(Made::Temp {
            name: c.clone(),
            of: base.span,
        });
        let held = match view.borrow {
            Some(_) => reborrow(*mutable, base, base.span),
            None => mk(ast::ExprKind::Borrow(*mutable, base.clone()), base.span),
        };
        let of_local = ast::ExprKind::Index {
            base: Box::new(name(&c, base.span)),
            index: index.clone(),
        };
        let of_local = Box::new(mk(of_local, range.span));
        let lent = mk(ast::ExprKind::Borrow(*mutable, of_local), e.span);
        Some((let_(&c, held, base.span), lent))
    }

    /// Whether no fact names the length of the path `place`: it is `under_state`, or a field
    /// reached through a `Box`.
    fn nameless(&mut self, place: &ast::Expr) -> bool {
        self.under_state(place) || self.boxed(place)
    }

    /// Whether the path `place` passes through a `Box`.
    fn boxed(&mut self, place: &ast::Expr) -> bool {
        let ast::ExprKind::Field(base, _) = &place.kind else {
            return false;
        };
        let here = self.peek(base, |s, t| {
            let mut t = s.infer.shallow_resolve(t);
            while let ITy::Borrow(_, inner, _) = t {
                t = s.infer.shallow_resolve(inner);
            }
            matches!(t, ITy::Boxed(..))
        });
        here || self.boxed(base)
    }

    /// Whether a length fact can name `place`.
    fn named(&mut self, place: &ast::Expr) -> bool {
        stable_path(place) && !self.nameless(place)
    }

    /// One counted loop. Bind all its elements before introducing any pattern names: a
    /// binder may shadow a later source, never another binder in the same header.
    pub(super) fn lower_for_zip(
        &mut self,
        label: Option<&ast::Ident>,
        clauses: &[ast::ZipClause],
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let Some(k) = self.lone_iterator(clauses) {
            return self.lower_for_counted(k, label, clauses, body, span, expected);
        }
        self.next_b += 1;
        let b = self.next_b;
        let i = format!("__z{b}");
        self.made.push(Made::Index {
            name: i.clone(),
            at: span,
        });
        let ranges: Vec<_> = (clauses.iter())
            .map(|c| match &c.source {
                ast::ZipSource::Items(e) => self.state_range(e),
                ast::ZipSource::Range { .. } => None,
            })
            .collect();
        let mut lets = Vec::new();
        let mut binds = Vec::new();
        let mut patterns = Vec::new();
        let mut sized = Vec::new();
        // Each shared source that is a path `under_state`, and the local its borrow is held in:
        // written again it is that local, so their lengths are one.
        let mut states: Vec<(ast::Expr, ast::Expr)> = Vec::new();
        let panics = self.caps.has(RootEffect::Panic);
        if self.bound_twice(clauses) {
            return self.error_node(span);
        }
        for (k, c) in clauses.iter().enumerate() {
            let local = format!("__z{b}_{k}");
            let init = match &c.source {
                ast::ZipSource::Range { hi: Some(hi), .. } => {
                    let msg = "a range with an end stands beside counters `lo..` alone in a lockstep `for`: beside a source with a length, write the counter `lo..`, which the loop runs as long as that source";
                    self.err(SRule::Type, hi.span, msg);
                    return self.error_node(span);
                }
                ast::ZipSource::Range { lo, hi: None, .. } => {
                    let Some(value) = self.counter(lo, &local, &i, &mut lets) else {
                        return self.error_node(span);
                    };
                    value
                }
                ast::ZipSource::Items(e) => {
                    let e = match &ranges[k] {
                        Some((held, range)) => {
                            lets.push(held.clone());
                            range
                        }
                        None => &**e,
                    };
                    let (place, borrowed) = loop_source(e);
                    let view = self.view_of(place);
                    let indexed = view.is_view() || view.is_array();
                    let Some(mutable) = borrowed.or(view.borrow).filter(|_| indexed) else {
                        // A source in error (`&m[1..]` of a map, `&nope`) reports that error
                        // alone.
                        let error = self.peek(place, |s, t| {
                            let mut t = s.infer.shallow_resolve(t);
                            while let ITy::Borrow(_, inner, _) = t {
                                t = s.infer.shallow_resolve(inner);
                            }
                            *t == ITy::Error
                        });
                        if error {
                            self.lower_expr(e, None);
                            return self.error_node(span);
                        }
                        let msg = "a source of a lockstep `for` is a borrow of a `Buf<T>`, a `[T]` or an array (`&a`, `&mut a`, or an `a` of borrow type), or a counter `lo..`; an iterator, which has no length to check, stands beside counters alone, and two go together as `a.zip(b)`";
                        self.err(SRule::Type, e.span, msg);
                        return self.error_node(span);
                    };
                    // A Buf's length facts name its place, not another borrow of that place.
                    let base = if !panics
                        && matches!(view.shape, Shape::Buf { .. })
                        && self.named(place)
                    {
                        place.clone()
                    } else if let Some((_, held)) =
                        (states.iter()).find(|(p, _)| !panics && !mutable && same_path(p, place))
                    {
                        held.clone()
                    } else {
                        let held = if view.borrow.is_some()
                            && (mutable || borrowed.is_some())
                            && !borrows_range(e)
                        {
                            reborrow(mutable, place, e.span)
                        } else {
                            e.clone()
                        };
                        lets.push(let_(&local, held, e.span));
                        self.made.push(Made::Temp {
                            name: local.clone(),
                            of: e.span,
                        });
                        let held = name(&local, e.span);
                        if !mutable && self.under_state(place) {
                            states.push((place.clone(), held.clone()));
                        }
                        held
                    };
                    let at = ast::ExprKind::Index {
                        base: Box::new(base.clone()),
                        index: ast::IndexArg::Elem(Box::new(name(&i, e.span))),
                    };
                    // A later source's reads are at its clause, apart from the calls `e` makes.
                    let site = match sized.is_empty() {
                        true => e.span,
                        false => Span {
                            lo: c.pattern.span().lo,
                            ..e.span
                        },
                    };
                    let len = Self::array_len_ast(&view, e.span);
                    // `(*out).len()` is `out.len()`.
                    let place = match &place.kind {
                        ast::ExprKind::Unary(ast::UnOp::Deref, p) => p,
                        _ => place,
                    };
                    sized.push((base, len, e.span, site, place));
                    mk(ast::ExprKind::Borrow(mutable, Box::new(mk(at, site))), site)
                }
            };
            let temp = self.item_temp(b, k, &c.pattern);
            binds.push(let_(&temp, init, c.pattern.span()));
            patterns.push(bind_item(&c.pattern, &temp));
        }
        let Some(((first, first_len, .., first_place), rest)) = sized.split_first() else {
            let msg = "a lockstep `for` of counters alone has no end: give one of them its end, `lo..hi`, or give the loop a source with a length, a borrow of a `Buf<T>`, a `[T]` or an array";
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        };
        let len = |of: &ast::Expr, at: Span| method(of.clone(), "len", Vec::new(), at);
        for (local, written, at, site, place) in rest {
            let postfix = |p: &ast::Expr| {
                let call = matches!(
                    p.kind,
                    ast::ExprKind::Call { .. } | ast::ExprKind::MethodCall { .. }
                );
                (stable_path(p) || call).then_some(p.span)
            };
            self.made.push(Made::Lockstep(Box::new(Lockstep {
                site: *site,
                source: *at,
                places: [postfix(first_place), postfix(place)],
                named: stable_path(first_place) && stable_path(place),
                arrays: first_len.is_some() && written.is_some(),
            })));
            match (first_len, written) {
                (Some(a), Some(b)) if a.kind == b.kind => continue,
                (Some(a), Some(b))
                    if matches!(
                        (&a.kind, &b.kind),
                        (ast::ExprKind::Int(..), ast::ExprKind::Int(..))
                    ) =>
                {
                    let msg = "this array's length differs from the first source's: a lockstep `for` runs its sources together, so their lengths must be equal";
                    self.err(SRule::Type, *at, msg);
                    return self.error_node(span);
                }
                _ if panics => {
                    let differ = ast::ExprKind::Binary(
                        ast::BinOp::Ne,
                        Box::new(len(local, *at)),
                        Box::new(len(first, *at)),
                    );
                    let call = self.panic_node("lockstep `for` sources differ in length", *at);
                    let test = ast::ExprKind::If {
                        cond: Box::new(mk(differ, *at)),
                        then: block(Vec::new(), Some(self.lowered_ast(call)), *at),
                        els: None,
                    };
                    lets.push(ast::Stmt::Expr(mk(test, *at)));
                }
                _ => {
                    // Indexing proves first.len <= other.len. The reverse prefix must fit too.
                    let prefix = ast::ExprKind::Index {
                        base: Box::new(first.clone()),
                        index: ast::IndexArg::Range {
                            lo: None,
                            hi: Some(Box::new(len(local, *at))),
                        },
                    };
                    let prefix = Box::new(mk(prefix, *site));
                    let proof = mk(ast::ExprKind::Borrow(false, prefix), *site);
                    lets.push(let_("_", proof, *at));
                }
            }
        }
        binds.extend(patterns);
        let user = mk(ast::ExprKind::Block(body.clone()), body.span);
        let each = ast::ExprKind::For {
            label: label.cloned(),
            var: ident(&i, span),
            lo: Box::new(mk(ast::ExprKind::Int(0, Some(IntTy::Usize)), span)),
            hi: Box::new(len(first, span)),
            inclusive: false,
            body: block(binds, Some(user), body.span),
        };
        let whole = block(lets, Some(mk(each, span)), span);
        self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected)
    }

    /// Whether two patterns of a lockstep header bind one name, reported.
    fn bound_twice(&mut self, clauses: &[ast::ZipClause]) -> bool {
        let mut names = std::collections::HashMap::new();
        let mut ids = Vec::new();
        for (k, c) in clauses.iter().enumerate() {
            c.pattern.binders(&mut ids);
            for id in ids.drain(..) {
                if id.name != "_" && names.insert(&id.name, k).is_some_and(|prior| prior != k) {
                    self.err(
                        SRule::Match,
                        id.span,
                        format!("`{}` is bound twice in one `for` header", id.name),
                    );
                    return true;
                }
            }
        }
        false
    }

    /// The local the item of clause `k` of lockstep loop `b` is held in until its pattern `p`
    /// takes it apart.
    fn item_temp(&mut self, b: u32, k: usize, p: &ast::Pattern) -> String {
        let temp = format!("__item{b}_{k}");
        self.made.push(Made::Temp {
            name: temp.clone(),
            of: p.span(),
        });
        temp
    }

    /// The value of counter `lo..` at index `i`, a `lo` other than `0` bound once to `local`
    /// among `lets`. `None`, reported, as `lockstep_value`.
    fn counter(
        &mut self,
        lo: &ast::Expr,
        local: &str,
        i: &str,
        lets: &mut Vec<ast::Stmt>,
    ) -> Option<ast::Expr> {
        let from = match lo.kind {
            ast::ExprKind::Int(0, _) => None,
            _ => Some(name(local, lo.span)),
        };
        let value = self.lockstep_value(lo, from.clone(), i)?;
        if from.is_some() {
            lets.push(let_(local, lo.clone(), lo.span));
            self.made.push(Made::Temp {
                name: local.to_string(),
                of: lo.span,
            });
        }
        Some(value)
    }

    /// The one clause of `clauses` that is no counter, where it is a range with an end or of what
    /// a `for` pulls: an iterator, or a borrow of a type that makes one.
    fn lone_iterator(&mut self, clauses: &[ast::ZipClause]) -> Option<usize> {
        let mut items = (clauses.iter().enumerate())
            .filter(|(_, c)| !matches!(c.source, ast::ZipSource::Range { hi: None, .. }));
        let (Some((k, c)), None) = (items.next(), items.next()) else {
            return None;
        };
        let ast::ZipSource::Items(e) = &c.source else {
            return Some(k);
        };
        let view = self.view_of(loop_source(e).0);
        (!view.is_view() && !view.is_array()).then_some(k)
    }

    /// `for x in it, i in lo.. { body }`, `it` (clause `k`) an iterator or a range with an end
    /// and every other clause a counter: `{ let n = 0usize; for x in it { let i = lo + n;
    /// n = n +% 1; body } }`, the sources evaluated once, left to right.
    fn lower_for_counted(
        &mut self,
        k: usize,
        label: Option<&ast::Ident>,
        clauses: &[ast::ZipClause],
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if self.bound_twice(clauses) {
            return self.error_node(span);
        }
        self.next_b += 1;
        let b = self.next_b;
        let n = format!("__z{b}");
        self.made.push(Made::Index {
            name: n.clone(),
            at: span,
        });
        let zero = mk(ast::ExprKind::Int(0, Some(IntTy::Usize)), span);
        let mut lets = vec![let_(&n, zero, span)];
        let (mut binds, mut patterns) = (Vec::new(), Vec::new());
        // The loop evaluates its source after `lets`, so one written before a counter's start
        // that runs code is evaluated there, a borrow as the borrow.
        let held = clauses[k + 1..].iter().any(|c| {
            matches!(&c.source, ast::ZipSource::Range { lo, .. }
                if !matches!(lo.kind, ast::ExprKind::Int(..)))
        });
        let mut pulled = None;
        for (j, c) in clauses.iter().enumerate() {
            let local = format!("__z{b}_{j}");
            let temp = self.item_temp(b, j, &c.pattern);
            match &c.source {
                ast::ZipSource::Range {
                    lo,
                    hi: Some(hi),
                    inclusive,
                } => {
                    let mut end = |e: &ast::Expr, local: String| {
                        if !held {
                            return e.clone();
                        }
                        lets.push(let_(&local, e.clone(), e.span));
                        self.made.push(Made::Temp {
                            name: local.clone(),
                            of: e.span,
                        });
                        name(&local, e.span)
                    };
                    let ends = (end(lo, local.clone()), end(hi, format!("{local}_end")));
                    let source = Pulled::Range(Box::new(ends.0), Box::new(ends.1), *inclusive);
                    pulled = Some((source, ident(&temp, c.pattern.span())));
                }
                ast::ZipSource::Items(e) => {
                    let source = match held {
                        true => {
                            lets.push(let_(&local, (**e).clone(), e.span));
                            self.made.push(Made::Temp {
                                name: local.clone(),
                                of: e.span,
                            });
                            let source = name(&local, e.span);
                            match loop_source(e).1 {
                                Some(m) => {
                                    let of =
                                        ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(source));
                                    let of = Box::new(mk(of, e.span));
                                    mk(ast::ExprKind::Borrow(m, of), e.span)
                                }
                                None => source,
                            }
                        }
                        false => (**e).clone(),
                    };
                    let source = Pulled::Items(Box::new(source));
                    pulled = Some((source, ident(&temp, c.pattern.span())));
                }
                ast::ZipSource::Range { lo, hi: None, .. } => {
                    let Some(value) = self.counter(lo, &local, &n, &mut lets) else {
                        return self.error_node(span);
                    };
                    binds.push(let_(&temp, value, c.pattern.span()));
                }
            }
            patterns.push(bind_item(&c.pattern, &temp));
        }
        let (iter, var) = pulled.expect("the clause `k`");
        let next = ast::ExprKind::Assign {
            op: ast::AssignOp::WrapAdd,
            place: Box::new(name(&n, span)),
            value: Box::new(mk(ast::ExprKind::Int(1, None), span)),
        };
        binds.push(ast::Stmt::Expr(mk(next, span)));
        binds.extend(patterns);
        let user = mk(ast::ExprKind::Block(body.clone()), body.span);
        let label = label.cloned();
        let body = block(binds, Some(user), body.span);
        let each = match iter {
            Pulled::Items(iter) => ast::ExprKind::ForEach {
                label,
                var,
                iter,
                body,
            },
            Pulled::Range(lo, hi, inclusive) => ast::ExprKind::For {
                label,
                var,
                lo,
                hi,
                inclusive,
                body,
            },
        };
        let whole = block(lets, Some(mk(each, span)), span);
        self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected)
    }

    /// The value a lockstep counter `lo..` has at index `i`: `from + i`, `from` the local that
    /// holds `lo`, or `i` alone where that is `0`, in `lo`'s integer type `D`. A `D` narrower
    /// than an index halts exactly where the sum leaves its range: a signed one, whose start may
    /// be negative, is added in `Int`. `None`, reported, with no `Panic` to halt with.
    fn lockstep_value(
        &mut self,
        lo: &ast::Expr,
        from: Option<ast::Expr>,
        i: &str,
    ) -> Option<ast::Expr> {
        let at = lo.span;
        let i = name(i, at);
        let add = |from: Option<ast::Expr>, i: ast::Expr| match from {
            Some(from) => {
                let sum = ast::ExprKind::Binary(ast::BinOp::Add, Box::new(from), Box::new(i));
                mk(sum, at)
            }
            None => i,
        };
        let convert = |to: &str, op: &str, x: ast::Expr| {
            let callee = ast::ExprKind::Path(vec![ident(to, at), ident(op, at)]);
            let call = ast::ExprKind::Call {
                callee: Box::new(mk(callee, at)),
                targs: None,
                caps: None,
                args: vec![x],
            };
            mk(call, at)
        };
        let to = match &lo.kind {
            ast::ExprKind::Int(_, to) => to.map(ITy::Fixed),
            _ => Some(self.peek(lo, |s, t| s.infer.shallow_resolve(t).clone())),
        };
        let (to, wide) = match to {
            Some(ITy::Fixed(IntTy::Usize)) | None => return Some(add(from, i)),
            Some(ITy::Fixed(IntTy::U64)) => return Some(add(from, convert("u64", "from", i))),
            Some(ITy::Fixed(to @ (IntTy::I8 | IntTy::I16 | IntTy::I32))) => (to.name(), true),
            Some(ITy::Fixed(to)) => (to.name(), false),
            Some(ITy::Int) => ("Int", false),
            Some(_) => return Some(add(from, i)),
        };
        if let Err(mut e) = self.resolve_panic_cap_quiet(at) {
            e.msg = format!(
                "a lockstep counter of type `{to}` traps where it leaves `{to}`'s range, which needs `Panic`, and none is in scope; a counter from `0` is a `usize` and needs none"
            );
            self.push_missing(e, RootEffect::Panic.name(), None, &[], None);
            return None;
        }
        let msg = format!("lockstep `for` counter past the range of `{to}`");
        let mut narrow = |to: &str, x: ast::Expr| {
            let past = self.panic_node(&msg, at);
            let past = Box::new(self.lowered_ast(past));
            let x = convert(to, "try_from", x);
            let or_past = ast::ExprKind::Coalesce {
                lhs: Box::new(x),
                rhs: past,
                op: at,
                grouped: false,
            };
            mk(or_past, at)
        };
        Some(match (wide, from) {
            (true, Some(from)) => {
                let i = narrow("Int", i);
                narrow(to, add(Some(convert("Int", "from", from)), i))
            }
            (_, from) => {
                let i = narrow(to, i);
                add(from, i)
            }
        })
    }

    /// `with H(…) { s̄ v }`, `H` an executor (`HandlerSig::parks_its_body`) and `v` no `Unit`:
    /// `{ let out = None; with H(…) { s̄ out = Some(v) }; out ?? panic }`. A body the executor
    /// cancelled, after a `stop()` or in a deadlock, set nothing.
    pub(super) fn with_value(
        &mut self,
        handler: &str,
        with: impl FnOnce(ast::Block) -> ast::ExprKind,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let Err(mut e) = self.resolve_panic_cap_quiet(span) {
            e.msg = format!(
                "the value of this `with` needs `Panic`, and none is in scope: `{handler}` may cancel its body before it ends, after a `stop()` or in a deadlock, and there is no value then; without `Panic`, set an `Option` declared before the `with`"
            );
            self.push_missing(e, RootEffect::Panic.name(), None, &[], None);
            return self.error_node(span);
        }
        self.next_b += 1;
        let out = format!("__out{}", self.next_b);
        self.made.push(Made::Temp {
            name: out.clone(),
            of: span,
        });
        let value = body.tail.as_deref().expect("a body with a value");
        let at = value.span;
        let some = ast::ExprKind::Call {
            callee: Box::new(name("Some", at)),
            targs: None,
            caps: None,
            args: vec![value.clone()],
        };
        let set = ast::ExprKind::Assign {
            op: ast::AssignOp::Set,
            place: Box::new(name(&out, at)),
            value: Box::new(mk(some, at)),
        };
        let inner = ast::Block {
            tail: Some(Box::new(mk(set, at))),
            ..body.clone()
        };
        let msg = format!("the body of `with {handler}` was cancelled before its value");
        let missing = self.panic_node(&msg, span);
        let missing = Box::new(self.lowered_ast(missing));
        let answer = ast::ExprKind::Coalesce {
            lhs: Box::new(name(&out, span)),
            rhs: missing,
            op: span,
            grouped: false,
        };
        let whole = block(
            vec![
                let_(&out, name("None", span), span),
                ast::Stmt::Expr(mk(with(inner), span)),
            ],
            Some(mk(answer, span)),
            span,
        );
        self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected)
    }

    /// `Panic.panic(msg)`, through the capability in scope: no local or function named `panic`
    /// intercepts it.
    fn panic_node(&mut self, msg: &str, at: Span) -> Expr {
        let cap = self.perform_cap(RootEffect::Panic.name(), &[], at);
        let msg = self.mk(ExprKind::Str(msg.into()), at, ITy::Str);
        let call = ExprKind::Perform {
            cap,
            op: "panic".into(),
            args: vec![msg],
        };
        self.mk(call, at, ITy::Never)
    }

    /// Whether the element type of array `place` still holds an unsolved variable (an
    /// unsuffixed literal's aside, which settles to a number).
    fn elem_open(&mut self, place: &ast::Expr) -> bool {
        self.peek(place, |s, t| match s.infer.resolve(t) {
            ITy::Array(_, elem) => s.infer.has_open(&elem),
            _ => false,
        })
    }

    /// Whether `place`'s type, through every `&`, is indexable: it has inherent methods `len`
    /// and `get` (`get_mut` when `mutable`), the second taking a `usize` index after its
    /// receiver, as `Deque` has. Then `for x in &place` (`&mut place`) is its counted loop.
    fn indexable(&mut self, place: &ast::Expr, mutable: bool) -> bool {
        let get = if mutable { "get_mut" } else { "get" };
        self.peek(place, |s, t| {
            let mut t = s.infer.resolve(t);
            while let ITy::Borrow(_, inner, _) = t {
                t = s.infer.resolve(&inner);
            }
            let methods = ty_head(&t).and_then(|h| s.env.decls.inherent_methods(h));
            let Some(ms) = methods else { return false };
            let by_index = ms
                .get(get)
                .and_then(|m| s.env.decls.fn_sig(&m.core_fn))
                .is_some_and(
                    |f| matches!(&f.params[..], [_, i] if i.ty == Ty::Fixed(IntTy::Usize)),
                );
            ms.contains_key("len") && by_index
        })
    }

    /// Whether `place`, a name or a field path, holds a borrow of what `for x in &e` iterates
    /// by `indexable` or `lends`, and whether that borrow is `&mut`: then `for x in place` is
    /// the loop over what it borrows.
    fn held_borrow(&mut self, place: &ast::Expr) -> Option<bool> {
        if !stable_path(place) {
            return None;
        }
        let mutable = self.peek(place, |s, t| match s.infer.resolve(t) {
            ITy::Borrow(m, ..) => Some(m.is_mut()),
            _ => None,
        })?;
        (self.indexable(place, mutable) || self.lends(place, mutable).is_ok()).then_some(mutable)
    }

    /// Whether `place`'s type, through every `&`, has an inherent `iter(&self)` (`iter_mut(&mut
    /// self)` when `mutable`) taking only its receiver, as `HashMap` has: then `for x in &place`
    /// (`&mut place`) pulls `place.iter()` (`iter_mut()`). Else, for `&place`, the type as a
    /// message shows it; none for `&mut place`, which is pulled itself, or a type in error.
    fn lends(&mut self, place: &ast::Expr, mutable: bool) -> Result<(), Option<Ty>> {
        let name = if mutable { "iter_mut" } else { "iter" };
        self.peek(place, |s, t| {
            let mut t = s.infer.resolve(t);
            while let ITy::Borrow(_, inner, _) = t {
                t = s.infer.resolve(&inner);
            }
            let methods = ty_head(&t).and_then(|h| s.env.decls.inherent_methods(h));
            let receiver = Mutability::of(mutable);
            let lends = (methods.and_then(|ms| ms.get(name)))
                .and_then(|m| s.env.decls.fn_sig(&m.core_fn))
                .is_some_and(|f| match &f.params[..] {
                    [p] => matches!(p.ty, Ty::Borrow(m, ..) if m == receiver),
                    _ => false,
                });
            match t {
                _ if lends => Ok(()),
                ITy::Error => Err(None),
                _ if mutable => Err(None),
                t => Err(Some(s.infer.zonk_shown(&t))),
            }
        })
    }

    /// `for var in s.chunks_exact(n)` over a `Buf<T>`, a `[T]` or an array `s` (through at
    /// most one borrow; an array's view, systems.md §18.3), `n` a `usize`: `var` is each
    /// `&s[i..i + n]` in turn, the last `len % n` elements left, and `n <= var.len()` is a fact
    /// in the body. A sub-view's length is no fact of the checker, so the body runs under that
    /// test, which always holds (`var.len` is `__ci - __lo`). That is for a positive literal
    /// `n`; any other `n` pulls std's iterator `chunks_exact_checked(s, n)` (a `panic` when `n`
    /// is 0) in a function with `Panic`, else `chunks_exact(s, n)`, which requires `0 < n`, and
    /// gives the body no fact of `var.len()`.
    #[allow(clippy::too_many_arguments)]
    fn lower_for_chunks(
        &mut self,
        label: Option<&ast::Ident>,
        var: &ast::Ident,
        recv: &ast::Expr,
        args: &[ast::Expr],
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let width = match args {
            [
                ast::Expr {
                    kind: ast::ExprKind::Int(n, None | Some(IntTy::Usize)),
                    ..
                },
            ] if *n > 0 => Ok(*n),
            [n] => Err(n),
            _ => {
                self.err(
                    SRule::Type,
                    span,
                    "`chunks_exact` takes the chunk length, a `usize`",
                );
                return self.error_node(span);
            }
        };
        let view = self.view_of(recv);
        let source = match (matches!(view.shape, Shape::Array { .. }), view.borrow) {
            (true, _) => {
                let v = Self::buf_view(recv, view, false);
                Self::array_ast(ArrayOp::View, vec![v], span)
            }
            (false, Some(_)) if view.is_view() => recv.clone(),
            (false, None) if view.is_view() => {
                mk(ast::ExprKind::Borrow(false, Box::new(recv.clone())), span)
            }
            _ => {
                self.err(
                    SRule::Type,
                    recv.span,
                    "`chunks_exact` splits a `Buf<T>`, a `[T]` or an array",
                );
                return self.error_node(span);
            }
        };
        let n = match width {
            Ok(n) => n,
            Err(n) => {
                let callee = match self.caps.has(RootEffect::Panic) {
                    true => "chunks_exact_checked__std__slice",
                    false => "chunks_exact__std__slice",
                };
                let chunks = Self::prim_ast(ast::Prim::Std(callee), vec![source, n.clone()], span);
                self.next_b += 1;
                let it = format!("__it{}", self.next_b);
                self.made.push(Made::ForIter {
                    name: it.clone(),
                    iter: chunks.span,
                    call: span,
                });
                let pull = pull_loop(&it, label, var, &chunks, body, span);
                return self.lower_expr(&pull, expected);
            }
        };
        let lit = || mk(ast::ExprKind::Int(n, Some(IntTy::Usize)), span);
        let len = |of: &str| {
            mk(
                ast::ExprKind::MethodCall {
                    recv: Box::new(name(of, span)),
                    method: ident("len", span),
                    targs: None,
                    args: Vec::new(),
                },
                span,
            )
        };
        let bin = |op, a, b| mk(ast::ExprKind::Binary(op, Box::new(a), Box::new(b)), span);
        let chunk = mk(
            ast::ExprKind::Borrow(
                false,
                Box::new(mk(
                    ast::ExprKind::Index {
                        base: Box::new(name("__cs", span)),
                        index: ast::IndexArg::Range {
                            lo: Some(Box::new(name("__lo", span))),
                            hi: Some(Box::new(name("__ci", span))),
                        },
                    },
                    span,
                )),
            ),
            span,
        );
        let step = mk(
            ast::ExprKind::Assign {
                op: ast::AssignOp::Set,
                place: Box::new(name("__ci", span)),
                value: Box::new(bin(ast::BinOp::Add, name("__ci", span), lit())),
            },
            span,
        );
        let guarded = mk(
            ast::ExprKind::If {
                cond: Box::new(bin(ast::BinOp::Le, lit(), len(&var.name))),
                then: body.clone(),
                els: None,
            },
            span,
        );
        let take = block(
            vec![
                let_("__lo", name("__ci", span), span),
                ast::Stmt::Expr(step),
                ast::Stmt::Let {
                    name: var.clone(),
                    ty: None,
                    init: chunk,
                    span,
                },
            ],
            Some(guarded),
            span,
        );
        let next = mk(
            ast::ExprKind::If {
                cond: Box::new(bin(
                    ast::BinOp::Le,
                    name("__ci", span),
                    bin(ast::BinOp::Sub, len("__cs"), lit()),
                )),
                then: take,
                els: Some(Box::new(break_(span))),
            },
            span,
        );
        let lp = mk(
            ast::ExprKind::Loop {
                label: label.cloned(),
                body: block(Vec::new(), Some(next), span),
            },
            span,
        );
        let entered = mk(
            ast::ExprKind::If {
                cond: Box::new(bin(ast::BinOp::Le, lit(), len("__cs"))),
                then: block(Vec::new(), Some(lp), span),
                els: None,
            },
            span,
        );
        let zero = mk(ast::ExprKind::Int(0, Some(IntTy::Usize)), span);
        let lets = vec![let_("__cs", source, span), let_("__ci", zero, span)];
        let whole = block(lets, Some(entered), span);
        self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected)
    }

    /// `lo..hi` (`lo..=hi`) as a value: `std::iter`'s `range(lo, hi)` (`range_inclusive`).
    pub(super) fn lower_range_value(
        &mut self,
        lo: &ast::Expr,
        hi: &ast::Expr,
        inclusive: bool,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let callee = if inclusive {
            "range_inclusive__std__iter"
        } else {
            "range__std__iter"
        };
        self.lower_std_call(callee, &[lo.clone(), hi.clone()], span, expected)
    }
}

/// `for var in iter { body }` over an `Iterator`, its iterator held in local `it` (`__itN`):
/// `{ let it = iter; loop { match it.next() { Some(var) => body, None => break } } }`.
fn pull_loop(
    it: &str,
    label: Option<&ast::Ident>,
    var: &ast::Ident,
    iter: &ast::Expr,
    body: &ast::Block,
    span: Span,
) -> ast::Expr {
    let pull = method(name(it, span), "next", Vec::new(), span);
    let lp = mk(
        ast::ExprKind::Loop {
            label: label.cloned(),
            body: block(Vec::new(), Some(step(pull, var, body, span)), span),
        },
        span,
    );
    let whole = block(vec![let_(it, iter.clone(), iter.span)], Some(lp), span);
    mk(ast::ExprKind::Block(whole), span)
}

/// `for var in &e { body }` (`&mut e`) over an indexable `e`, the borrow held in local `c`
/// (`__cN`) and the counter `i` (`__iN`): `{ let c = &e; for i in 0usize..(*c).len() { match
/// c.get(i) { Some(var) => body, None => break } } }` (`get_mut`), so its length is read once.
fn indexed_loop(
    (c, i): (&str, &str),
    label: Option<&ast::Ident>,
    var: &ast::Ident,
    (place, mutable): (&ast::Expr, bool),
    body: &ast::Block,
    span: Span,
) -> ast::Expr {
    let get = if mutable { "get_mut" } else { "get" };
    let at = method(name(c, span), get, vec![name(i, span)], span);
    let held = mk(
        ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(name(c, span))),
        span,
    );
    let each = mk(
        ast::ExprKind::For {
            label: label.cloned(),
            var: ident(i, span),
            lo: Box::new(mk(ast::ExprKind::Int(0, Some(IntTy::Usize)), span)),
            hi: Box::new(method(held, "len", Vec::new(), span)),
            inclusive: false,
            body: block(Vec::new(), Some(step(at, var, body, span)), span),
        },
        span,
    );
    let lent = mk(
        ast::ExprKind::Borrow(mutable, Box::new(place.clone())),
        place.span,
    );
    let whole = block(vec![let_(c, lent, place.span)], Some(each), span);
    mk(ast::ExprKind::Block(whole), span)
}

/// One round of a loop over items: `match item { Some(var) => body, None => break }` (`Some(_)`
/// for `for _ in …`, whose `_` binds nothing).
fn step(item: ast::Expr, var: &ast::Ident, body: &ast::Block, span: Span) -> ast::Expr {
    let bound = match var.name.as_str() {
        "_" => ast::Pattern::Wildcard(var.span),
        _ => ast::Pattern::Binder(var.clone()),
    };
    let some = ast::Arm {
        pattern: ast::Pattern::Variant {
            path: vec![ident("Some", var.span)],
            args: Some(vec![bound]),
            span: var.span,
        },
        guard: None,
        body: mk(ast::ExprKind::Block(body.clone()), body.span),
        span: body.span,
    };
    let none = ast::Arm {
        pattern: ast::Pattern::Variant {
            path: vec![ident("None", span)],
            args: None,
            span,
        },
        guard: None,
        body: break_(span),
        span,
    };
    mk(
        ast::ExprKind::Match {
            borrow: None,
            scrutinee: Box::new(item),
            arms: vec![some, none],
            form: ast::MatchForm::Match,
        },
        span,
    )
}

fn method(recv: ast::Expr, m: &str, args: Vec<ast::Expr>, span: Span) -> ast::Expr {
    let call = ast::ExprKind::MethodCall {
        recv: Box::new(recv),
        method: ident(m, span),
        targs: None,
        args,
    };
    mk(call, span)
}

fn mk(kind: ast::ExprKind, span: Span) -> ast::Expr {
    ast::Expr { kind, span }
}

fn ident(name: &str, span: Span) -> ast::Ident {
    ast::Ident {
        name: name.to_string(),
        span,
    }
}

/// What a loop over `e` iterates: the place `p` of `&p` (`&mut p`) and whether that borrow is
/// `&mut`, else `e` itself, a borrowed range among them: `&v[lo..hi]` is the view, a value,
/// and `v[lo..hi]` no place of its own.
fn loop_source(e: &ast::Expr) -> (&ast::Expr, Option<bool>) {
    match &e.kind {
        ast::ExprKind::Borrow(mutable, place) if !borrows_range(e) => (place, Some(*mutable)),
        _ => (e, None),
    }
}

/// Whether `e` is `&v[lo..hi]` or `&mut v[lo..hi]`, either bound left out or not.
fn borrows_range(e: &ast::Expr) -> bool {
    let ast::ExprKind::Borrow(_, place) = &e.kind else {
        return false;
    };
    matches!(
        place.kind,
        ast::ExprKind::Index {
            index: ast::IndexArg::Range { .. },
            ..
        }
    )
}

/// `&*place` (`&mut *place`), `place` a borrow.
fn reborrow(mutable: bool, place: &ast::Expr, span: Span) -> ast::Expr {
    let deref = ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(place.clone()));
    mk(
        ast::ExprKind::Borrow(mutable, Box::new(mk(deref, span))),
        span,
    )
}

/// Whether `a` and `b` are one path of a name and fields.
fn same_path(a: &ast::Expr, b: &ast::Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ast::ExprKind::Name(a), ast::ExprKind::Name(b)) => a.name == b.name,
        (ast::ExprKind::Field(a, f), ast::ExprKind::Field(b, g)) => {
            f.name == g.name && same_path(a, b)
        }
        _ => false,
    }
}

/// What the counters of a lockstep `for` count beside.
enum Pulled {
    /// What a `for` pulls items from.
    Items(Box<ast::Expr>),
    /// `lo..hi`, or `lo..=hi`.
    Range(Box<ast::Expr>, Box<ast::Expr>, bool),
}

fn stable_path(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Name(_) => true,
        ast::ExprKind::Field(base, _) => stable_path(base),
        _ => false,
    }
}

fn name(n: &str, span: Span) -> ast::Expr {
    mk(ast::ExprKind::Name(ident(n, span)), span)
}

/// `let p = temp;`, the item a lockstep clause holds in `temp` bound by its pattern `p`.
fn bind_item(p: &ast::Pattern, temp: &str) -> ast::Stmt {
    let value = name(temp, p.span());
    match p {
        ast::Pattern::Binder(id) => let_(&id.name, value, id.span),
        pattern => ast::Stmt::LetPat {
            pattern: pattern.clone(),
            ty: None,
            init: value,
            els: None,
            span: p.span(),
        },
    }
}

fn let_(n: &str, init: ast::Expr, span: Span) -> ast::Stmt {
    ast::Stmt::Let {
        name: ident(n, span),
        ty: None,
        init,
        span,
    }
}

fn break_(span: Span) -> ast::Expr {
    mk(ast::ExprKind::Break(None, None), span)
}

fn block(stmts: Vec<ast::Stmt>, tail: Option<ast::Expr>, span: Span) -> ast::Block {
    ast::Block {
        stmts,
        tail: tail.map(Box::new),
        span,
        end: span,
    }
}

/// The name of the label token at `span` (`'outer`), after its `'`: what a rename rewrites.
fn label_name(span: Span) -> Span {
    Span {
        lo: span.lo + 1,
        ..span
    }
}

/// What answers an `Option` where `b.get(i)` of a `Buf` answers the element.
pub(super) const BUF_GET: &str = "`Buf::get` answers the element itself, at an index the facts \
                                  prove in range; `b[..].get(i)` answers an `Option<&T>`";

/// Whether `e` is a `Buf`'s `get`, in either form.
pub(super) fn buf_get(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. }
        if matches!(callee.as_str(), "Buf__std__buf__get" | "Buf__std__buf__get_checked"))
}
