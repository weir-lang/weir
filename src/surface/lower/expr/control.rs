//! Control flow (surface.md §5): `if`, `loop`, `while`, `for` over a range, a `Buf<T>`,
//! `[T]` or `[T; N]` borrow, a view's `chunks_exact(N)` or an `Iterator`, range values,
//! `return` and `break` values, and `?`.

use std::collections::HashSet;

use super::resolve::MISSING_CAP;
use super::types::{Shape, View};
use super::{BodyLowerer, LoopInfo, wrap};
use crate::surface::lower::Made;
use crate::surface::lower::env::ty_head;
use crate::surface::lower::ity::ITy;
use crate::surface::nav::{Target, TryExit};
use crate::surface::{SRule, SurfaceError, ast};
use crate::syntax::{
    AMBIENT, ArrayOp, Expr, ExprId, ExprKind, IntTy, MatchArm, MatchMode, Mutability, Span, Stmt,
    Ty, VariantPat,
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

/// `?` on an `Option` in a closure whose result type nothing has fixed when it is lowered
/// (`settle_open_option_tries` replaces it where the rest of the body fixes another).
const OPEN_OPTION_TRY: &str = "`?` on an `Option` returns `None` from the closure, and nothing has fixed the closure's result type yet: write it, `|…| -> Option<…> { … }`";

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
    /// it. Answers `__qN`, its type and the `let`, for `held_by`.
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
        let block = self.mk_block(vec![bind], Some(Box::new(e)), span, span);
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
            let value = self.lower_exit_value(Some(&none), Some(&ret_ty));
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
                    _ => "`match` on the value instead",
                };
                let msg = format!("`??` takes an `Option` on its left, and this is {shown}: {fix}");
                self.err(SRule::Type, lhs.span, msg);
                ITy::Error
            }
        };
        let (none_body, none_ty) = self.lower_scoped(rhs, Some(&payload));
        self.infer.unify(&payload, &none_ty);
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

    /// `?` on an `Option` in code returning `ret`, which is no `Option`.
    fn option_try_msg(&mut self, ret: &ITy) -> String {
        let shown = self.infer.zonk_lossy(ret);
        let fix = match ret {
            ITy::Named(n, _, _) if n == "Result" => "which returns `Err(err)` on `None`",
            _ => "which throws `err` on `None` through the row's `Throw`",
        };
        format!(
            "`?` on an `Option` returns `None` early, so it needs code returning an `Option`, and this returns `{shown}`: write `.ok_or(err)?`, {fix}, or `match` on the `Option`"
        )
    }

    /// At a closure's end: each `?` on an `Option` reported while the closure's result was
    /// open, whose result the rest of the body has since fixed as another type than an
    /// `Option` (a tail answering a `Result`), gets the message for that type instead, since
    /// writing `-> Option<…>` would not check.
    pub(super) fn settle_open_option_tries(&mut self) {
        for (span, ret) in std::mem::take(&mut self.open_option_tries) {
            let ret = self.infer.resolve(&ret);
            match &ret {
                ITy::Var(_) => {
                    self.open_option_tries.push((span, ret));
                    continue;
                }
                ITy::Named(n, _, _) if n == "Option" => continue,
                _ => {}
            }
            let msg = self.option_try_msg(&ret);
            let reported = (self.errors.iter_mut())
                .find(|e| e.span == span && e.rule == SRule::Type && e.msg == OPEN_OPTION_TRY);
            if let Some(e) = reported {
                e.msg = msg;
            }
        }
    }

    /// Whether `ret`, the resolved result type, is a closure literal's that nothing has fixed
    /// yet: there `?` cannot tell that it returns, and its message says to write the type.
    fn open_closure_result(&self, ret: &ITy) -> bool {
        self.in_closure && matches!(ret, ITy::Var(_))
    }

    pub(super) fn lower_if(
        &mut self,
        cond: &ast::Expr,
        then: &ast::Block,
        els: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (cond_expr, cond_ty) = self.lower_expr(cond, Some(&ITy::Bool));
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
                    ast::ExprKind::If { .. } => {
                        let (if_e, if_t) = self.lower_expr(els_expr, branch_exp.as_ref());
                        let b = self.mk_block(
                            Vec::new(),
                            Some(Box::new(if_e)),
                            els_expr.span,
                            els_expr.span,
                        );
                        (b, if_t)
                    }
                    _ => {
                        let (e_inner, e_t) = self.lower_scoped(els_expr, branch_exp.as_ref());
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
        let label = label.map(|l| {
            let at = label_name(l.span);
            self.env.nav.record_decl(Target::Label(at), at);
            (l.name.clone(), at)
        });
        self.loops.push(LoopInfo { label, break_ty });
    }

    /// The loop a `break` or `continue` leaves: the one `label` names, recorded as a use of its
    /// label, else the innermost.
    pub(super) fn exited_loop(&mut self, label: Option<&ast::Ident>) -> Option<&LoopInfo> {
        let Some(l) = label else {
            return self.loops.last();
        };
        let named = |li: &&LoopInfo| li.label.as_ref().is_some_and(|(n, _)| *n == l.name);
        let li = self.loops.iter().rev().find(named)?;
        if let Some((_, at)) = &li.label {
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
        self.loops.pop();
        let out_ty = match self.infer.shallow_resolve(&break_ty) {
            ITy::Var(_) => ITy::Never,
            resolved => resolved.clone(),
        };
        self.typed(
            ExprKind::Loop(label.as_ref().map(|l| l.name.clone()), b),
            span,
            out_ty,
        )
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
        self.loops.pop();

        let brk_expr = self.mk(ExprKind::Break(None, None), span, ITy::Never);
        let else_b = self.mk_block(Vec::new(), Some(Box::new(brk_expr)), span, span);
        let if_expr = self.mk(
            ExprKind::If(Box::new(cond_expr), then_b, else_b),
            span,
            ITy::Unit,
        );
        let loop_b = self.mk_block(Vec::new(), Some(Box::new(if_expr)), span, span);
        self.unify_expected(expected, &ITy::Unit);
        self.typed(
            ExprKind::Loop(label.as_ref().map(|l| l.name.clone()), loop_b),
            span,
            ITy::Unit,
        )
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
        self.loops.pop();

        let loop_b = self.mk_block(pre, Some(Box::new(step)), span, span);
        self.unify_expected(expected, &ITy::Unit);
        self.typed(
            ExprKind::Loop(label.as_ref().map(|l| l.name.clone()), loop_b),
            span,
            ITy::Unit,
        )
    }

    /// The value of a `return` or `break`, checked against `target`, its function's result or
    /// its loop's; none is `()`.
    pub(super) fn lower_exit_value(
        &mut self,
        val: Option<&ast::Expr>,
        target: Option<&ITy>,
    ) -> Option<Box<Expr>> {
        let (ve, vt) = match val {
            Some(v) => {
                let before = self.before();
                let (ve, vt) = self.lower_expr(v, target);
                // A `return`'s (or `break`'s) declared reference weakens as an argument does.
                let (ve, vt) = match target {
                    Some(t) => self.weaken_arg(t, &[], before, ve, vt),
                    None => (ve, vt),
                };
                (Some(Box::new(ve)), vt)
            }
            None => (None, ITy::Unit),
        };
        if let Some(t) = target {
            self.infer.unify(t, &vt);
        }
        ve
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
            let name = self.bind_local(&var.name, Some(var.span), resolved_elem);
            (name, var.span)
        };
        let (mut user_block, user_ty) = self.lower_block_in_current_scope(body, Some(&ITy::Unit));
        self.infer.unify(&ITy::Unit, &user_ty);
        stmts.append(&mut user_block.stmts);
        let body_block = self.mk_block(stmts, user_block.tail, body.span, body.end);
        self.pop_scope();
        self.loops.pop();
        let (var, var_span) = counter;
        let for_kind = ExprKind::For {
            label: label.map(|l| l.name.clone()),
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
        let (place, borrowed) = match &iter.kind {
            ast::ExprKind::Borrow(mutable, inner) => (&**inner, Some(*mutable)),
            _ => (iter, None),
        };
        let view = self.view_of(place);
        let array = view.is_array();
        if !view.is_view() && !array {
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
        // A source that runs code (`for x in f.items()`, `for x in &g(i).body`) is evaluated
        // once into a local the counted loop then iterates, as `let s = f.items(); for x in s`
        // does: its length and every element borrow read that one value.
        if (borrowed.is_some() || view.borrow.is_some()) && runs_code(place) {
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
            let whole = block(vec![let_(&c, iter.clone(), iter.span)], Some(each), span);
            return self.lower_expr(&mk(ast::ExprKind::Block(whole), span), expected);
        }
        let Some(mutable) = borrowed.or(view.borrow) else {
            match view.shape {
                // What Rust's by-value loop over an array of `Copy` elements yields, so the
                // rewrite is machine-applicable.
                Shape::Array {
                    copy_elem: true, ..
                } => {
                    let msg = "an array is iterated by reference: `for x in &a` and `a.iter()` give each element as `&T`, `a.iter().copied()` gives its value";
                    let title = "iterate over the values: `.iter().copied()`".to_string();
                    let fix = wrap(iter, ("", ".iter().copied()"), title, true);
                    self.err_fix(SRule::Type, span, msg, fix)
                }
                Shape::Array { .. } => {
                    let msg = "an array is iterated by reference: `for x in &a` (or `a.iter()`) gives each element as `&T`";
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

    /// `for var in s.chunks_exact(N)` over a `Buf<T>`, a `[T]` or an array `s` (through at
    /// most one borrow; an array's view, systems.md §18.3), `N` a positive literal: `var` is each
    /// `&s[i..i + N]` in turn, the last `len % N` elements left, and `N <= var.len()` is a fact
    /// in the body. A sub-view's length is no fact of the checker, so the body runs under that
    /// test, which always holds (`var.len` is `__ci - __lo`).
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
        let n = match args {
            [
                ast::Expr {
                    kind: ast::ExprKind::Int(n, None | Some(IntTy::Usize)),
                    ..
                },
            ] if *n > 0 => *n,
            _ => {
                self.err(
                    SRule::Type,
                    span,
                    "`chunks_exact` takes the chunk length as a positive integer literal",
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
        let whole = block(
            vec![
                let_("__cs", source, span),
                let_(
                    "__ci",
                    mk(ast::ExprKind::Int(0, Some(IntTy::Usize)), span),
                    span,
                ),
            ],
            Some(entered),
            span,
        );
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

/// Whether evaluating place `e` runs code: a call on its spine of fields, derefs and indexes.
fn runs_code(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Call { .. } | ast::ExprKind::MethodCall { .. } => true,
        ast::ExprKind::Field(b, _) | ast::ExprKind::Unary(ast::UnOp::Deref, b) => runs_code(b),
        ast::ExprKind::Index { base, .. } => runs_code(base),
        _ => false,
    }
}

fn name(n: &str, span: Span) -> ast::Expr {
    mk(ast::ExprKind::Name(ident(n, span)), span)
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
