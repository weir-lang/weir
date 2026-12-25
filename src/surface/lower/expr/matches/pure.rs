//! A row's tests as one boolean (`emit_tests`): each a test of the value at an occurrence that
//! binds nothing and moves nothing (`emit_pure`), read through a shared borrow, as a chain and a
//! guard's condition test.

use super::super::control::{BUF_GET, buf_get};
use super::*;

impl BodyLowerer<'_> {
    /// Whether every test of a chain's row holds (`pattern::Tree::Test`): `if t₁ { if t₂ { … }
    /// else { false } } else { false }`, in position order.
    pub(super) fn emit_tests(
        &mut self,
        tests: &[(Occ, Rc<Pat>)],
        span: Span,
        em: &mut MatchEmit<'_>,
    ) -> Expr {
        let conds: Vec<Expr> = (tests.iter())
            .map(|(occ, p)| self.emit_pure(occ, p, em.lent(occ), em))
            .collect();
        let mut conds = conds.into_iter().rev();
        let last = conds.next().unwrap_or_else(|| self.mk_bool(true, span));
        conds.fold(last, |acc, c| self.emit_and(c, acc, span))
    }

    fn mk_bool(&mut self, b: bool, span: Span) -> Expr {
        self.mk(ExprKind::Bool(b), span, ITy::Bool)
    }

    /// `if a { b } else { false }`.
    pub(super) fn emit_and(&mut self, a: Expr, b: Expr, span: Span) -> Expr {
        let no = self.mk_bool(false, span);
        self.emit_if(a, b, no, span)
    }

    fn emit_if(&mut self, cond: Expr, then: Expr, els: Expr, span: Span) -> Expr {
        let then_b = self.mk_block(Vec::new(), Some(Box::new(then)), span, span);
        let else_b = self.mk_block(Vec::new(), Some(Box::new(els)), span, span);
        self.mk(
            ExprKind::If(Box::new(cond), then_b, else_b),
            span,
            ITy::Bool,
        )
    }

    /// Whether the value at `occ` matches `p`, a pattern with no binder and no array, read
    /// through a shared borrow and so moving nothing: a `Bool` is the value (`if v { false } else
    /// { true }` for `false`), an integer or `char` interval compared as an integer test's case
    /// is, a string literal by `==` as a string test's case is, an or-pattern `if a { true }
    /// else { b }`, a struct each field in place, a variant
    /// `match &occ { V(p₀, …) => <its fields' tests>, … => false }` with each tested field a
    /// shared borrow of the payload. `lent` is the borrow a tree's test would reach `occ` through
    /// (`MatchEmit::lent` there), which decides, as there, whether a `&E` is tested through: a
    /// payload's binder here is a borrow whatever a tree's would be.
    fn emit_pure(
        &mut self,
        occ: &Occ,
        p: &Pat,
        lent: Option<Mutability>,
        em: &mut MatchEmit<'_>,
    ) -> Expr {
        let span = p.span().unwrap_or_default();
        if !matches!(p, Pat::Any(_) | Pat::Or(_)) && self.box_by_value(occ, span, lent, em) {
            return self.mk_bool(false, span);
        }
        match p {
            Pat::Any(_) => self.mk_bool(true, span),
            Pat::Or(alts) => {
                let conds: Vec<Expr> = (alts.iter())
                    .map(|a| self.emit_pure(occ, a, lent, em))
                    .collect();
                let mut conds = conds.into_iter().rev();
                let last = conds.next().unwrap_or_else(|| self.mk_bool(false, span));
                conds.fold(last, |acc, c| {
                    let yes = self.mk_bool(true, span);
                    self.emit_if(c, yes, acc, span)
                })
            }
            Pat::Bool(b, _) => {
                let v = self.emit_test((occ, 0), None, span, em);
                if *b {
                    return v;
                }
                let (no, yes) = (self.mk_bool(false, span), self.mk_bool(true, span));
                self.emit_if(v, no, yes, span)
            }
            Pat::Int {
                lo, hi, suf, dom, ..
            } => {
                let refs = self.int_fits(occ, false, span, em);
                let test = IntTest {
                    occ,
                    refs,
                    chars: false,
                    bounds: dom.map(|(lo, hi, _)| (lo, hi)),
                };
                let case = IntCase {
                    lo: *lo,
                    hi: *hi,
                    suf: *suf,
                    span,
                    then: pattern::Tree::Fail,
                };
                self.emit_case_test(&test, &case, em)
            }
            Pat::Char { lo, hi, .. } => {
                let refs = self.int_fits(occ, true, span, em);
                let test = IntTest {
                    occ,
                    refs,
                    chars: true,
                    bounds: Some((0, 0x10FFFF)),
                };
                let case = IntCase {
                    lo: *lo,
                    hi: *hi,
                    suf: None,
                    span,
                    then: pattern::Tree::Fail,
                };
                self.emit_case_test(&test, &case, em)
            }
            Pat::Str { value, bytes, .. } => {
                let fits = self.str_fits(occ, *bytes, span, em);
                self.emit_str_test(occ, (value, *bytes), fits, span, em)
            }
            Pat::Struct {
                st, written, args, ..
            } => self.emit_pure_struct(occ, (st, written), args, (span, lent), em),
            Pat::Ctor {
                en, variant, args, ..
            } => self.emit_pure_variant(occ, (en, variant), args, (span, lent), em),
            Pat::Array { .. } | Pat::Slice { .. } | Pat::At(..) => {
                unreachable!("a chain's test has no binder, array or slice")
            }
        }
    }

    /// `emit_pure` of a struct pattern: each field's test on the field in place.
    fn emit_pure_struct(
        &mut self,
        occ: &Occ,
        (st, written): (&str, &str),
        args: &[Rc<Pat>],
        (span, tested): (Span, Option<Mutability>),
        em: &mut MatchEmit<'_>,
    ) -> Expr {
        let occ_ty = self.unboxed(&em.occs[occ].ty);
        let sd = self.env.decls.struct_decl(st).cloned();
        let inst = match (self.infer.shallow_resolve(&occ_ty), &sd) {
            (ITy::Named(n, h, a), Some(_)) if n == st => Some((h.clone(), a.clone())),
            (ITy::Var(_), Some(sd)) => {
                let targs: Vec<ITy> = TypeParam::types(&sd.tparams)
                    .map(|_| self.infer.fresh_var(span, true))
                    .collect();
                let home = (self.env.decls.is_homed(st))
                    .then(|| self.infer.fresh_reg(self.caps.ambient_region()));
                let ty = ITy::Named(st.to_string(), home.clone(), targs.clone());
                self.infer.unify(&occ_ty, &ty);
                Some((home, targs))
            }
            _ => None,
        };
        let (Some(sd), Some((home, targs))) = (sd, inst) else {
            if !matches!(self.infer.shallow_resolve(&occ_ty), ITy::Error) {
                let msg = format!(
                    "a `{written}` pattern where `{}` is matched",
                    self.infer.resolve(&occ_ty).user_shown()
                );
                self.err(SRule::Type, span, msg);
            }
            return self.mk_bool(false, span);
        };
        let sub = ISubst::new(subst_for(&sd.tparams, &targs));
        let lent = em.lent(occ);
        let mut conds = Vec::new();
        for (i, (f, a)) in sd.fields.iter().zip(args).enumerate() {
            if a.is_any() {
                continue;
            }
            let mut child = occ.clone();
            child.push(i as u32);
            let state = OccState {
                ty: member_ty(&f.ty, &sub, home.as_ref()),
                local: None,
                field: Some(f.name.clone()),
                in_place: true,
                rebuilt: None,
                lent,
            };
            let before = em.occs.insert(child.clone(), state);
            conds.push(self.emit_pure(&child, a, tested, em));
            match before {
                Some(b) => em.occs.insert(child, b),
                None => em.occs.remove(&child),
            };
        }
        let mut conds = conds.into_iter().rev();
        let last = conds.next().unwrap_or_else(|| self.mk_bool(true, span));
        conds.fold(last, |acc, c| self.emit_and(c, acc, span))
    }

    /// `emit_pure` of variant `variant` of `en`: a shared borrowing Core W `match` on the value
    /// at `occ` (through the reference it is, as `emit_switch` tests one), whose tested fields
    /// are shared borrows of the payload.
    fn emit_pure_variant(
        &mut self,
        occ: &Occ,
        (en, variant): (&str, &str),
        args: &[Rc<Pat>],
        (span, lent): (Span, Option<Mutability>),
        em: &mut MatchEmit<'_>,
    ) -> Expr {
        let through = match self.infer.shallow_resolve(&em.occs[occ].ty) {
            ITy::Borrow(m, inner, _) if lent.is_none() => Some((*m, (**inner).clone())),
            _ => None,
        };
        let tested = through.as_ref().map(|(m, _)| *m).or(lent);
        let through = through.map(|(_, inner)| inner);
        let held_ty = through.clone().unwrap_or_else(|| em.occs[occ].ty.clone());
        let occ_ty = self.unboxed(&held_ty);
        let Some((home, targs)) = self.enum_instance(&occ_ty, en, span) else {
            if !matches!(self.infer.shallow_resolve(&occ_ty), ITy::Error) {
                let got = match &em.root {
                    Some(root) if occ.is_empty() && en == "Option" && buf_get(root) => {
                        format!(": {BUF_GET}")
                    }
                    _ => String::new(),
                };
                let msg = format!(
                    "a variant of `{en}` where `{}` is matched{got}",
                    self.infer.resolve(&occ_ty).user_shown()
                );
                self.err(SRule::Type, span, msg);
            }
            return self.mk_bool(false, span);
        };
        let mut scrut = self.occ_value(occ, span, em);
        if through.is_some() {
            let deref = ExprKind::Deref(Box::new(scrut), Vec::new());
            scrut = self.mk(deref, span, held_ty.clone());
        }
        scrut = self.through_boxes(scrut, &held_ty, span).0;
        let ed = (self.env.decls.enum_decl(en).expect("declared")).clone();
        let sub = ISubst::new(subst_for(&ed.tparams, &targs));
        let mut arms = Vec::new();
        let mut others = Vec::new();
        for v in &ed.variants {
            let wild = vec![("_".to_string(), span); v.fields.len()];
            if v.name != variant {
                others.push(VariantPat {
                    variant: v.name.clone(),
                    variant_span: span,
                    has_parens: !wild.is_empty(),
                    binders: wild,
                });
                continue;
            }
            self.push_scope();
            let mut binders = Vec::new();
            let mut conds = Vec::new();
            for (i, ((ft, _), a)) in v.fields.iter().zip(args).enumerate() {
                if a.is_any() {
                    binders.push(("_".to_string(), span));
                    continue;
                }
                let fty = member_ty(ft, &sub, home.as_ref());
                let name = self.fresh_p();
                let lty = ITy::Borrow(Mutability::Shared, Box::new(fty.clone()), None);
                let name = self.bind_local(&name, None, lty);
                binders.push((name.clone(), span));
                let mut child = occ.clone();
                child.push(i as u32);
                let state = OccState {
                    ty: fty,
                    local: Some(name),
                    field: None,
                    in_place: false,
                    rebuilt: None,
                    lent: Some(Mutability::Shared),
                };
                let before = em.occs.insert(child.clone(), state);
                conds.push(self.emit_pure(&child, a, tested, em));
                match before {
                    Some(b) => em.occs.insert(child, b),
                    None => em.occs.remove(&child),
                };
            }
            let mut conds = conds.into_iter().rev();
            let last = conds.next().unwrap_or_else(|| self.mk_bool(true, span));
            let body = conds.fold(last, |acc, c| self.emit_and(c, acc, span));
            self.pop_scope();
            let pat = VariantPat {
                variant: v.name.clone(),
                variant_span: span,
                has_parens: !binders.is_empty(),
                binders,
            };
            arms.push(MatchArm {
                pats: vec![pat],
                body,
                span,
            });
        }
        if !others.is_empty() {
            let body = self.mk_bool(false, span);
            arms.push(MatchArm {
                pats: others,
                body,
                span,
            });
        }
        let kind = ExprKind::Match {
            mode: MatchMode::Borrow(Mutability::Shared),
            scrutinee: Box::new(scrut),
            arms,
        };
        self.mk(kind, span, ITy::Bool)
    }
}
