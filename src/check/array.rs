//! Inline-array built-ins (R-Array, systems.md §22): `array_empty`, `array_repeat`, the element
//! built-ins `array_get`, `array_replace`, `array_ref` and `array_mut`, and the `Slice` views
//! `array_view` and `array_view_mut`; and the borrow of a constant.

use super::calls::ArgTypes;
use super::*;

impl<'p> Checker<'p> {
    pub(super) fn check_array_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: ArrayOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        match op {
            ArrayOp::Empty => {
                let Some((t, at)) = s.targs.first() else {
                    return ExprInfo::of(Ty::Error);
                };
                let t = self.written_regions(ctx, t, *at);
                let ty = Ty::Array(Len::Lit(0), Box::new(t));
                self.check_ty_wf_in(&ty, Some(ctx), *at);
                ExprInfo::of(ty)
            }
            ArrayOp::Repeat => self.check_array_repeat(ctx, flow, s),
            ArrayOp::Get | ArrayOp::Replace | ArrayOp::Ref | ArrayOp::Mut => {
                self.check_array_elem(ctx, flow, op, s)
            }
            ArrayOp::View | ArrayOp::ViewMut => self.check_array_view(ctx, flow, op, s),
        }
    }

    /// `&e` of a constant `e` (`Index::is_static`): a borrow of the one read-only copy the
    /// program keeps, which no code writes and no scope ends, so it has no origins (W-Const
    /// clause 7). Its type is frozen, or it is an empty array: any other may owe a drop, or
    /// hold what a `&` writes.
    pub(super) fn check_static_borrow(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (m, e): (Mutability, &Expr),
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        let inner = match exp {
            Some(Ty::Borrow(_, t, _)) => Some(&**t),
            _ => None,
        };
        // A field of a `const` is lent where it lies, whether or not its type is `copy`.
        let part = match &e.kind {
            ExprKind::Field(..) => self.pure_place(ctx, e).map(|p| p.ty.into_owned()),
            _ => None,
        };
        let info = match part {
            Some(ty) => ExprInfo::of(ty),
            None => self.check_expr_expected(ctx, flow, e, inner),
        };
        if m.is_mut() {
            let msg = "`&mut` of a constant, whose static every borrow reads: bind it to a local first (`let x = …; &mut x`)";
            self.err(Rule::Type, span, msg);
        } else if !e.is_empty_array()
            && let Some(t) = not_frozen(&self.idx, &info.ty, &mut Vec::new())
        {
            let msg = format!(
                "only places can be borrowed, and constants of a frozen type (`{t}` is not): bind it to a local first"
            );
            self.err(Rule::Type, span, msg);
        }
        ExprInfo::new(Ty::Borrow(m, Box::new(info.ty), None), info.eff)
    }

    /// `array_repeat(x, n)`: `n` copies of `x`, so `x`'s type is `copy`; `n` is a literal or a
    /// `usize` `const`, so the type is known (W-Const clause 3). The copies
    /// borrow what `x` does.
    fn check_array_repeat(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let &BuiltinSite {
            name,
            args,
            span,
            expected,
            ..
        } = s;
        let elem = match expected {
            Some(Ty::Array(_, t)) => Some((**t).clone()),
            _ => None,
        };
        let hint = |_: &mut Self, i: usize, _: &[ExprInfo]| match i {
            0 => elem.clone(),
            _ => Some(Ty::Fixed(IntTy::Usize)),
        };
        let mut ops = self.check_operands(ctx, flow, (name, args), hint, span);
        let info = ops.infos.swap_remove(0);
        let len = args[1].kind.as_len();
        if len.is_some() {
            self.expect_ty(&Ty::Fixed(IntTy::Usize), &ops.infos[0].ty, args[1].span);
        }
        // No value: its errors are reported at the `const` (R-Comptime clause 2).
        if matches!(len, Some(Len::Const(_, None))) {
            return ExprInfo::new(Ty::Error, ops.eff);
        }
        let Some(len) = len.filter(|l| l.value().is_some_and(|n| i128::from(n) <= BYTES_MAX))
        else {
            let msg = format!(
                "`array_repeat` takes a literal or `usize` `const` length from 0 to {BYTES_MAX}"
            );
            self.err(Rule::Type, args[1].span, msg);
            return ExprInfo::new(Ty::Error, ops.eff);
        };
        let t = info.ty;
        if t != Ty::Error && !self.is_copy(&t) {
            let msg = format!(
                "`array_repeat` copies its value, and `{t}` is not `copy`: write each element (`[a, b, …]`)"
            );
            self.err(Rule::Type, args[0].span, msg);
        }
        let ty = Ty::Array(len, Box::new(t));
        self.check_ty_wf_in(&ty, Some(ctx), span);
        ExprInfo::new(ty, ops.eff).with_origins(info.origins)
    }

    /// The element built-ins, `array_get`, `array_replace`, `array_ref` and `array_mut`, on the
    /// array `a` borrows: `&Array[n] T`, or `&mut` for the two that write. They are checked as a
    /// call of that signature (`array_replace(a, i, x)` stores `x` through `a`, R-Store). Under
    /// `[p]` each is a panic site, `"index out of bounds"` where `i >= n`; written without one,
    /// each call entails `i < a.len` (R-EntryFact), `a.len` the constant `n`. `array_get` copies
    /// the element, of a `copy` `T`; `array_replace` returns the one it replaces, which its
    /// caller now owns; a borrow keeps `a`'s origins, so the whole array stays lent (R-Loan).
    fn check_array_elem(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: ArrayOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            name,
            caps,
            args,
            span,
            ..
        } = s;
        let Some((len, elem)) = self.array_arg(ctx, name, op.writes(), &args[0]) else {
            // The operands still get their own checks: `&self` in a clause reads as `Ty::Error`
            // in `pure_place`, which reports nothing (hole 4567).
            self.check_operands(ctx, flow, (name, args), |_, _, _| None, span);
            return ExprInfo::of(Ty::Error);
        };
        let m = Mutability::of(op.writes());
        let array = Ty::Borrow(m, Box::new(Ty::Array(len, Box::new(elem.clone()))), None);
        let mut pts = vec![array, Ty::Fixed(IntTy::Usize)];
        if op == ArrayOp::Replace {
            pts.push(elem.clone());
        }
        let proved = op.proved().filter(|_| caps.is_empty());
        let p = match proved {
            Some(_) => None,
            None => self.check_panic_cap(ctx, flow, s, Rule::PanicSite),
        };
        let held: Vec<usize> = p.iter().filter_map(|c| c.node).collect();
        let what = format!("`{name}`");
        let a = self.check_args(ctx, flow, &pts, ArgTypes::Checked, args, span, &what, &held);
        let mut eff = a.eff.clone();
        if let Some((params, entry)) = op.proved() {
            let requires = facts::proved_requires(entry);
            let from = self.settled_from(ctx, args);
            let site = (name.name(), params, &requires[..]);
            self.builtin_entry_facts(ctx, flow, s, site, (args, from));
        }
        if proved.is_none() {
            self.finish_panic_site(ctx, flow, s, p, &a.origins, &mut eff);
        }
        self.forget_ran(ctx, flow, &held);
        match op {
            ArrayOp::Get => {
                if !self.is_copy(&elem) {
                    let msg = format!(
                        "`array_get` copies the element, and `{elem}` is not `copy`: borrow it (`array_ref`)"
                    );
                    self.err(Rule::Type, span, msg);
                }
                // A copy of an element reaching an `&mut` out of shared-reached storage (W-Type
                // clause 15's copy-out rule).
                self.frozen_elem_copy(ctx, &args[0], &elem, span);
                // A copy of the element borrows what the elements do (decision 67).
                let origins = match self.idx.carries_borrow(&elem) {
                    true => ctx.reach_atoms(flow, &a.all_origins()),
                    false => BTreeSet::new(),
                };
                ExprInfo::new(elem, eff).with_origins(origins)
            }
            // It returns what the element held: what the arguments reach here (R-Escape clause
            // 1), as `replace` does.
            ArrayOp::Replace => {
                self.takes_fixed("`array_replace`", &elem, span);
                self.forget_handed(ctx, flow, (&args[0], &pts[0]), &Footprint::All);
                let origins = ctx.reach_atoms(flow, &a.all_origins());
                ExprInfo::new(elem, eff).with_origins(origins)
            }
            _ => {
                let ret = Ty::Borrow(m, Box::new(elem), None);
                ExprInfo::new(ret, eff).with_origins(a.all_origins())
            }
        }
    }

    /// The length and element type of the array an element built-in's first argument `arg`
    /// borrows: `&place` or `&mut place` of an `Array[n] T` place, or a local holding such a
    /// borrow (`&mut` for one that writes), read before the arguments are checked, as `replace`
    /// reads its own; W-Type otherwise.
    fn array_arg(
        &mut self,
        ctx: &Ctx,
        name: Builtin,
        writes: bool,
        arg: &Expr,
    ) -> Option<(Len, Ty)> {
        let ty = match &arg.kind {
            ExprKind::Borrow(m, place) if m.is_mut() || !writes => {
                self.pure_place(ctx, place).map(|p| p.ty.into_owned())
            }
            ExprKind::Borrow(..) => None,
            _ => match self.pure_place(ctx, arg).map(|p| p.ty.into_owned()) {
                Some(Ty::Borrow(m, t, _)) if m.is_mut() || !writes => Some(*t),
                _ => None,
            },
        };
        match ty {
            Some(Ty::Array(n, t)) => Some((n, *t)),
            Some(Ty::Error) => None,
            _ => {
                let m = if writes { "&mut " } else { "&" };
                let msg = format!(
                    "`{name}` takes `{m}a` of an `Array[n] T` place `a`, or a local holding such a borrow"
                );
                self.err(Rule::Type, arg.span, msg);
                None
            }
        }
    }

    /// `array_view(a)` and `array_view_mut(a)`: the `n` elements of the array `a` borrows as a
    /// `&Slice T` (`&mut` for `array_view_mut`), with `a`'s origins and length `n`, so the
    /// `Slice` functions (`std::slice`) and `simd_load` read them.
    fn check_array_view(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: ArrayOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            name, args, span, ..
        } = s;
        let mut ops = self.check_operands(ctx, flow, (name, args), |_, _, _| None, span);
        let info = ops.infos.swap_remove(0);
        let m = Mutability::of(op.writes());
        let ret = match self.array_operand(name, op.writes(), &info.ty, args[0].span) {
            Some(t) => Ty::Borrow(m, Box::new(Ty::Slice(Box::new(t))), None),
            None => Ty::Error,
        };
        ExprInfo::new(ret, ops.eff).with_origins(info.origins)
    }

    /// The element type of an array operand `got` of built-in `name`: a `&Array[n] T`, or an
    /// `&mut` one (which `writes` requires); W-Type otherwise.
    fn array_operand(&mut self, name: Builtin, writes: bool, got: &Ty, at: Span) -> Option<Ty> {
        match got {
            Ty::Borrow(m, t, _) if m.is_mut() || !writes => match &**t {
                Ty::Array(_, e) => return Some((**e).clone()),
                Ty::Error => return None,
                _ => {}
            },
            Ty::Error => return None,
            _ => {}
        }
        let want = if writes {
            "&mut Array[n] T"
        } else {
            "&Array[n] T"
        };
        self.err(
            Rule::Type,
            at,
            format!("`{name}` takes a `{want}`, found `{got}`"),
        );
        None
    }
}
