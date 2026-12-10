//! Byte built-ins (decision 389): `Bytes[n]` values and the `&Bytes` views over them.

use super::calls::ArgTypes;
use super::*;

impl<'p> Checker<'p> {
    /// `bytes_new(n)`: an inline, zeroed `Bytes[n]`. The length is a literal or a `usize`
    /// `const`, so the type is known (R-Bytes, W-Const clause 3).
    pub(super) fn check_bytes_new(&mut self, args: &[Expr], span: Span) -> ExprInfo {
        let len = args.first().and_then(|a| a.kind.as_len());
        // No value: its errors are reported at the `const` (R-Comptime clause 2).
        if matches!(len, Some(Len::Const(_, None))) {
            return ExprInfo::of(Ty::Error);
        }
        match len.filter(|l| l.value().is_some_and(|n| i128::from(n) <= BYTES_MAX)) {
            Some(len) => ExprInfo::of(Ty::Bytes(Some(len))),
            None => {
                self.err(
                    Rule::Type,
                    span,
                    format!(
                        "`bytes_new` takes a literal or `usize` `const` length from 0 to {BYTES_MAX}"
                    ),
                );
                ExprInfo::of(Ty::Error)
            }
        }
    }

    /// The byte built-ins that take `&Bytes` or `&mut Bytes` (unsized) and `Str`. A `&Bytes[n]`
    /// argument unsizes to `&Bytes` at this position (`check_args`). Panic sites name a `Panic`
    /// capability, or, written without one, are the proved form whose entry facts each call
    /// entails (`BytesOp::proved`, R-EntryFact); `byte_get` and `byte_put` never panic (R-Bytes).
    pub(super) fn check_bytes_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: BytesOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            name,
            caps,
            args,
            span,
            ..
        } = s;
        let (pts, ret) = op.signature();
        let proved = op.proved().filter(|_| caps.is_empty());
        let panic = op.panics() && proved.is_none();
        let p = if panic {
            self.check_panic_cap(ctx, flow, s, Rule::PanicSite)
        } else {
            None
        };
        let held: Vec<usize> = p.iter().filter_map(|c| c.node).collect();
        let what = format!("`{name}`");
        let mut a = self.check_args(ctx, flow, &pts, ArgTypes::Checked, args, span, &what, &held);
        let mut eff = std::mem::take(&mut a.eff);
        let origins = a.all_origins();
        if let Some((params, entry)) = op.proved() {
            let requires = facts::proved_requires(entry);
            let from = self.settled_from(ctx, args);
            let site = (name.name(), params, &requires[..]);
            self.builtin_entry_facts(ctx, flow, s, site, (args, from));
        }
        if panic {
            self.finish_panic_site(ctx, flow, s, p, &a.origins, &mut eff);
        }
        self.forget_ran(ctx, flow, &held);
        // Only a borrowed result depends on its arguments: `slice` and `slice_mut` keep the
        // root they view borrowed (R-Loan).
        if matches!(ret, Ty::Borrow(..)) {
            ExprInfo::new(ret, eff).with_origins(origins)
        } else {
            ExprInfo::new(ret, eff)
        }
    }

    /// A word built-in's result after its operand types `tys` (`check_value_op`): `T` for a
    /// load, `Unit` for a store; and, for the proved form, the entry fact that bounds its
    /// window. `load_be<T>[p](b, at)` and the other word built-ins (`WordOp`): `T` a
    /// fixed-width integer or a vector `Simd[n] τ` of any lane type (lane `k` the `size(τ)`
    /// bytes at `at + k * size(τ)`), named or (for a store) its operand's type; `b` a `&Bytes`
    /// view (`&mut` for a store; a `&Bytes[n]` unsizes, R-Bytes) or a `Str`; `at` a `usize`. A
    /// `[p]` form is a panic site; written without one, each call entails
    /// `at + size_of(T) <= b.len` (R-EntryFact), as `simd_load` does.
    pub(super) fn word_result(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: WordOp,
        target: Option<(Ty, Span)>,
        tys: &[Ty],
        s: &BuiltinSite,
    ) -> Ty {
        let &BuiltinSite { args, span, .. } = s;
        let name = op.name();
        let at = |i: usize| args.get(i).map_or(span, |a| a.span);
        let (t, t_at) = match target {
            Some(t) => t,
            None if op.stores() => (tys[2].clone(), at(2)),
            None => return Ty::Error,
        };
        if tys.contains(&Ty::Error) || t == Ty::Error {
            return Ty::Error;
        }
        let size = match &t {
            Ty::Fixed(it) => Some(u64::from(it.bits() / 8)),
            Ty::Simd(n, lane) => n.value().map(|n| n * lane.bytes()),
            _ => {
                let msg = format!(
                    "`{name}`'s `T` is a fixed-width integer or `Simd` vector type, not `{t}`"
                );
                self.err(Rule::Type, t_at, msg);
                return Ty::Error;
            }
        };
        let (whole, len) = if op.on_str() {
            ("s", "len")
        } else {
            let view = Ty::Borrow(Mutability::of(op.stores()), Box::new(Ty::Bytes(None)), None);
            if !unsizes_bytes(&view, &tys[0]) {
                let msg = format!("`{name}` takes a `{view}` view, found `{}`", tys[0]);
                self.err(Rule::Type, at(0), msg);
                return Ty::Error;
            }
            ("b", "len")
        };
        if let Some(size) = size {
            let bound = Require {
                lhs: FactTerm {
                    path: vec!["at".into()],
                    offset: i128::from(size),
                    ..FactTerm::default()
                },
                op: FactOp::Le,
                rhs: FactTerm {
                    path: vec![whole.into(), len.into()],
                    ..FactTerm::default()
                },
                span: Span::default(),
            };
            // A store's value is no term of the fact, but evaluating it must write none.
            let from = self.settled_from(ctx, args);
            let site = (name, &[whole, "at"][..], std::slice::from_ref(&bound));
            self.builtin_entry_facts(ctx, flow, s, site, (&args[..2], from));
        }
        if op.stores() { Ty::Unit } else { t }
    }
}
