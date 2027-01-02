//! Decision 15's fact fragment (R-Fact), its judgements: the `Checker` methods that read
//! programs into the flow state's `Facts` (`factstate`) and ask it the questions
//! R-OverflowFact, R-EntryFact and R-EnsureFact ask.

pub(super) mod operands;

use super::factstate::Atom;
use super::factstate::*;
use super::index::{PromiseKey, Promises};
use super::*;
use crate::syntax::{ArithOp, ProvedOp, ReflectQuery};
use std::borrow::Cow;
use std::fmt::Write as _;

/// How many fields deep below a parameter a term counts as its entry value (`EntryTerms`).
const ENTRY_FACT_DEPTH: usize = 3;

/// What the name of a local that surface lowering makes starts with.
const LOWERED: &str = "__p";

impl Ctx {
    /// Local `id` itself, as a field path, and its type.
    fn local_path(&self, id: usize) -> (FieldPath, Cow<'_, Ty>) {
        let p = FieldPath {
            root: id,
            path: Vec::new(),
            deref: false,
        };
        (p, Cow::Borrowed(self.locals[id].ty()))
    }

    /// `f` of the type of integer term `t`; `None` for `Zero`.
    fn on_term_ty<R>(&self, t: Term, f: impl FnOnce(&Ty) -> R) -> Option<R> {
        match t {
            Term::Zero => None,
            Term::Local(id) => Some(f(self.locals[id].ty())),
            Term::Field(i) => Some(f(self.fields.borrow().ty(i))),
            Term::Ghost(g) => Some(f(&self.ghosts[g])),
        }
    }

    /// The range of integer term `t`'s type.
    fn term_range(&self, t: Term) -> Option<IntRange> {
        self.on_term_ty(t, int_range).flatten()
    }

    /// A term as `--explain` and diagnostics name it.
    pub(super) fn term_name(&self, t: Term, local: &dyn Fn(usize) -> String) -> String {
        match t {
            Term::Zero => "0".into(),
            Term::Local(id) => local(id),
            Term::Field(i) => {
                let fields = self.fields.borrow();
                let p = &fields.path(i);
                let mut s = local(p.root);
                for f in &p.path {
                    let _ = write!(s, ".{f}");
                }
                s
            }
            Term::Ghost(g) => format!("#{g}"),
        }
    }
}

/// The pointee of borrow type `ty`, or `ty` itself when it is no borrow.
fn pointee_of(ty: Cow<'_, Ty>) -> Result<Cow<'_, Ty>, Cow<'_, Ty>> {
    match ty {
        Cow::Borrowed(Ty::Borrow(_, t, _)) => Ok(Cow::Borrowed(t)),
        Cow::Owned(Ty::Borrow(_, t, _)) => Ok(Cow::Owned(*t)),
        ty => Err(ty),
    }
}

impl<'p> Checker<'p> {
    /// The path from a local that place `e` names, and its type: fields of structs, through
    /// borrows. `None` for any other place (a box, a `Ref`, `self`).
    fn field_path<'c>(&self, ctx: &'c Ctx, e: &Expr) -> Option<(FieldPath, Cow<'c, Ty>)> {
        match &e.kind {
            ExprKind::Var(_) => Some(ctx.local_path(ctx.var_local(e)?)),
            ExprKind::Deref(b, _) => {
                let (mut p, ty) = self.field_path(ctx, b)?;
                p.deref = true;
                Some((p, pointee_of(ty).ok()?))
            }
            ExprKind::Field(b, f) => {
                let b = if f == "len" {
                    self.slice_view(ctx, b)
                } else {
                    b
                };
                let (p, ty) = self.field_path(ctx, b)?;
                self.extend_path(p, ty, [Step::field(f)])
            }
            // A write through `x.[f]` may write any field of `x` (W-FieldLoop clause 4).
            ExprKind::ReflectField(b, _) => self.field_path(ctx, b),
            _ => None,
        }
    }

    /// `*s` for a slice borrow `s` is `s` when its length is read: the length is in the borrow.
    fn slice_view<'e>(&self, ctx: &Ctx, mut e: &'e Expr) -> &'e Expr {
        while let ExprKind::Deref(b, _) = &e.kind
            && let Some(p) = self.pure_place(ctx, b)
            && let Ty::Borrow(_, t, _) = &*p.ty
            && let Ty::Slice(..) = **t
        {
            e = b;
        }
        e
    }

    /// The struct place `e` holds, through borrows, boxes and references.
    fn place_struct(&self, ctx: &Ctx, e: &Expr) -> Option<&'p StructDecl> {
        match strip_pointers(&self.pure_place(ctx, e)?.ty) {
            Ty::Named(n, _, _) => self.idx.struct_decl(n),
            _ => None,
        }
    }

    /// Path `p` of type `ty` extended by struct fields `steps` as written, through borrows.
    fn extend_path<'c>(
        &self,
        mut p: FieldPath,
        mut ty: Cow<'c, Ty>,
        steps: impl IntoIterator<Item = Step>,
    ) -> Option<(FieldPath, Cow<'c, Ty>)> {
        for s in steps {
            // A slice's or byte view's length is in its fat borrow, and a `Str`'s in the value:
            // it reads no storage, so writes there keep it.
            let mut layers = 0;
            let mut inner = &*ty;
            while let Ty::Borrow(_, t, _) = inner {
                layers += 1;
                inner = t;
            }
            let sized = matches!(inner, Ty::Slice(..)) || (layers == 0 && *inner == Ty::Str);
            if sized && matches!(&s, Step::Field(f) if &**f == "len") {
                p.deref |= layers > 1;
                p.path.push(Step::Len);
                ty = Cow::Owned(Ty::Fixed(IntTy::Usize));
                continue;
            }
            loop {
                match pointee_of(ty) {
                    Ok(t) => {
                        p.deref = true;
                        ty = t;
                    }
                    Err(t) => {
                        ty = t;
                        break;
                    }
                }
            }
            let (Ty::Named(n, _, args), Step::Field(f)) = (&*ty, &s) else {
                return None;
            };
            let fty = self.idx.field_ty(n, args, f)?;
            p.path.push(s);
            ty = Cow::Owned(fty);
        }
        Some((p, ty))
    }

    /// The term an integer field place `e` reads, unless code may change it behind this path.
    fn field_term(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<Term> {
        let (p, ty) = self.field_path(ctx, e)?;
        ctx.path_term(flow, p, ty)
    }

    /// `e` as a value of the fragment: a literal, an integer local or field, one plus or minus
    /// a literal through an operation that cannot wrap (`add[p]`, `add_proved`, `sub`
    /// likewise), or one converted losslessly (`from`), the same integer.
    pub(super) fn affine_of(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<Affine> {
        // A call's result its declared result facts name (R-EnsureFact clause 3).
        if let Some(g) = ctx.result_term(e, None) {
            return Some(Affine::term(g));
        }
        match &e.kind {
            ExprKind::Int(n) => Some(Affine::constant(*n as i128)),
            ExprKind::IntLit(n, _) => Some(Affine::constant(*n as i128)),
            // A `const` is its value, exactly as a literal (systems.md §12.3).
            ExprKind::Const(_, Some(v)) => v.as_int().map(Affine::constant),
            ExprKind::Var(x) => ctx.int_local(flow, x).map(Affine::local),
            ExprKind::Field(..) => self.field_term(ctx, flow, e).map(Affine::term),
            ExprKind::Block(b) => transparent_tail(b).and_then(|t| self.affine_of(ctx, flow, t)),
            ExprKind::Binary(..) => constant_of(e).map(|(n, _)| Affine::constant(n)),
            ExprKind::Call { callee, args, .. } => {
                if let Some(x) = lossless(e) {
                    return self.affine_of(ctx, flow, x);
                }
                let b = Builtin::from_name(callee)?;
                if !b.fact_value() {
                    return constant_of(e).map(|(n, _)| Affine::constant(n));
                }
                match (b, &args[..]) {
                    (Builtin::Bytes(_), [s]) => self.len_term(ctx, flow, s),
                    (_, [l, r]) => {
                        let op: fn(Affine, Affine) -> Option<Affine> = match b.arith()? {
                            ArithOp::Add => Affine::add,
                            ArithOp::Sub => Affine::sub,
                            _ => return None,
                        };
                        op(self.affine_of(ctx, flow, l)?, self.affine_of(ctx, flow, r)?)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `let` of view or `Str` local `id` to a value of length `len` (`len_fact` of its
    /// initialiser): its `len` term is that value, or positive for a reflected name
    /// (R-OverflowFact clause 2), so `let s = b"ab";` proves `s[1]` and `let s =
    /// v.name.as_bytes();` proves `s[0]`.
    pub(super) fn bind_len_fact(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        id: usize,
        len: Option<LenFact>,
    ) {
        let Some(len) =
            len.filter(|_| matches!(strip_borrows(ctx.locals[id].ty()), Ty::Slice(..) | Ty::Str))
        else {
            return;
        };
        let (p, ty) = ctx.local_path(id);
        if let Some((p, ty)) = self.extend_path(p, ty, [Step::field("len")])
            && let Some(t) = ctx.path_term(flow, p, ty)
        {
            flow.facts.assume(match len {
                LenFact::Is(len) => Atom::Eq(Affine::term(t), len),
                LenFact::Positive => Atom::Lt(Affine::constant(0), Affine::term(t)),
            });
        }
    }

    /// What the length of `e` is known to be (`bind_len_fact`): its value (`len_term`), else
    /// positive where `e` is a reflected name or its bytes.
    pub(super) fn len_fact(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<LenFact> {
        match self.len_term(ctx, flow, e) {
            Some(len) => Some(LenFact::Is(len)),
            None => reflected_name(e).then_some(LenFact::Positive),
        }
    }
}

/// The value of `e`, an integer constant or an operation on constants whose exact value its
/// type holds on every target, so that a form that wraps, traps or is proved gives it alike
/// (R-OverflowFact clause 2), and its type's range, where `e` alone says its type.
fn constant_of(e: &Expr) -> Option<(i128, Option<IntRange>)> {
    let leaf = |n: i128, ty: &Ty| Some((n, Some(int_range(ty)?)));
    let (op, l, r) = match &e.kind {
        ExprKind::Int(n) => return leaf(*n as i128, &Ty::Int),
        ExprKind::IntLit(n, None) => return Some((*n as i128, None)),
        ExprKind::IntLit(n, Some(it)) => return leaf(*n as i128, &Ty::Fixed(*it)),
        ExprKind::Const(_, Some(v)) => return leaf(v.as_int()?, &v.ty),
        ExprKind::Block(b) => return constant_of(transparent_tail(b)?),
        ExprKind::Binary(op, l, r) => {
            let op = match op {
                BinOp::WrapAdd => Builtin::Add,
                BinOp::WrapSub => Builtin::Sub,
                BinOp::WrapMul => Builtin::Mul,
                BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq => return None,
            };
            (op, &**l, &**r)
        }
        ExprKind::Call { callee, args, .. } => {
            let [l, r] = &args[..] else { return None };
            (Builtin::from_name(callee)?, l, r)
        }
        _ => return None,
    };
    // The right one first: it is the literal where a chain has a variable at its left end.
    let (b, right) = constant_of(r)?;
    let (a, left) = constant_of(l)?;
    let shift = matches!(op.arith(), Some(ArithOp::Shl | ArithOp::Shr));
    let range = left.or(right.filter(|_| !shift))?;
    let n = match op {
        Builtin::BitAnd => a & b,
        Builtin::BitOr => a | b,
        Builtin::BitXor => a ^ b,
        Builtin::CheckedAdd
        | Builtin::CheckedSub
        | Builtin::CheckedMul
        | Builtin::CheckedDiv
        | Builtin::CheckedRem => return None,
        _ => match op.arith()? {
            ArithOp::Add => a + b,
            ArithOp::Sub => a - b,
            ArithOp::Mul => a.checked_mul(b)?,
            ArithOp::Div => a.checked_div(b)?,
            ArithOp::Rem => a.checked_rem(b)?,
            shift => {
                let by = u32::try_from(b).ok().filter(|b| *b < range.bits)?;
                match shift {
                    ArithOp::Shl => a.checked_mul(1 << by)?,
                    _ => a >> by,
                }
            }
        },
    };
    let (lo, hi) = range.require;
    (lo <= n && n <= hi).then_some((n, Some(range)))
}

/// What a `let` knows of the length of the byte view or `Str` it binds (`Checker::len_fact`).
pub(super) enum LenFact {
    /// It is this value of the fragment: a literal's, a `const`'s, a borrowed array's.
    Is(Affine),
    /// It is at least 1: a reflected name is an identifier, or a payload field's position in
    /// decimal, whichever variant, field or type the body is checked over (W-FieldLoop).
    Positive,
}

/// Whether `e` is `v.name`, `f.name` or `type_name<T>()`, or `str_bytes` of one.
fn reflected_name(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Reflect(ReflectQuery::Name(_) | ReflectQuery::TypeName(..)) => true,
        ExprKind::Call { callee, args, .. }
            if Builtin::from_name(callee) == Some(Builtin::Bytes(BytesOp::StrBytes)) =>
        {
            matches!(&args[..], [s] if reflected_name(s))
        }
        _ => false,
    }
}

/// What `Checker::picked` read of an `if` expression a local is bound to: the facts before the
/// binding and, per branch, what its condition tested there and its value or bounds.
pub(super) struct Picked {
    base: Facts,
    arms: [(Atom, Option<Affine>, Vec<Bound>); 2],
}

/// A bound on an integer value, read where it is evaluated (`Checker::value_bounds`): the value
/// is at most (`Le`) or at least (`Ge`) a value of the fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Bound {
    Le(Affine),
    Ge(Affine),
}

impl Bound {
    fn value(self) -> Affine {
        match self {
            Bound::Le(v) | Bound::Ge(v) => v,
        }
    }
}

/// `v`'s constant bound above (`up`) or below it, on facts `f`.
fn constant_bound(f: &Facts, v: Affine, up: bool) -> Option<i128> {
    match v.term {
        None => Some(v.offset),
        Some(t) if up => f.bound(t, Term::Zero).map(|h| h + v.offset),
        Some(t) => f.bound(Term::Zero, t).map(|l| v.offset - l),
    }
}

/// Whether bounds `bs` of a value put it at least `0` on facts `f`.
fn nonneg(f: &Facts, bs: &[Bound]) -> bool {
    let zero = Affine::constant(0);
    (bs.iter()).any(|b| matches!(*b, Bound::Ge(v) if f.entails(zero, v, 0)))
}

/// The upper bounds among `bs`.
fn uppers(bs: &[Bound]) -> impl Iterator<Item = Bound> + '_ {
    bs.iter().copied().filter(|b| matches!(b, Bound::Le(_)))
}

/// Bounds sorted, upper ones first, without repeats.
fn tidy(mut out: Vec<Bound>) -> Vec<Bound> {
    out.sort_by_key(|b| (matches!(b, Bound::Ge(_)), b.value().term, b.value().offset));
    out.dedup();
    out
}

/// The operand of a lossless conversion between integer types, `from<S, D>(x)` (R-Convert
/// clause 2): the same integer.
fn lossless(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Call {
            callee,
            targs,
            args,
            ..
        } if Builtin::from_name(callee) == Some(Builtin::Convert(ConvertOp::From))
            && targs.len() == 2
            && targs.iter().all(|(t, _)| int_range(t).is_some()) =>
        {
            args.first()
        }
        _ => None,
    }
}

impl<'p> Checker<'p> {
    /// What the facts where `e` is evaluated tell of its integer value (R-OverflowFact clause
    /// 17): bounds by values of the fragment. A value of the fragment is its own two bounds, a
    /// lossless conversion has its operand's, and a conditional of values of the fragment
    /// those both branches entail (`branch_bounds`). Of an operation: a sum or difference that
    /// cannot wrap (`add[p]`, `sub[p]`, `add_proved`, `sub_proved`) is bounded by its operands'
    /// bounds (`sum_bounds`); a remainder `rem_proved(a, b)` (or trapping `rem(a, b)`, which
    /// returns only with the same value) by a `b` of the fragment the facts make positive is
    /// below `b`, and at least `0` and at most `a`'s upper bounds when `a`'s bounds make
    /// `a ≥ 0`; a bitwise `and` by `and_bounds`, a right shift or a quotient by
    /// `quotient_bounds`. The first operand's bounds are read where the second has been
    /// evaluated too, so they count only when evaluating the second writes nothing. Empty for
    /// any other value.
    pub(super) fn value_bounds(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Vec<Bound> {
        if let Some(v) = self.affine_of(ctx, flow, e) {
            return vec![Bound::Le(v), Bound::Ge(v)];
        }
        let e = match &e.kind {
            ExprKind::Block(b) => match transparent_tail(b) {
                Some(t) => t,
                None => return Vec::new(),
            },
            _ => e,
        };
        if let Some(x) = lossless(e) {
            return self.value_bounds(ctx, flow, x);
        }
        let (callee, args) = match &e.kind {
            ExprKind::If(c, t, u) => return self.branch_bounds(ctx, flow, c, (t, u)),
            ExprKind::Call { callee, args, .. } => (callee, args),
            _ => return Vec::new(),
        };
        let (Some(op), [l, r]) = (Builtin::from_name(callee), &args[..]) else {
            return Vec::new();
        };
        let xs = if self.unchanged_by(ctx, r) {
            self.value_bounds(ctx, flow, l)
        } else {
            Vec::new()
        };
        match op {
            Builtin::Rem | Builtin::Proved(ProvedOp::Rem) => {
                let Some(b) = self.affine_of(ctx, flow, r) else {
                    return Vec::new();
                };
                let extra: Vec<Affine> = std::iter::once(b)
                    .chain(xs.iter().map(|x| x.value()))
                    .collect();
                let f = self.facts_with_ranges(ctx, flow, &extra);
                let zero = Affine::constant(0);
                let positive = f.entails(Affine::constant(1), b, 0)
                    || f.entails_ne(b, 0) && f.entails(zero, b, 0);
                if !positive {
                    return Vec::new();
                }
                let mut out = vec![Bound::Le(b.plus(-1))];
                if nonneg(&f, &xs) {
                    out.push(Bound::Ge(zero));
                    out.extend(uppers(&xs));
                }
                out
            }
            Builtin::BitAnd => {
                let ys = self.value_bounds(ctx, flow, r);
                self.and_bounds(ctx, flow, &xs, &ys)
            }
            Builtin::Shr
            | Builtin::Proved(ProvedOp::Shr)
            | Builtin::Div
            | Builtin::Proved(ProvedOp::Div) => {
                let ks = self.value_bounds(ctx, flow, r);
                let shift = op.arith() == Some(ArithOp::Shr);
                self.quotient_bounds(ctx, flow, shift, &xs, &ks)
            }
            _ if op.fact_value() => {
                let ys = self.value_bounds(ctx, flow, r);
                self.sum_bounds(ctx, flow, op.arith() == Some(ArithOp::Sub), &xs, &ys)
            }
            _ => Vec::new(),
        }
    }

    /// The bounds of `x & y` from bounds `xs` of `x` and `ys` of `y`: its bits are a subset of
    /// each operand's, so an operand at least `0` puts it between `0` and that operand's upper
    /// bounds (`c & 31 ≤ 31` for any `c`).
    fn and_bounds(&self, ctx: &Ctx, flow: &Flow, xs: &[Bound], ys: &[Bound]) -> Vec<Bound> {
        let values: Vec<Affine> = xs.iter().chain(ys).map(|b| b.value()).collect();
        let f = self.facts_with_ranges(ctx, flow, &values);
        let mut out = Vec::new();
        for bs in [xs, ys] {
            if nonneg(&f, bs) {
                out.push(Bound::Ge(Affine::constant(0)));
                out.extend(uppers(bs));
            }
        }
        tidy(out)
    }

    /// The bounds of `x >> k` (`shift`) or `x / k` from bounds `xs` of `x` and `ks` of `k`, when
    /// `x ≥ 0` and `k` is at least `0` (a shift) or `1` (a quotient) by a constant lower bound
    /// `k₀`: between `0` and each upper bound of `x`, at most `x`'s constant upper bound shifted
    /// right by (divided by) `k₀`, and at least its constant lower bound shifted by (divided by)
    /// `k`'s constant upper bound. A shift or quotient that returns has an amount within the
    /// width and a nonzero divisor (`shr[p]` traps, `shr_proved` is proved).
    fn quotient_bounds(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        shift: bool,
        xs: &[Bound],
        ks: &[Bound],
    ) -> Vec<Bound> {
        let values: Vec<Affine> = xs.iter().chain(ks).map(|b| b.value()).collect();
        let f = self.facts_with_ranges(ctx, flow, &values);
        let lowest = |bs: &[Bound]| {
            (bs.iter())
                .filter_map(|b| match *b {
                    Bound::Ge(v) => constant_bound(&f, v, false),
                    Bound::Le(_) => None,
                })
                .max()
        };
        let highest = |bs: &[Bound]| {
            (bs.iter())
                .filter_map(|b| match *b {
                    Bound::Le(v) => constant_bound(&f, v, true),
                    Bound::Ge(_) => None,
                })
                .min()
        };
        let Some(k0) = lowest(ks).filter(|&k| k >= i128::from(!shift)) else {
            return Vec::new();
        };
        if !nonneg(&f, xs) {
            return Vec::new();
        }
        let apply = |x: i128, k: i128| if shift { x >> k.min(127) } else { x / k };
        let mut out = vec![Bound::Ge(Affine::constant(0))];
        out.extend(uppers(xs));
        if let Some(hi) = highest(xs) {
            out.push(Bound::Le(Affine::constant(apply(hi, k0))));
        }
        if let (Some(lo), Some(k1)) = (lowest(xs), highest(ks))
            && k1 >= k0
        {
            out.push(Bound::Ge(Affine::constant(apply(lo, k1))));
        }
        tidy(out)
    }

    /// The bounds of `if c { t } else { u }` when `c` compares values of the fragment
    /// (`compared`) and `t` and `u` are values of the fragment that write nothing
    /// (`unchanged_by`, since they are read after the `if`): each of `c`'s two sides, `t` and `u`
    /// that bounds `t` on facts with what `c` tested true and `u` on facts with it false
    /// (`if a < b { a } else { b }` is at most `a` and at most `b`).
    fn branch_bounds(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &Expr,
        (t, u): (&Block, &Block),
    ) -> Vec<Bound> {
        let value = |b: &Block| {
            (transparent_tail(b).filter(|e| self.unchanged_by(ctx, e)))
                .and_then(|e| self.affine_of(ctx, flow, e))
        };
        let (Some(Cond::Tested(yes, no)), Some(x), Some(y)) =
            (self.compared(ctx, flow, c), value(t), value(u))
        else {
            return Vec::new();
        };
        let candidates: Vec<Affine> = yes.affines().into_iter().chain([x, y]).collect();
        let mut on_yes = self.facts_with_ranges(ctx, flow, &candidates);
        let mut on_no = on_yes.clone();
        on_yes.assume(yes);
        on_no.assume(no);
        let mut out = Vec::new();
        for v in candidates {
            if on_yes.entails(x, v, 0) && on_no.entails(y, v, 0) {
                out.push(Bound::Le(v));
            }
            if on_yes.entails(v, x, 0) && on_no.entails(v, y, 0) {
                out.push(Bound::Ge(v));
            }
        }
        tidy(out)
    }

    /// `value_bounds` of a value that is no value of the fragment, which `bind_fact` binds.
    pub(super) fn result_bounds(&self, ctx: &Ctx, flow: &Flow, init: &Expr) -> Vec<Bound> {
        if self.affine_of(ctx, flow, init).is_some() {
            return Vec::new();
        }
        self.value_bounds(ctx, flow, init)
    }

    /// The bounds of `a + b` (`a − b` when `sub`) from bounds `xs` of `a` and `ys` of `b`
    /// (R-OverflowFact clause 3): `u + w` for bounds `u`, `w` on one side (`u − w` for `w` on the
    /// other side), where a term in `w` is replaced by its bound against `0`; for a sum also
    /// `w + u` with `u`'s term so replaced, and for a difference of two terms also the bound
    /// between them. No bound names two terms.
    fn sum_bounds(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        sub: bool,
        xs: &[Bound],
        ys: &[Bound],
    ) -> Vec<Bound> {
        if xs.is_empty() || ys.is_empty() {
            return Vec::new();
        }
        let values: Vec<Affine> = xs.iter().chain(ys).map(|x| x.value()).collect();
        let f = self.facts_with_ranges(ctx, flow, &values);
        let mut out = Vec::new();
        for &x in xs {
            for &y in ys {
                let (up, u, w) = match (x, y) {
                    (Bound::Le(u), Bound::Le(w)) if !sub => (true, u, w),
                    (Bound::Ge(u), Bound::Ge(w)) if !sub => (false, u, w),
                    (Bound::Le(u), Bound::Ge(w)) if sub => (true, u, w),
                    (Bound::Ge(u), Bound::Le(w)) if sub => (false, u, w),
                    _ => continue,
                };
                let side = |v: Affine| if up { Bound::Le(v) } else { Bound::Ge(v) };
                // `w` on the side it bounds the result from.
                let w_up = up != sub;
                if let Some(c) = constant_bound(&f, w, w_up) {
                    out.push(side(u.plus(if sub { -c } else { c })));
                }
                match (u.term, w.term) {
                    _ if !sub => out.extend(constant_bound(&f, u, up).map(|c| side(w.plus(c)))),
                    (Some(tu), Some(tw)) => {
                        let d = if up {
                            f.bound(tu, tw)
                        } else {
                            f.bound(tw, tu).map(|c| -c)
                        };
                        out.extend(d.map(|d| side(Affine::constant(d + u.offset - w.offset))));
                    }
                    _ => {}
                }
            }
        }
        tidy(out)
    }

    /// The value `init` picks when it is `if c { t } else { u }` (through a transparent block)
    /// whose condition compares values of the fragment (`compared`) and whose branches' tails
    /// are values (R-OverflowFact clause 3): on each branch's path, what `c` tested there and
    /// the tail's value, else its bounds, read here, after the `if`, so only where the tails
    /// write nothing (`unchanged_by`).
    pub(super) fn picked(&self, ctx: &Ctx, flow: &Flow, init: &Expr) -> Option<Picked> {
        let init = match &init.kind {
            ExprKind::Block(b) => transparent_tail(b)?,
            _ => init,
        };
        let ExprKind::If(c, t, u) = &init.kind else {
            return None;
        };
        let Some(Cond::Tested(yes, no)) = self.compared(ctx, flow, c) else {
            return None;
        };
        let arm = |b: &Block, tested: Atom| {
            let e = transparent_tail(b).filter(|e| self.unchanged_by(ctx, e))?;
            let value = self.affine_of(ctx, flow, e);
            let bounds = match value {
                Some(_) => Vec::new(),
                None => self.value_bounds(ctx, flow, e),
            };
            Some((tested, value, bounds))
        };
        let arms = [arm(t, yes)?, arm(u, no)?];
        let base = flow.facts.clone();
        Some(Picked { base, arms })
    }

    /// The `&mut place` argument a call cannot keep, if it has one: the only argument code may
    /// write through, to a type that holds nothing to write through. The callee has nowhere to
    /// store the borrow, so it writes the place only during the call, unless the result keeps
    /// it: a result may hold a borrow only when declared to come from that argument alone and
    /// the pointee is raw-holding, whose own fields only `unsafe` code may lend out (R-UnsafeScope
    /// clause 6), so what it lends is element storage, no field a fact names. A parameter or
    /// result the callee sees only at its own type parameters (`opaque`, for the result its
    /// declared type `declared`) is neither a writer nor a keeper, and neither is a callback:
    /// code handed on stores no borrow (R-Escape clause 8), and what it writes of the caller's
    /// was forgotten where its closure was made. But what such code answers may be the borrow it
    /// was lent (`F: Fn(&mut T) -> R`, `f(t)`), so `named` are those too (`Met::answered`).
    pub(super) fn transient_mut_arg<'e>(
        &self,
        (decl, params): (&[Param], &[Ty]),
        (ret, declared, named): (&Ty, &Ty, &[String]),
        args: &'e [Expr],
    ) -> Option<&'e Expr> {
        let opaque = |k: usize| decl.get(k).is_some_and(|d| self.opaque(&d.ty, named));
        let mut writers = params.iter().enumerate().filter(|&(k, t)| {
            !matches!(t, Ty::Fn(..)) && self.idx.may_write_through(t) && !opaque(k)
        });
        let (i, Ty::Borrow(Mutability::Mut, pointee, _)) = writers.next()? else {
            return None;
        };
        if writers.next().is_some() || self.idx.may_write_through(pointee) {
            return None;
        }
        if self.idx.carries_borrow(ret)
            && self.idx.carries_borrow(&erase_params_but(declared, named))
        {
            let declared = ret.declared_origins()?;
            let from_it = |p: &OriginPath| p.path.first() == decl.get(i).map(|d| &d.name);
            let element = matches!(&**pointee, Ty::Named(n, ..) if self.idx.raw_holding(n));
            if !element || !declared.iter().all(from_it) {
                return None;
            }
        }
        args.get(i)
            .filter(|a| matches!(a.kind, ExprKind::Borrow(Mutability::Mut, _)))
    }

    /// Whether a callee sees a value of declared type `declared` only at its own type
    /// parameters that no code other than its own sees (`named`, `met_tparams`): `declared`,
    /// erased of the others, holds nothing to write through. An op receives or returns values
    /// only of the types its effect's arguments name, and a callback or `dyn` box only of the
    /// types its signature names, so with no such op or code the callee can neither write
    /// through such a value nor put a borrow in it.
    pub(super) fn opaque(&self, declared: &Ty, named: &[String]) -> bool {
        !self
            .idx
            .may_write_through(&erase_params_but(declared, named))
    }

    /// Whether callee `f` may hand back what it is given for its parameter `i` (R-Footprint
    /// clause 10): a parameter not declared as a shared borrow, which hands on no `&mut`
    /// (W-Type clause 15), whose declared type names a type parameter and is one the callee
    /// sees only at its own type parameters (`opaque`), when its result's declared type names
    /// one of those type parameters or holds code (`holds_code`: a continuation or queue may
    /// hold the value), or another parameter's declared type names one where the callee may
    /// store a value of it (`has_mut_borrow`, through fields, payloads and boxes). One declared
    /// as a borrow or handle (`&`, `&mut`, `Ref`, `Rc`, `Gen`) is read with parameter `i`'s
    /// type parameters holding borrows and the others `copy`; one passed by value, a `Box`
    /// included, with every type parameter `copy`, so it counts only through an `&mut`, or an
    /// `&` reaching a `Mutex` payload, that it holds of its own: what it holds by value dies
    /// in the callee or leaves in its result, and nothing stores a value that may hold a
    /// borrow through a handle it holds (R-Store clause 2 refuses an `&mut` into `Ref` or `Rc`
    /// storage that can hold one, clause 3 a store into a node of a region whose owner the
    /// callee does not bind). The callee writes through no such value, but whatever `&mut`
    /// the caller instantiates it with then leaves the call in a value the caller holds, so
    /// the call hands it on as a copy of it is (clause 2). The cheap tests run first: a
    /// monomorphic callee's parameter names no type parameter.
    pub(super) fn hands_back(&self, f: &Callee<'_>, named: &[String], i: usize) -> bool {
        // An `&mut` parameter is never `opaque`: it may be written through.
        let Some(p) = (f.params.get(i)).filter(|p| !matches!(p.ty, Ty::Borrow(..))) else {
            return false;
        };
        let mut own = Vec::new();
        super::tywalk::ty_params(&p.ty, &mut own);
        if own.is_empty() {
            return false;
        }
        let names = |t: &Ty| super::tywalk::names_ty_param(t, &own);
        let ret = names(f.ret) || self.idx.holds_code(f.ret);
        let mut stores = (f.params.iter().enumerate())
            .filter(|&(j, q)| j != i && names(&q.ty))
            .peekable();
        if (!ret && stores.peek().is_none()) || !self.opaque(&p.ty, named) {
            return false;
        }
        if ret {
            return true;
        }
        let bounds = |held: bool| -> Vec<TypeParam> {
            (f.tparams.iter())
                .map(|tp| {
                    let mut tp = tp.clone();
                    tp.bound.copy |= !held || !own.contains(&tp.name);
                    tp.bound.kept = false;
                    tp
                })
                .collect()
        };
        let (mut behind, mut by_value) = (None, None);
        stores.any(|(_, q)| {
            let tps = match q.ty {
                Ty::Borrow(..) | Ty::RRef(..) | Ty::Rc(..) | Ty::Gen(..) => {
                    behind.get_or_insert_with(|| bounds(true))
                }
                _ => by_value.get_or_insert_with(|| bounds(false)),
            };
            self.idx.has_mut_borrow_with(&q.ty, (&tps[..]).into())
        })
    }

    /// An assignment to place `place` of `rhs`: forgets the terms it may change, then records
    /// the field it writes, when that is a term. (An integer local is `bind_fact`'s.)
    pub(super) fn assign_place_fact(&self, ctx: &Ctx, flow: &mut Flow, place: &Expr, rhs: &Expr) {
        let v = self.affine_of(ctx, flow, rhs);
        let target = self.field_term(ctx, flow, place);
        // `p.f = p.f + c` shifts what is known of `p.f` (`Facts::assign`): keep it until then.
        let shift = target.filter(|&t| v.is_some_and(|v| v.term == Some(t)));
        self.forget_writes_but(ctx, flow, (place, &Footprint::All), WriteSpan::Now, shift);
        if let Some(t) = target
            && let Some(r) = ctx.term_range(t)
        {
            flow.facts.assign(t, v, r.assume);
        }
    }

    /// An assignment of `rhs` to local `id`, `place`, no integer: forgets the terms it may
    /// change, then records the length of the view it now is. `v = &v[1..]` shifts `v.len`, whose
    /// old value the new length is told by, as `assign_place_fact` shifts a field.
    pub(super) fn assign_local_fact(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        (id, place): (usize, &Expr),
        rhs: &Expr,
    ) {
        let (p, ty) = ctx.local_path(id);
        let own = (self.extend_path(p, ty, [Step::field("len")]))
            .and_then(|(p, ty)| ctx.path_term(flow, p, ty));
        // Another term the store changes would speak of the new value: no length then.
        let view = (self.view_len(ctx, flow, rhs)).filter(|v| match v.term {
            Some(Term::Field(i)) if v.term != own => !self.read_out_of(ctx, flow, i, (id, place)),
            _ => true,
        });
        let shift = own.filter(|_| view.is_some_and(|v| v.term == own));
        self.forget_writes_but(ctx, flow, (place, &Footprint::All), WriteSpan::Now, shift);
        if let (Some(t), Some(v)) = (own, view)
            && let Some(r) = ctx.term_range(t)
        {
            flow.facts.assign(t, Some(v), r.assume);
        }
    }

    /// Whether field term `i` reads local `id`, `place`, or through a borrow that may point at it.
    fn read_out_of(&self, ctx: &Ctx, flow: &Flow, i: usize, (id, place): (usize, &Expr)) -> bool {
        let (root, deref) = {
            let fields = ctx.fields.borrow();
            let q = fields.path(i);
            (q.root, q.deref)
        };
        root == id
            || deref
                && (self.may_be_unfollowed(ctx, flow, ctx.fields.borrow().path(i))
                    || self.reaches(ctx, flow, root, &self.place_storage(ctx, flow, place)))
    }

    /// Forgets (for `WriteSpan::FromNow`, from now on) the terms a write to `place` covering
    /// `foot` below it may change (an assignment and an `&mut` lent cover it all, an `&mut`
    /// argument what the callee's footprint says): the place's local when it is one, that
    /// local's own fields on a path related to the place's, and each field read through a
    /// borrow that reaches the place's storage (`reaches`), as `forget_reached` compares them.
    pub(super) fn forget_writes(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        written: (&Expr, &Footprint),
        when: WriteSpan,
    ) {
        self.forget_writes_but(ctx, flow, written, when, None);
    }

    /// `forget_writes`, keeping term `keep`.
    fn forget_writes_but(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        (place, foot): (&Expr, &Footprint),
        when: WriteSpan,
        keep: Option<Term>,
    ) {
        let lasting = when == WriteSpan::FromNow;
        let kept = |i: usize| keep != Some(Term::Field(i));
        if ctx.in_elements(flow, place) && !self.past_held_pointer(ctx, place) {
            // Fields of elements are read only through borrows lent from element storage.
            let fields = ctx.fields.borrow();
            let into = |o: &usize| ctx.is_element(*o);
            flow.kill_fields(|flow, i| {
                let q = &fields.path(i);
                kept(i) && q.deref && flow.origins(q.root).iter().any(into)
            });
            return;
        }
        // An integer field is one slot: through any borrow, only a term ending in the same
        // field may read it. Anything wider may hold what any term reads.
        let int_field = match &place.kind {
            ExprKind::Field(_, f) if !lasting => (self.pure_place(ctx, place))
                .and_then(|p| int_range(&p.ty))
                .map(|_| f),
            _ => None,
        };
        let named = |q: &FieldPath| {
            int_field.is_none_or(|f| match q.path.last() {
                Some(Step::Field(g)) => **g == **f,
                _ => false,
            })
        };
        let fields = ctx.fields.borrow();
        // Behind a handle the place is region storage, which every handle into the region
        // reaches: an unknown write (`forget_unknown_writes`), narrowed to the integer field.
        let Some(lp) = self.loan_place(ctx, flow, place) else {
            let mut unique: BTreeMap<usize, bool> = BTreeMap::new();
            return flow.kill_fields(|flow, i| {
                let q = &fields.path(i);
                kept(i) && q.deref && named(q) && !self.handle_free(ctx, flow, q, &mut unique)
            });
        };
        // Through the root's own borrow alone, where the store lands, not all that may hold; past
        // one held there, all the root reaches.
        let direct = (ctx.place_root_local(place))
            .is_some_and(|r| ctx.through_root_borrow(place, r))
            && !self.past_held_pointer(ctx, place);
        let mut storage = match self.pure_place(ctx, place).filter(|_| direct) {
            Some(p) => (self.landing(ctx, flow, &lp, &p.ty).into_iter())
                .map(|(x, _)| x)
                .collect(),
            None => self.place_storage(ctx, flow, place),
        };
        // And where a pointer on the way may point (`Loan::repoint`).
        let may: Vec<usize> = (ctx.given(&storage))
            .flat_map(|(_, l)| l.base.iter().copied())
            .collect();
        storage.extend(may);
        storage.extend(ctx.past_payload(flow, &storage));
        let lent = self.field_path(ctx, place).map(|(p, _)| p);
        if let Some(p) = &lent
            && !p.deref
        {
            let root = Term::Local(p.root);
            if lasting {
                // A borrow may write any field of the root later: the root stands for them all.
                flow.facts.unsettle(root);
            } else if p.path.is_empty() {
                flow.facts.kill(root);
            }
        }
        let mut met: BTreeMap<usize, bool> = BTreeMap::new();
        flow.kill_fields(|flow, i| {
            let q = &fields.path(i);
            if !kept(i) {
                return false;
            }
            match &lent {
                // Through the same local: below the place, what the write covers; above it, all
                // of it; beside it, an owned field only while the root is lent.
                Some(p) if p.root == q.root && p.deref == q.deref => {
                    if let Some(rel) = q.path.strip_prefix(&p.path[..]) {
                        return foot.touches(rel);
                    }
                    let above = p.path.starts_with(&q.path);
                    // Two owned fields of what a borrow points to are apart as a local's are.
                    let beside = |q| self.owned_below(ctx, q);
                    if above || !q.deref || beside(p) && beside(q) {
                        return above || lasting;
                    }
                }
                // A borrow the root holds may be the one written.
                Some(p) if p.root == q.root && !p.deref => return named(q),
                _ => {}
            }
            if !q.deref {
                return storage.contains(&q.root);
            }
            named(q)
                && (self.may_be_unfollowed(ctx, flow, q)
                    || *met
                        .entry(q.root)
                        .or_insert_with(|| self.reaches(ctx, flow, q.root, &storage)))
        });
    }

    /// Whether a call handed `arg` of type `ty`, writing what `foot` covers through it, may
    /// change a term (`forget_handed` forgets something): code may write through the value,
    /// and it is no `&mut place` or `&mut` local that the callee leaves unwritten (its
    /// footprint is empty: no field, and no element storage, R-Footprint clause 3).
    pub(super) fn handed_writes(&self, (arg, ty): (&Expr, &Ty), foot: &Footprint) -> bool {
        self.idx.may_write_through(ty) && (lent(arg, ty).is_none() || foot != Footprint::NONE)
    }

    /// A call handed `arg`, which code may write through, writing what `foot` covers below the
    /// place it lends (an `&mut place`, or the pointee of an `&mut` local): that write
    /// (`forget_writes`). Anything else handed is an unknown write (`forget_unknown_writes`).
    pub(super) fn forget_handed(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        (arg, ty): (&Expr, &Ty),
        foot: &Footprint,
    ) {
        let Some(l) = lent(arg, ty) else {
            return self.forget_unknown_writes(ctx, flow);
        };
        if foot != Footprint::NONE {
            self.forget_writes(ctx, flow, (&l.place(), foot), WriteSpan::Now);
        }
    }

    /// A call runs code beside the place an `&mut` argument lends, once its entry facts are
    /// checked: the code `held` it runs (R-Loan clause 7: the capability instances it is
    /// supplied, the called closure), the closures among its arguments, and a callee writing
    /// the region storage `puts` says it does. Each `&mut place` argument forgets
    /// what its footprint covers (`forget_handed`, `Footprint::All` where `foots` names none);
    /// any other field read through a borrow dies only where what the borrow reaches meets what
    /// that code writes (`held_writes`, `value_writes`), as R-Loan's handing check compares
    /// them, what it writes through the `&mut`s that place holds included (`**p = 5`, handed
    /// `&mut c`). Region storage written through handles, a callback parameter passed on and any
    /// other value code may write through write what is unknown (`forget_unknown_writes`). An
    /// argument `opaque` says the callee sees only at its own type parameters, which no
    /// capability's effect names and no callback writes through, forgets nothing.
    pub(super) fn forget_call(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        ((held, puts), (args, tys)): (CallCode<'_>, (&[Expr], &[Ty])),
        (closures, origins): (&[Option<Rc<ClosureSig>>], &[BTreeSet<usize>]),
        (foots, opaque): (&[&Footprint], &[bool]),
    ) {
        let mut unknown = puts;
        let mut writes = Led::default();
        let ws = (Grain::Atoms, Writes::All);
        for &h in held {
            if !ctx.held_puts(h).all.is_empty() {
                unknown = true;
            }
            writes.join(self.held_writes(ctx, flow, h, ws));
        }
        for (i, ((arg, ty), c)) in args.iter().zip(tys).zip(closures).enumerate() {
            if !self.idx.may_write_through(ty) || opaque.get(i).copied().unwrap_or(false) {
                continue;
            }
            if let Some(l) = lent(arg, ty) {
                let foot = foots.get(i).copied().unwrap_or(&Footprint::All);
                self.forget_handed(ctx, flow, (arg, ty), foot);
                // Its footprint says what it writes of the place, not what it does past it.
                if matches!(ty, Ty::Borrow(_, held, _) if self.has_mut_borrow(held))
                    && let Some(at) = self.loan_place(ctx, flow, &l.place())
                {
                    // Nor is the storage an element lies in, which its nodes reach, past it.
                    let around: BTreeSet<usize> = (at.base.iter())
                        .flat_map(|&e| ctx.element_ancestors(e))
                        .flat_map(|e| {
                            let of = &ctx.nodes.elements[&e].of;
                            of - &ctx.contents(flow, of)
                        })
                        .collect();
                    writes.join(Led::only(&self.behind_mut(ctx, flow, &at.base) - &around));
                }
                continue;
            }
            match c {
                Some(sig) if sig.puts.is_empty() => {
                    let o = &origins[i];
                    writes.join(self.value_writes(ctx, flow, (c, ty, o), ws));
                }
                // A callback parameter passed on writes what it captured, which this unit
                // sees as its own storage (R-Loan *Handing*), and what the code calling it hands
                // it: values this call was handed.
                None if let Some(id) = ctx.var_local(arg)
                    && matches!(ty, Ty::Fn(..))
                    && ctx.locals[id].closure.is_none() =>
                {
                    writes.join(self.held_writes(ctx, flow, id, ws));
                    unknown = true;
                }
                _ => {
                    // An `&mut` it holds may be of what a borrow here reaches, and so may one that
                    // it is, taken by a callee of a borrow handed to it (`same(v)`).
                    let (held, alone) = match ty {
                        Ty::Borrow(Mutability::Mut, u, _) => (&**u, true),
                        t => (t, false),
                    };
                    let o = &origins[i];
                    if self.shows_mut(held) {
                        writes.join(self.value_writes(ctx, flow, (&None, ty, o), ws));
                    } else if alone
                        && !arg.is_place()
                        && foots.get(i).is_none_or(|f| **f != *Footprint::NONE)
                    {
                        let there = self.value_writes(ctx, flow, (&None, ty, o), ws);
                        self.forget_pointed(ctx, flow, &there);
                    }
                    unknown = true;
                }
            }
        }
        if unknown {
            self.forget_unknown_writes(ctx, flow);
        }
        self.forget_reached(ctx, flow, &writes);
    }

    /// Drop glue ran for a value of type `ty` with origins `origins`: it writes through the
    /// `&mut`s that holds, and what is unknown.
    pub(super) fn forget_ended(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        ty: &Ty,
        origins: &BTreeSet<usize>,
    ) {
        if self.shows_mut(ty) {
            let ws = (Grain::Atoms, Writes::All);
            let writes = self.value_writes(ctx, flow, (&None, ty, origins), ws);
            self.forget_reached(ctx, flow, &writes);
        }
        self.forget_unknown_writes(ctx, flow);
    }

    /// Whether a value of type `ty` holds an `&mut` that the type says: what one of this code's
    /// type parameters may hold came from its caller, and is of nothing lent here.
    fn shows_mut(&self, ty: &Ty) -> bool {
        let tps = self.scope.tparams.tps();
        self.has_mut_borrow(ty) && {
            let known: Vec<(String, Ty)> = (TypeParam::types(&self.scope.tparams.list))
                .map(|tp| (tp.name.clone(), Ty::Unit))
                .collect();
            known.is_empty() || self.idx.has_mut_borrow_with(&ty.subst_ty(&known), tps)
        }
    }

    /// Whether a local beside borrow `root` holds an `&mut` through which code may write the
    /// storage `root` points to: one lent from it, which a later use of `root` ends (R-Loan).
    /// One of an element below that, or of another parameter in the same region, writes no field
    /// there. A write under a shared `root` ends that itself, so a later use of it is R-Loan.
    fn lent_beside(&self, ctx: &Ctx, flow: &Flow, root: usize) -> bool {
        if matches!(ctx.locals[root].ty(), Ty::Borrow(Mutability::Shared, ..)) {
            return false;
        }
        let ws = (Grain::Atoms, Writes::All);
        let origins = flow.origins(root);
        let lent = (origins.iter()).filter_map(|x| ctx.nodes.loans.get(x));
        let at: BTreeSet<usize> = (lent.flat_map(|l| &l.base).chain(origins).copied())
            .filter(|&x| !ctx.shape_node(x))
            .collect();
        (ctx.locals.iter().enumerate()).any(|(id, l)| {
            let ty = l.ty();
            id != root
                && flow.get(id)
                && !matches!(ty, Ty::Fn(..))
                && self.shows_mut(ty)
                && !(self.value_writes(ctx, flow, (&None, ty, flow.origins(id)), ws))
                    .named()
                    .is_disjoint(&at)
        })
    }

    /// Code whose writes are unknown writes all storage a handle may reach (R-OverflowFact
    /// clause 8): every field read through a borrow dies but those `handle_free` says no handle
    /// reaches, which only an `&mut` beside the borrow (R-Loan) can write.
    pub(super) fn forget_unknown_writes(&self, ctx: &Ctx, flow: &mut Flow) {
        let fields = ctx.fields.borrow();
        let mut unique: BTreeMap<usize, bool> = BTreeMap::new();
        flow.kill_fields(|flow, i| {
            let q = &fields.path(i);
            q.deref && !self.handle_free(ctx, flow, q, &mut unique)
        });
    }

    /// Whether field term `q`, read through a borrow, lies in unique shape-holding storage: in
    /// the referent of its borrow local, through owned struct fields, the referent holds a
    /// shape, and the borrow reaches no non-unique path. No handle reaches that storage
    /// (R-ShapeStable clauses 1 and 8), and an `&mut` reaching it is a loan beside the borrow
    /// (R-Loan), which no local holds (`lent_beside`). `unique` caches the answer per borrow
    /// local.
    fn handle_free(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        q: &FieldPath,
        unique: &mut BTreeMap<usize, bool>,
    ) -> bool {
        self.owned_below(ctx, q)
            && *unique.entry(q.root).or_insert_with(|| {
                self.unique_shape_storage(ctx, flow, q.root) && !self.lent_beside(ctx, flow, q.root)
            })
    }

    /// Whether term `q` reads a field of its root borrow's referent through owned struct
    /// fields alone.
    fn owned_below(&self, ctx: &Ctx, q: &FieldPath) -> bool {
        let Ty::Borrow(_, pointee, _) = ctx.locals[q.root].ty() else {
            return false;
        };
        let mut ty: Cow<'_, Ty> = Cow::Borrowed(&**pointee);
        for f in &q.path {
            let (Ty::Named(n, _, args), Step::Field(f)) = (&*ty, f) else {
                return false;
            };
            let Some(s) = self.idx.struct_decl(n) else {
                return false;
            };
            let Some(fd) = s.fields.iter().find(|x| *x.name == **f) else {
                return false;
            };
            ty = Cow::Owned(fd.ty.subst_ty(&subst_for(&s.tparams, args)));
        }
        true
    }

    /// Whether borrow local `root` points to storage holding a shape, reached by no non-unique
    /// path (R-ShapeStable clause 1): no handle reaches what it points to.
    fn unique_shape_storage(&self, ctx: &Ctx, flow: &Flow, root: usize) -> bool {
        let Ty::Borrow(_, pointee, _) = ctx.locals[root].ty() else {
            return false;
        };
        self.idx.holds_variant(pointee)
            && ctx
                .nodes
                .shared
                .is_none_or(|s| !flow.reach(flow.origins(root)).contains(&s))
    }

    /// `forget_call` for code `held` that runs here on no arguments: the instances a built-in's
    /// capabilities bring.
    pub(super) fn forget_ran(&self, ctx: &Ctx, flow: &mut Flow, held: &[usize]) {
        let call = ((held, false), (&[][..], &[][..]));
        self.forget_call(ctx, flow, call, (&[], &[]), (&[], &[]));
    }

    /// Forgets each field read through a borrow that reaches what `writes` holds (`reaches`), or
    /// that has no origins, which any write may meet, one that no node says among them.
    pub(super) fn forget_reached(&self, ctx: &Ctx, flow: &mut Flow, writes: &Led) {
        if writes.is_nothing() {
            return;
        }
        let (writes, _) = writes.parts();
        let past = ctx.past_payload(flow, writes);
        let writes = &(writes | &past);
        let fields = ctx.fields.borrow();
        let mut met: BTreeMap<usize, bool> = BTreeMap::new();
        flow.kill_fields(|flow, i| {
            let q = &fields.path(i);
            q.deref
                && (self.may_be_unfollowed(ctx, flow, q)
                    || *met
                        .entry(q.root)
                        .or_insert_with(|| self.reaches(ctx, flow, q.root, writes)))
        });
    }

    /// `forget_reached` of a write where an `&mut` points, which may lie in `writes`. One of an
    /// element writes no field of what holds it: those read through a borrow of elements alone.
    fn forget_pointed(&self, ctx: &Ctx, flow: &mut Flow, led: &Led) {
        let (writes, rest) = led.parts();
        let element = |x: &&usize| ctx.is_element(**x);
        let whole: BTreeSet<usize> = writes.iter().filter(|x| !element(x)).copied().collect();
        if whole.len() == writes.len() {
            return self.forget_reached(ctx, flow, led);
        }
        self.forget_reached(ctx, flow, &Led::new(whole, rest));
        let fields = ctx.fields.borrow();
        flow.kill_fields(|flow, i| {
            let q = &fields.path(i);
            q.deref
                && flow.origins(q.root).iter().any(|x| ctx.is_element(*x))
                && self.reaches(ctx, flow, q.root, writes)
        });
    }

    /// Whether what borrow local `root` reaches, `reach_atoms` of its origins, meets storage
    /// `writes` (`atoms_meet`): the one test of what a write may change behind a borrow. A
    /// borrow with no origins meets anything; one that storage with origins may hold does too
    /// (`may_be_unfollowed`).
    fn reaches(&self, ctx: &Ctx, flow: &Flow, root: usize, writes: &BTreeSet<usize>) -> bool {
        let reach = ctx.reach_atoms(flow, flow.origins(root));
        reach.is_empty() || self.atoms_meet(ctx, flow, &reach, writes)
    }

    /// Whether `q` may go through a borrow with no origins: one of its borrows is of a type that
    /// such a one is of (`Ctx::unfollowed`), or storage it passes has no origins itself, so that
    /// a borrow read out of it is one.
    fn may_be_unfollowed(&self, ctx: &Ctx, flow: &Flow, q: &FieldPath) -> bool {
        let mut passed: Vec<Ty> = Vec::new();
        let mut ty = Cow::Borrowed(ctx.locals[q.root].ty());
        let mut steps = q.path.iter();
        loop {
            while let Ty::Borrow(_, t, _) = &*ty {
                passed.push((**t).clone());
                ty = Cow::Owned((**t).clone());
            }
            let (Some(Step::Field(f)), Ty::Named(n, _, args)) = (steps.next(), &*ty) else {
                break;
            };
            let Some(next) = self.idx.field_ty(n, args, f) else {
                break;
            };
            ty = Cow::Owned(next);
        }
        let same = |a: &Ty, b: &Ty| {
            Ty::same_up_to_regions(std::slice::from_ref(a), std::slice::from_ref(b))
        };
        if (ctx.unfollowed.iter()).any(|u| passed.iter().any(|t| same(u, t))) {
            return true;
        }
        // What the root points at is its origins' to say.
        passed.len() > 1
            && (ctx.reach_atoms(flow, flow.origins(q.root)).into_iter())
                .filter(|&x| flow.origins(x).is_empty())
                .filter_map(|x| ctx.stood_ty(x))
                .any(|held| {
                    let mut borrows = Vec::new();
                    self.borrow_positions(held, &mut borrows);
                    (borrows.iter()).any(|b| {
                        matches!(b, Ty::Borrow(_, t, _) if passed[1..].iter().any(|p| same(t, p)))
                    })
                })
    }

    /// Whether what was read before `later` ran is still what the facts read after it: `later`
    /// writes nothing (`inert`). Every reading of a value after code that ran past it asks
    /// this: `compared` of a comparison's right operand, `value_bounds` and `sum_in_range` of an
    /// operation's second operand, `picked` and `branch_bounds` of the arms they read after the
    /// `if`; a call's arguments, read after all ran, are judged as one (`inert` at each call).
    fn unchanged_by(&self, ctx: &Ctx, later: &Expr) -> bool {
        self.inert(ctx, later)
    }

    /// What comparison `c`, just evaluated on `flow`, tested (`Cond::Tested`): what holds when
    /// it is true and when false, read where it tested it; `None` when it compares no terms, or
    /// when its right operand writes, so its left operand's terms read here may not be what was
    /// compared (`unchanged_by`).
    pub(super) fn compared(&self, ctx: &Ctx, flow: &Flow, c: &Expr) -> Option<Cond> {
        let ExprKind::Binary(op, a, b) = &c.kind else {
            return None;
        };
        if !self.unchanged_by(ctx, b) {
            return None;
        }
        let (x, y) = (self.affine_of(ctx, flow, a)?, self.affine_of(ctx, flow, b)?);
        Some(match op {
            BinOp::Lt => Cond::Tested(Atom::Lt(x, y), Atom::Le(y, x)),
            BinOp::Le => Cond::Tested(Atom::Le(x, y), Atom::Lt(y, x)),
            BinOp::Gt => Cond::Tested(Atom::Lt(y, x), Atom::Le(x, y)),
            BinOp::Ge => Cond::Tested(Atom::Le(y, x), Atom::Lt(x, y)),
            BinOp::Eq => Cond::Tested(Atom::Eq(x, y), Atom::Ne(x, y)),
            _ => return None,
        })
    }

    /// Code made here may change what it writes whenever it runs (a closure, a `par` body): no
    /// fact names `places`, the storage outside it that it writes (`walk::free_writes`), from
    /// now on.
    pub(super) fn unsettle_writes(&self, ctx: &mut Ctx, flow: &mut Flow, places: Vec<&Expr>) {
        for p in places {
            self.forget_writes(ctx, flow, (p, &Footprint::All), WriteSpan::FromNow);
            self.note_lent(ctx, flow, p, &Footprint::All);
        }
    }

    /// This path's facts with the type range of every integer term they or `extra` name.
    pub(super) fn facts_with_ranges(&self, ctx: &Ctx, flow: &Flow, extra: &[Affine]) -> Facts {
        self.facts_with_ranges_but(ctx, flow, extra, None)
    }

    /// `facts_with_ranges`, with every struct invariant over the field terms involved assumed
    /// (R-Invariant: every value of the type has it), except the one of the struct at `skip`,
    /// which a write there is checking.
    fn facts_with_ranges_but(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        extra: &[Affine],
        skip: Option<&FieldPath>,
    ) -> Facts {
        let mut f = flow.facts.clone();
        // Sorted and deduplicated: the order a `BTreeSet` would give, without its nodes.
        let mut terms: Vec<Term> = (f.named().chain(extra.iter().filter_map(|a| a.term)))
            .filter(|&t| t != Term::Zero)
            .collect();
        terms.sort_unstable();
        terms.dedup();
        for &t in &terms {
            for atom in self.invariant_atoms(ctx, flow, t, skip) {
                f.assume(atom);
            }
        }
        terms.extend(f.named().filter(|&t| t != Term::Zero));
        terms.sort_unstable();
        terms.dedup();
        for t in terms {
            if let Some(r) = ctx.term_range(t) {
                f.range(t, r.assume.0, r.assume.1);
            }
        }
        f
    }

    /// The struct holding the last field of term `t`, with the path to it and its type.
    fn container<'c>(
        &self,
        ctx: &'c Ctx,
        t: Term,
    ) -> Option<(FieldPath, Cow<'c, Ty>, &'p StructDecl)> {
        let Term::Field(i) = t else {
            return None;
        };
        let fields = ctx.fields.borrow();
        let p = &fields.path(i);
        let (_, prefix) = p.path.split_last()?;
        let (base, ty) = ctx.local_path(p.root);
        let (q, cty) = self.extend_path(base, ty, prefix.iter().cloned())?;
        let Ty::Named(n, _, _) = strip_borrows(&cty) else {
            return None;
        };
        let s = self.idx.struct_decl(n)?;
        Some((q, cty, s))
    }

    /// What struct `s`'s invariant says of the value at path `q` of type `ty`: its atoms over
    /// the field terms of `q`, `None` where one is not a term here.
    fn invariant_at(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        s: &StructDecl,
        (q, ty): (&FieldPath, &Ty),
    ) -> Vec<Option<Atom>> {
        let side = |t: &FactTerm| {
            fact_value(t, |path| {
                let steps = path.iter().map(Step::field);
                let (p, fty) = self.extend_path(q.clone(), Cow::Borrowed(ty), steps)?;
                ctx.path_term(flow, p, fty).map(Affine::term)
            })
        };
        (s.invariant.iter())
            .map(|r| Some(fact_atom(r.op, side(&r.lhs)?, side(&r.rhs)?)))
            .collect()
    }

    /// The atoms struct invariants give for term `t`: those of the struct whose field it reads,
    /// unless that struct sits at `skip`'s path.
    fn invariant_atoms(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        t: Term,
        skip: Option<&FieldPath>,
    ) -> Vec<Atom> {
        let Some((q, ty, s)) = self.container(ctx, t) else {
            return Vec::new();
        };
        if skip.is_some_and(|s| s.root == q.root && s.path == q.path) {
            return Vec::new();
        }
        (self.invariant_at(ctx, flow, s, (&q, &ty)).into_iter())
            .flatten()
            .collect()
    }

    /// R-Invariant at `place = rhs` for a field `place` a struct invariant names, taken before
    /// the write: the facts with the invariant of the old value assumed, the written term and
    /// the value it gets. `None` when no invariant names the field.
    pub(super) fn invariant_before_write(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        place: &Expr,
        rhs: &Expr,
    ) -> Option<InvariantWrite<'p>> {
        let ExprKind::Field(base, f) = &place.kind else {
            return None;
        };
        let s = self.place_struct(ctx, base)?;
        let names = |r: &Require| names_field(r, f);
        if !s.invariant.iter().any(names) {
            return None;
        }
        let checked = s.invariant.iter().filter(|r| names(r));
        let paths = self.field_path(ctx, base);
        let atoms: Vec<Option<Atom>> = match &paths {
            Some((q, qty)) => {
                let all = self.invariant_at(ctx, flow, s, (q, qty));
                (s.invariant.iter().zip(all))
                    .filter(|(r, _)| names(r))
                    .map(|(_, a)| a)
                    .collect()
            }
            None => vec![None; checked.clone().count()],
        };
        let extra: Vec<Affine> = atoms.iter().flatten().flat_map(Atom::affines).collect();
        Some(InvariantWrite {
            facts: self.facts_with_ranges(ctx, flow, &extra),
            target: self.field_term(ctx, flow, place),
            value: self.affine_of(ctx, flow, rhs),
            decl: s,
            checked: checked.zip(atoms).collect(),
        })
    }

    /// R-Invariant after the write `before` was taken for: the field's new value, with what was
    /// known before it, must keep each atom that names the field.
    pub(super) fn check_invariant_after(
        &mut self,
        ctx: &Ctx,
        before: InvariantWrite<'p>,
        span: Span,
    ) {
        let InvariantWrite {
            mut facts,
            target,
            value,
            decl,
            checked,
        } = before;
        if let Some(t) = target
            && let Some(r) = ctx.term_range(t)
        {
            facts.assign(t, value, r.assume);
        }
        for (r, a) in checked {
            let holds = target.is_some() && a.is_some_and(|a| facts.entails_atom(a));
            if !holds {
                let fact = crate::print::require_text(r);
                let msg = format!(
                    "this write may break `{}`'s invariant `{fact}`: the facts here do not entail it",
                    decl.name
                );
                self.err(Rule::Invariant, span, msg);
            }
        }
    }

    /// R-Invariant once a struct value at place `base` is fully initialised field by field:
    /// the facts must entail its invariant there, assuming no part of it.
    pub(super) fn check_invariant_complete(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        base: &Expr,
        span: Span,
    ) {
        let Some(s) = self.place_struct(ctx, base) else {
            return;
        };
        if s.invariant.is_empty() {
            return;
        }
        let Some((q, qty)) = self.field_path(ctx, base) else {
            return;
        };
        let atoms = self.invariant_at(ctx, flow, s, (&q, &qty));
        let extra: Vec<Affine> = atoms.iter().flatten().flat_map(Atom::affines).collect();
        let facts = self.facts_with_ranges_but(ctx, flow, &extra, Some(&q));
        for (r, a) in s.invariant.iter().zip(atoms) {
            if !a.is_some_and(|a| facts.entails_atom(a)) {
                let fact = crate::print::require_text(r);
                let msg = format!(
                    "this initialisation may break `{}`'s invariant `{fact}`: the facts here do not entail it",
                    s.name
                );
                self.err(Rule::Invariant, span, msg);
            }
        }
    }

    /// R-Invariant: `&mut` of a field a struct invariant names would let code break it.
    pub(super) fn invariant_field_borrow(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        let ExprKind::Field(b, f) = &place.kind else {
            return;
        };
        let Some(s) = self.place_struct(ctx, b) else {
            return;
        };
        if let Some(r) = s.invariant.iter().find(|r| names_field(r, f)) {
            let fact = crate::print::require_text(r);
            let msg = format!(
                "`&mut` of `{f}` would let code break `{}`'s invariant `{fact}`: assign the field instead",
                s.name
            );
            self.err(Rule::Invariant, span, msg);
        }
    }

    /// R-Invariant at a literal of struct `n` with field values `fields`.
    pub(super) fn check_invariant_literal(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        n: &str,
        fields: &[FieldInit],
        span: Span,
    ) {
        let Some(s) = self.idx.struct_decl(n) else {
            return;
        };
        if s.invariant.is_empty() {
            return;
        }
        let inert = fields.iter().all(|f| self.inert(ctx, &f.value));
        let side = |t: &FactTerm| {
            fact_value(t, |path| match path {
                [f] if inert => {
                    let v = &fields.iter().find(|x| x.name == *f)?.value;
                    self.affine_of(ctx, flow, v)
                }
                _ => None,
            })
        };
        let atoms: Vec<Option<Atom>> = (s.invariant.iter())
            .map(|r| Some(fact_atom(r.op, side(&r.lhs)?, side(&r.rhs)?)))
            .collect();
        let extra: Vec<Affine> = atoms.iter().flatten().flat_map(Atom::affines).collect();
        let facts = self.facts_with_ranges(ctx, flow, &extra);
        for (r, a) in s.invariant.iter().zip(atoms) {
            let why = match a {
                None => {
                    "a field it names is not a value of the fact fragment here (an integer literal, local or field, unchanged by evaluating the fields)"
                }
                Some(a) if !facts.entails_atom(a) => "the facts here do not entail it",
                Some(_) => continue,
            };
            let fact = crate::print::require_text(r);
            let msg =
                format!("this `{n}` literal must establish its invariant `{fact}`, and {why}");
            self.err(Rule::Invariant, span, msg);
        }
    }

    /// R-OverflowFact: `add_proved(a, b)` and kin perform nothing and are accepted only where
    /// the facts entail the result is in range and the divisor is nonzero. Clause 13 reads a
    /// divisor as a value of the fragment and every other operand it names by its bounds, so an
    /// operand it does not name may be anything: the dividend of a divisor the facts keep from
    /// `0` and `-1` (`g(a) % 11`, `(a +% 5) / 2`), and the value a shift moves, a vector's too.
    /// The operands are checked by the dispatcher (`info`, and a shift's `amount` type); this
    /// judges what they are.
    pub(super) fn check_proved(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        op: ProvedOp,
        s: &BuiltinSite,
        info: ExprInfo,
        amount: Option<Ty>,
    ) -> ExprInfo {
        let (name, args, span) = (op.name(), s.args, s.span);
        let (ty, eff) = (info.ty, info.eff);
        let lane = lane_ty(&ty);
        let Some(r) = int_range(&lane) else {
            return ExprInfo::new(ty, eff);
        };
        let found = self.clause13(ctx, flow, op, args, (&ty, r, amount.as_ref()));
        let missing = match found {
            Some(missing) => missing,
            None => {
                // The operands clause 13 reads: a shift or a division reads its left one only
                // through its bounds, which every value has, its type's range at least.
                let read = match op {
                    ProvedOp::Add | ProvedOp::Sub => args,
                    _ => &args[1..],
                };
                // A place some code may write behind the path is no term, whatever it was.
                let unsettled = read.iter().find(|e| {
                    self.field_path(ctx, e).is_some_and(|(p, _)| {
                        !p.deref && flow.facts.is_unstable(Term::Local(p.root))
                    })
                });
                // A sum or difference of two variables, which is a value of the fragment only
                // once bound to a local.
                let pair = read.iter().any(|e| {
                    matches!(&e.kind, ExprKind::Call { callee, .. }
                        if Builtin::from_name(callee).is_some_and(|b| b.fact_value() && b.arith().is_some()))
                });
                let lead = format!(
                    "`{name}` without `Panic` is accepted only where facts prove it in range, and an operand of `{HERE}`"
                );
                if unsettled.is_none()
                    && let Some(rw) = self.unwrap_proved(
                        ctx,
                        flow,
                        op,
                        (args, args.len() - read.len()),
                        (&ty, r, amount.as_ref()),
                    )
                {
                    let msg = format!(
                        "{lead} may wrap (`+%`, `-%`), and no fact follows a value that may"
                    );
                    self.err_rewrite(Rule::OverflowFact, span, msg, rw);
                    return ExprInfo::new(ty, eff);
                }
                let fixed = ctx.clause.as_ref().and_then(|c| c.fixed_row.as_deref());
                // An integer behind a borrow, `*pos += 1`.
                let behind = read.iter().find_map(|e| match &e.kind {
                    ExprKind::Deref(b, _) => match &b.kind {
                        ExprKind::Var(x) => Some(user_label(x)),
                        _ => None,
                    },
                    _ => None,
                });
                if let (None, Some(x), None) = (unsettled, &behind, fixed) {
                    let msg = format!(
                        "{lead} reads an integer behind a borrow: {}, or put `Panic` in the row to trap instead",
                        behind_borrow(x)
                    );
                    self.err(Rule::OverflowFact, span, msg);
                    return ExprInfo::new(ty, eff);
                }
                let msg = match (unsettled, fixed) {
                    (Some(e), Some(tr)) => format!(
                        "`{name}`: `{}` may change behind this path (an `&mut` borrow of it was taken, or a closure or `par` body that writes it was made), so no fact names it; {}, so use a wrapping (`+%`, `-%`) or `checked_` form",
                        show(e),
                        fixed_note(tr)
                    ),
                    (None, Some(tr)) if pair => format!(
                        "`{name}` without `Panic` is accepted only where facts prove it in range, and an operand of `{HERE}` adds or subtracts two variables: facts name such a value only once a `let` binds it (`let n = a - b;`, then use `n`); {}, so else use a wrapping (`+%`, `-%`) or `checked_` form",
                        fixed_note(tr)
                    ),
                    (None, Some(tr)) => format!(
                        "`{name}` without `Panic` is accepted only where facts prove it in range, and an operand of `{HERE}` is not a value facts name: they name integer literals, integer locals and fields, and one of those plus or minus a literal, and a call's result only where its callee's `ensures` names it; {}, so use a wrapping (`+%`, `-%`) or `checked_` form, or bind the operand with `let` and test that local itself",
                        fixed_note(tr)
                    ),
                    (Some(e), None) => format!(
                        "`{name}`: `{}` may change behind this path (an `&mut` borrow of it was taken, or a closure or `par` body that writes it was made), so no fact names it; put `Panic` in the row to trap instead, or use a wrapping or `checked_` form",
                        show(e)
                    ),
                    (None, None) if pair => format!(
                        "`{name}` without `Panic` is accepted only where facts prove it in range, and an operand of `{HERE}` adds or subtracts two variables: facts name such a value only once a `let` binds it (`let n = a - b;`, then use `n`), or put `Panic` in the row to trap instead"
                    ),
                    (None, None) => format!(
                        "`{name}` without `Panic` is accepted only where facts prove it in range, and an operand of `{HERE}` is not a value facts name: they name integer literals, integer locals and fields, and one of those plus or minus a literal, and a call's result only where its callee's `ensures` names it (a `Bool` a function returns, such as a guard `is_digit(c)`, establishes no fact either); use the wrapping form (`+%`, `-%`), put `Panic` in the row to trap instead, or bind the operand with `let` and test that local itself (`if c >= b'0'`)"
                    ),
                };
                self.err(Rule::OverflowFact, span, msg);
                return ExprInfo::new(ty, eff);
            }
        };
        let head = match op {
            ProvedOp::Shl | ProvedOp::Shr => "may shift past the width of its type",
            ProvedOp::Add | ProvedOp::Sub => "may overflow",
            ProvedOp::Div | ProvedOp::Rem => "may overflow or divide by zero",
        };
        if let Some(u) = missing {
            let why = self.unproved_why(ctx, flow, op, args, &ty, u);
            // A divisor a parameter's entry value gives: the `requires` keeping it nonzero, which
            // proves an unsigned division alone (a signed one also owes `MIN / -1`).
            let declare = (matches!(u, Unproved::Divisor) && r.require.0 >= 0)
                .then(|| self.affine_of(ctx, flow, &args[1]))
                .flatten()
                .and_then(|b| {
                    let f = self.facts_with_ranges(ctx, flow, &[b]);
                    ctx.entry_requires(&f, Atom::Ne(b, Affine::constant(0)))
                });
            if let Some(d) = declare {
                let msg = format!(
                    "`{name}` {head}: {why}; write `requires {}` on `{}` so its callers establish it, establish it with a dominating `if`, or use a `checked_` form",
                    d.text,
                    user_label(&d.function)
                );
                self.err_declare_fact(Rule::OverflowFact, span, msg, d);
                return ExprInfo::new(ty, eff);
            }
            let msg = match ctx.clause.as_ref().and_then(|c| c.fixed_row.as_deref()) {
                Some(tr) => format!(
                    "`{name}` {head}: {why}; {}, so use a wrapping (`+%`, `-%`) or `checked_` form, or establish it with a dominating `if`",
                    fixed_note(tr)
                ),
                None => format!(
                    "`{name}` {head}: {why}; put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or establish it with a dominating `if`"
                ),
            };
            self.err(Rule::OverflowFact, span, msg);
        }
        ExprInfo::new(ty, eff)
    }

    /// R-OverflowFact clause 13's judgement at arithmetic site `op`, its operands checked, of
    /// result type `ty` with lane range `r` and shift amount type `amount`: `None` when an
    /// operand is not what the clause reads, else what is missing, if anything.
    fn clause13(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        op: ProvedOp,
        args: &[Expr],
        (ty, r, amount): (&Ty, IntRange, Option<&Ty>),
    ) -> Option<Option<Unproved>> {
        // A shift amount's own type bounds it, which may be another unsigned one (W-Type).
        let ar = (amount.map(lane_ty))
            .and_then(|t| int_range(&t))
            .unwrap_or(r);
        match op {
            ProvedOp::Add | ProvedOp::Sub => self.sum_in_range(ctx, flow, op, args, r, ty),
            _ => self.divisor_or_amount(ctx, flow, op, args, (r, ar)),
        }
    }

    /// R-OverflowFact clause 13 at `[p]` arithmetic site `s` of scalar result type `ty`, its
    /// operands checked: whether the facts entail what the proved form's acceptance asks
    /// (`check_proved`), asked once here, lifting nothing and reporting nothing, recorded for
    /// native lowering (`Literals::entailed`). `*`, which has no proved form, and a vector,
    /// whose one proved form is a shift by one amount, are recorded never.
    pub(super) fn note_arith_entailed(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        s: &BuiltinSite,
        (ty, amount): (&Ty, Option<&Ty>),
    ) {
        let op = match s.name {
            Builtin::Add => ProvedOp::Add,
            Builtin::Sub => ProvedOp::Sub,
            Builtin::Div => ProvedOp::Div,
            Builtin::Rem => ProvedOp::Rem,
            Builtin::Shl => ProvedOp::Shl,
            Builtin::Shr => ProvedOp::Shr,
            _ => return,
        };
        let (Some(id), Some(r)) = (s.id, int_range(ty)) else {
            return;
        };
        let ok = matches!(
            self.clause13(ctx, flow, op, s.args, (ty, r, amount)),
            Some(None)
        );
        self.literals.note_entailed(id, ok);
    }

    /// An operand's bounds as clause 13 reads them (clause 17): its `value_bounds`, and for one
    /// that is an operation also its type's range on the widest target, as a term has. `None`
    /// when it has none.
    fn operand_bounds(&self, ctx: &Ctx, flow: &Flow, e: &Expr, r: IntRange) -> Option<Vec<Bound>> {
        let mut bs = self.value_bounds(ctx, flow, e);
        if !bs.is_empty() && self.affine_of(ctx, flow, e).is_none() {
            bs.push(Bound::Le(Affine::constant(r.assume.1)));
            bs.push(Bound::Ge(Affine::constant(r.assume.0)));
        }
        (!bs.is_empty()).then_some(bs)
    }

    /// R-OverflowFact clause 13 for `add_proved` and `sub_proved`: the result's bounds
    /// (`sum_bounds` of the operands' `operand_bounds`) keep it within the range on every
    /// target. `None` when an operand has no bounds; else what is missing, if anything.
    fn sum_in_range(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        op: ProvedOp,
        args: &[Expr],
        r: IntRange,
        ty: &Ty,
    ) -> Option<Option<Unproved>> {
        // The first operand's bounds are read where the second has been evaluated too: when
        // evaluating that writes, only its type's range is known of the first.
        let xs = if self.unchanged_by(ctx, &args[1]) {
            self.operand_bounds(ctx, flow, &args[0], r)?
        } else {
            let (lo, hi) = r.assume;
            vec![
                Bound::Le(Affine::constant(hi)),
                Bound::Ge(Affine::constant(lo)),
            ]
        };
        let ys = self.operand_bounds(ctx, flow, &args[1], r)?;
        let bounds = self.sum_bounds(ctx, flow, op == ProvedOp::Sub, &xs, &ys);
        let values: Vec<Affine> = bounds.iter().map(|b| b.value()).collect();
        let f = self.facts_with_ranges(ctx, flow, &values);
        let side = |s: Side| {
            f.is_infeasible()
                || bounds.iter().any(|b| match (*b, s) {
                    (Bound::Le(v), Side::Upper) | (Bound::Ge(v), Side::Lower) => {
                        ctx.within(&f, v, r, ty, s)
                    }
                    _ => false,
                })
        };
        let (hi, lo) = (side(Side::Upper), side(Side::Lower));
        if hi && lo {
            return Some(None);
        }
        let (Some(a), Some(b)) = (
            self.affine_of(ctx, flow, &args[0]),
            self.affine_of(ctx, flow, &args[1]),
        ) else {
            return Some(Some(Unproved::SumBounds));
        };
        let exact = if op == ProvedOp::Add {
            Affine::add(a, b)
        } else {
            Affine::sub(a, b)
        };
        let Some(v) = exact else {
            return Some(Some(Unproved::SumTerm));
        };
        // `i < n` keeps `i + 1` in range, not `i + 4`.
        let step = (v.offset - a.offset).abs();
        let near = b.term.is_none()
            && step > 1
            && Affine::add(a, Affine::constant((v.offset - a.offset).signum())).is_some_and(|o| {
                ctx.within(&f, o, r, ty, Side::Upper) && ctx.within(&f, o, r, ty, Side::Lower)
            });
        Some(Some(Unproved::Sum {
            side: if hi { Side::Lower } else { Side::Upper },
            terms: [a.term, b.term],
            step: near.then_some(step),
        }))
    }

    /// What `check_proved` reports clause 13 found missing at arithmetic site `op` of operands
    /// `args` and type `ty`, formatted only there: the facts it names cost more to print than
    /// to judge.
    fn unproved_why(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        op: ProvedOp,
        args: &[Expr],
        ty: &Ty,
        u: Unproved,
    ) -> String {
        let sign = if op == ProvedOp::Add { '+' } else { '-' };
        let (x, y) = (show(&args[0]), show(&args[1]));
        match u {
            Unproved::SumBounds => format!(
                "what the facts bound `{HERE}` by (its operands' bounds, a variable in one replaced by its bound against `0`; an operation within its type's range on the widest target) does not keep it within `{ty}`"
            ),
            Unproved::SumTerm => format!("no fact bounds `{x} {sign} {y}` within `{ty}`"),
            Unproved::Sum { side, terms, step } => {
                let room = match side {
                    Side::Lower => "above the bottom of",
                    Side::Upper => "below the top of",
                };
                let terms: Vec<Term> = terms.into_iter().flatten().collect();
                let mut why = format!(
                    "no fact keeps `{x}` {room} the range of `{ty}`; {}",
                    ctx.facts_about(flow, &terms)
                );
                if let Some(s) = step {
                    let _ = write!(
                        why,
                        ", which keep `{x} {sign} 1` in range, not `{x} {sign} {s}`"
                    );
                }
                why
            }
            Unproved::Divisor => format!(
                "no fact makes {} nonzero",
                operand_name(&args[1], "the divisor")
            ),
            Unproved::MinByMinusOne => format!(
                "no fact rules out {} = `{ty}::MIN` divided by `-1`",
                operand_name(&args[0], "the dividend")
            ),
            Unproved::Amount(bits) => format!(
                "no fact bounds {} within `0..{bits}`",
                operand_name(&args[1], "the amount")
            ),
        }
    }

    /// R-OverflowFact clause 13 for `div_proved`, `rem_proved`, `shl_proved` and `shr_proved`:
    /// what is missing, if anything, or `None` when the right operand is not what the clause
    /// reads (a divisor no value of the fragment, an amount with no bounds). The left operand
    /// is read only by its bounds, and only for `MIN / -1`. `r` is the left operand's range,
    /// `ar` a shift amount's, which may be of another unsigned type (decision 9422); `lift` as
    /// `clause13` reads it.
    fn divisor_or_amount(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        op: ProvedOp,
        args: &[Expr],
        (r, ar): (IntRange, IntRange),
    ) -> Option<Option<Unproved>> {
        let zero = Affine::constant(0);
        match op {
            ProvedOp::Add | ProvedOp::Sub => unreachable!("`sum_in_range` bounds every value"),
            ProvedOp::Div | ProvedOp::Rem => {
                let b = self.affine_of(ctx, flow, &args[1])?;
                let f = self.facts_with_ranges(ctx, flow, &[b]);
                let nonzero = f.entails_ne(b, 0);
                let signed = r.require.0 < 0;
                let no_min = !signed || f.entails_ne(b, -1) || {
                    let xs = self
                        .operand_bounds(ctx, flow, &args[0], r)
                        .unwrap_or_default();
                    let values: Vec<Affine> = xs.iter().map(|x| x.value()).collect();
                    let f = self.facts_with_ranges(ctx, flow, &values);
                    let above = Affine::constant(r.require.0 + 1);
                    (xs.iter()).any(|x| matches!(*x, Bound::Ge(v) if f.entails(above, v, 0)))
                };
                Some(match (nonzero, no_min) {
                    (true, true) => None,
                    (false, _) => Some(Unproved::Divisor),
                    (true, false) => Some(Unproved::MinByMinusOne),
                })
            }
            ProvedOp::Shl | ProvedOp::Shr => {
                // The amount lies in `0..bits` of the left operand's type, as `shl[p]` traps
                // outside it; the bits a shift moves out of the value are no overflow. The
                // bound holds against the width every target gives the type (`IntRange::bits`).
                let ns = self.operand_bounds(ctx, flow, &args[1], ar)?;
                let values: Vec<Affine> = ns.iter().map(|x| x.value()).collect();
                let f = self.facts_with_ranges(ctx, flow, &values);
                let bits = r.bits;
                let top = Affine::constant(i128::from(bits) - 1);
                let ok = (ns.iter()).any(|x| matches!(*x, Bound::Ge(v) if f.entails(zero, v, 0)))
                    && (ns.iter()).any(|x| matches!(*x, Bound::Le(v) if f.entails(v, top, 0)));
                Some((!ok).then_some(Unproved::Amount(bits)))
            }
        }
    }

    fn report(&mut self, defects: Vec<(Rule, Span, String)>) {
        for (rule, span, msg) in defects {
            self.err(rule, span, msg);
        }
    }

    /// R-EnsureFact clause 7 at each op an effect declares itself with result facts: one whose
    /// clause returns its result (`tail`, `fallible`), its atoms' defects (clause 1).
    pub(in crate::check) fn check_op_ensures(&mut self) {
        let prog = self.idx.program();
        for e in &prog.effects {
            for o in e.own_ops().iter().filter(|o| !o.ensures.is_empty()) {
                if matches!(o.kind, Kind::Tail | Kind::Fallible) {
                    self.report(self.promise_defects(Declared::of_op(o)));
                    continue;
                }
                let msg = format!(
                    "`{}` is a `{}` op, which takes no `ensures`: only a `tail` or `fallible` clause returns the op's result while the perform's arguments are still terms (a suspending op's result is what a continuation is resumed with, perhaps from another clause); declare the fact on a function over the op",
                    o.name, o.kind
                );
                self.err(Rule::Type, o.ensures[0].fact.span, msg);
            }
        }
    }

    /// Each function's and `tail` or `fallible` op's well-formed result facts (clause 1),
    /// parsed once (`Index::promises`).
    fn parse_promises(&self) -> Promises {
        let prog = self.idx.program();
        let mut out = Promises::default();
        for f in prog.fns.iter().filter(|f| !f.ensures.is_empty()) {
            let formed = self.formed_atoms(Declared::of_fn(f));
            out.fns.insert(f.name.as_str().into(), formed);
        }
        for e in &prog.effects {
            let ops = (e.ops.iter())
                .filter(|o| !o.ensures.is_empty() && matches!(o.kind, Kind::Tail | Kind::Fallible))
                .map(|o| {
                    (
                        o.name.as_str().into(),
                        self.formed_atoms(Declared::of_op(o)),
                    )
                })
                .collect::<crate::fxhash::FxMap<_, _>>();
            if !ops.is_empty() {
                out.ops.insert(e.name.as_str().into(), ops);
            }
        }
        out
    }

    /// The positions of `d`'s well-formed atoms: none under a parameter named `result`.
    fn formed_atoms(&self, d: Declared) -> Box<[usize]> {
        if d.params.iter().any(|q| q.name == RESULT) {
            return Box::default();
        }
        (d.ensures.iter().enumerate())
            .filter(|(_, e)| self.ensure_defects(d, e).is_empty())
            .map(|(i, _)| i)
            .collect()
    }

    /// The positions of the result facts `key` declares that are well formed.
    fn formed(&self, key: PromiseKey<'_>) -> &[usize] {
        self.idx.promises(|| self.parse_promises()).formed(key)
    }

    /// Function `f`'s well-formed result facts.
    pub(super) fn fn_promise<'a>(&self, f: &Callee<'a>) -> Promise<'a, '_> {
        Promise {
            params: f.params,
            ensures: f.ensures,
            formed: self.formed(PromiseKey::Fn(f.name)),
        }
    }

    /// The well-formed result facts of op `op` of effect `effect`, `op` at its instance's types.
    pub(super) fn op_promise<'a>(&self, effect: &str, op: &'a OpDecl) -> Promise<'a, '_> {
        Promise {
            params: &op.params,
            ensures: &op.ensures,
            formed: self.formed(PromiseKey::Op(effect, &op.name)),
        }
    }

    /// R-EntryFact at entry: each fact `f` declares names integer parameters or fields read
    /// from one, and holds on every path into the body.
    pub(super) fn assume_entry_facts(&mut self, ctx: &mut Ctx, flow: &mut Flow, f: &Callee) {
        if !f.ensures.is_empty() {
            self.report(self.promise_defects(Declared::of_callee(f)));
        }
        let names: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        self.enter_ensures(ctx, flow, (&self.fn_promise(f), &names, f.body.id));
        for r in f.requires {
            let a = self.entry_term(ctx, f, &r.lhs, r.span);
            let b = self.entry_term(ctx, f, &r.rhs, r.span);
            if let (Some(a), Some(b)) = (a, b) {
                flow.facts.assume(fact_atom(r.op, a, b));
            }
        }
        // A fact its body needs of a parameter's entry value is a `requires` its author may
        // write, or add to the ones written (`Ctx::entry_requires`): the terms that keep that
        // value throughout, each integer parameter and integer field of one (through shared
        // borrows, three fields deep) that no assignment or `&mut` in the body reaches.
        if f.public || f.foreign.is_some() {
            return;
        }
        let recursive = self
            .checking
            .is_some_and(|me| self.unit_reach(me).recursive);
        let mut paths = Vec::new();
        for p in f.params {
            let Some(&Binding::Local(id)) = ctx.lookup(&p.name) else {
                continue;
            };
            let ty = ctx.locals[id].ty();
            if matches!(ty, Ty::Borrow(Mutability::Mut, ..))
                || walk::any_expr(f.body, |e| writes_root(e, &p.name))
            {
                continue;
            }
            self.int_paths(ty, &mut vec![p.name.clone()], &mut paths);
        }
        let terms = (paths.into_iter())
            .filter_map(|path| Some((self.local_path_term(ctx, &path).ok()?, path)))
            .collect();
        ctx.entry_terms = Some(Box::new(EntryTerms {
            function: f.name.to_string(),
            header: f.span,
            body: f.body.span,
            after: f.requires.last().map(|r| r.span),
            recursive,
            terms,
        }));
    }

    /// The paths from `here` to the integer fields of a value of `ty` (`here` itself when it
    /// is an integer), through borrows and struct fields, at most `ENTRY_FACT_DEPTH` deep.
    fn int_paths(&self, ty: &Ty, here: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
        let ty = strip_borrows(ty);
        if int_range(ty).is_some() {
            out.push(here.clone());
            return;
        }
        // A slice's or `Str`'s length is a term (`extend_path`).
        if matches!(ty, Ty::Slice(..) | Ty::Str) {
            here.push("len".into());
            out.push(here.clone());
            here.pop();
            return;
        }
        let Ty::Named(n, _, args) = ty else {
            return;
        };
        let Some(s) = (self.idx.struct_decl(n)).filter(|_| here.len() <= ENTRY_FACT_DEPTH) else {
            return;
        };
        let sub = subst_for(&s.tparams, args);
        for fd in &s.fields {
            here.push(fd.name.clone());
            self.int_paths(&fd.ty.subst_ty(&sub), here, out);
            here.pop();
        }
    }

    fn entry_term(&mut self, ctx: &Ctx, f: &Callee, t: &FactTerm, span: Span) -> Option<Affine> {
        fact_value(t, |path| {
            (self.entry_path(ctx, f, path, (span, "requires"))).map(Affine::term)
        })
    }

    /// The term parameter path `path` of `f`'s `clause` names in its body, else W-Name (not a
    /// parameter) or W-Type (not an integer path) at `span`.
    fn entry_path(
        &mut self,
        ctx: &Ctx,
        f: &Callee,
        path: &[String],
        (span, clause): (Span, &str),
    ) -> Option<Term> {
        let found = if f.params.iter().any(|p| p.name == path[0]) {
            self.local_path_term(ctx, path)
        } else {
            Err(NotTerm::Local)
        };
        match found {
            Ok(x) => Some(x),
            Err(e) => {
                let (rule, msg) = not_term_msg(e, f.name, path, clause);
                self.err(rule, span, msg);
                None
            }
        }
    }

    /// R-EnsureFact at a body's entry, of `f`'s atoms: each parameter term they name, bound
    /// in the body by the name `names` gives its parameter's position, gets a ghost term equal
    /// to its value here, which the returns are judged against (clause 2).
    pub(super) fn enter_ensures(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (f, names, body): (&Promise, &[&str], BlockId),
    ) {
        if f.is_empty() {
            return;
        }
        let mut entry: Vec<(Vec<String>, Affine)> = Vec::new();
        let mut atoms = Vec::new();
        for e in f.atoms() {
            // A subject's root names no parameter (clause 1), so only parameter paths are fixed.
            for path in [&e.fact.lhs.path, &e.fact.rhs.path] {
                match path.split_first() {
                    Some(_) if entry.iter().any(|(p, _)| p == path) => {}
                    Some((x, fields)) => {
                        let Some(i) = f.params.iter().position(|q| q.name == *x) else {
                            continue;
                        };
                        let mut local = vec![names.get(i).map_or(x.as_str(), |n| *n).to_string()];
                        local.extend(fields.iter().cloned());
                        if let Ok(t) = self.local_path_term(ctx, &local) {
                            entry.push((path.clone(), ctx.snapshot(flow, Affine::term(t))));
                        }
                    }
                    None => {}
                }
            }
            atoms.push(Ensure::clone(e));
        }
        ctx.ensures = Ensured {
            tails: vec![body],
            arms: Vec::new(),
            returns: Returns { atoms, entry },
        };
    }

    /// Every defect of `p`'s `ensures` (R-EnsureFact clause 1), each a rule, span and message:
    /// a parameter named `result`, then each atom's.
    pub(super) fn promise_defects(&self, p: Declared) -> Vec<(Rule, Span, String)> {
        if let Some(q) = p.params.iter().find(|q| q.name == RESULT) {
            let msg = format!(
                "parameter `{RESULT}` of `{}` hides the result its `ensures` names: rename it",
                p.name
            );
            return vec![(Rule::Name, q.span, msg)];
        }
        (p.ensures.iter())
            .flat_map(|e| self.ensure_defects(p, e))
            .collect()
    }

    /// The defects of atom `e` of `p` (R-EnsureFact clause 1): none for one naming its
    /// subject's root (`result`, or a guard's binder for the payload of its variant), with
    /// valid paths of it and of the parameters.
    fn ensure_defects(&self, p: Declared, e: &Ensure) -> Vec<(Rule, Span, String)> {
        let r = &e.fact;
        let (root, ty) = match self.ensure_root(p, e) {
            Ok(x) => x,
            Err(d) => return vec![d],
        };
        let paths = [&r.lhs.path, &r.rhs.path];
        if !paths.iter().any(|q| q.first().is_some_and(|x| x == root)) {
            let msg = format!(
                "`{}` in `ensures` does not name `{root}`: a fact over the parameters alone is a `requires`",
                crate::print::require_text(r)
            );
            return vec![(Rule::Type, r.span, msg)];
        }
        let mut out = Vec::new();
        for path in paths {
            let Some((x, fields)) = path.split_first() else {
                continue;
            };
            if x == root {
                if self.result_path_ty(&ty, fields).is_none() {
                    let what = path.join(".");
                    let msg = match &e.guard {
                        None => format!(
                            "`{what}` in `ensures` is not the integer result, an integer field path of it or the `len` of a view: `{}` returns `{}`{}",
                            p.name,
                            p.ret,
                            self.guard_hint(p.ret)
                        ),
                        Some(g) => format!(
                            "`{what}` in `ensures` is not the integer payload of `{}` or an integer field path of it: the payload has type `{ty}`",
                            g.variant
                        ),
                    };
                    out.push((Rule::Type, r.span, msg));
                }
            } else if x == RESULT {
                // Under a guard, `result` is the whole result, which no fact names.
                let msg = format!(
                    "`{RESULT}` in a guarded `ensures` fact is the whole result, `{}`: name the payload by the guard's binder, `{root}`",
                    p.ret
                );
                out.push((Rule::Type, r.span, msg));
            } else if let Err(d) = self.promised_path(p, x, fields) {
                let (rule, msg) = not_term_msg(d, p.name, path, "ensures");
                out.push((rule, r.span, msg));
            }
        }
        out
    }

    /// Whether parameter `root` of `p` followed by `fields` reads an integer, as its type
    /// declares it (R-EntryFact clause 1).
    fn promised_path(&self, p: Declared, root: &str, fields: &[String]) -> Result<(), NotTerm> {
        let q = (p.params.iter().find(|q| q.name == root)).ok_or(NotTerm::Local)?;
        let base = FieldPath {
            root: 0,
            path: Vec::new(),
            deref: false,
        };
        let steps = fields.iter().map(Step::field);
        let (_, ty) = (self.extend_path(base, Cow::Borrowed(&q.ty), steps)).ok_or(NotTerm::Path)?;
        match int_range(&ty) {
            Some(_) => Ok(()),
            None => Err(NotTerm::Int(ty.into_owned())),
        }
    }

    /// The root an `ensures` atom names its subject by, and the subject's type: `result` and
    /// `p`'s result, or a guard's binder and the one payload of the guard's variant
    /// (R-EnsureFact clause 1). A defect for a binder naming a parameter or `result`, or a
    /// variant of no such payload.
    fn ensure_root<'e>(
        &self,
        p: Declared<'e>,
        e: &'e Ensure,
    ) -> Result<(&'e str, Cow<'e, Ty>), (Rule, Span, String)> {
        let Some(g) = &e.guard else {
            return Ok((RESULT, Cow::Borrowed(p.ret)));
        };
        if g.binder == RESULT || p.params.iter().any(|q| q.name == g.binder) {
            let msg = format!(
                "`{0}`, which this `ensures` guard binds, already names {1}: bind it by another name",
                g.binder,
                if g.binder == RESULT {
                    "the whole result"
                } else {
                    "a parameter"
                }
            );
            return Err((Rule::Name, e.fact.span, msg));
        }
        match self.payload_ty(p.ret, &g.variant) {
            Some(ty) => Ok((&g.binder, Cow::Owned(ty))),
            None => {
                let msg = format!(
                    "`{}` in `ensures` is no variant of `{}` holding one payload: `{}` returns `{}`",
                    g.variant, p.ret, p.name, p.ret
                );
                Err((Rule::Type, e.fact.span, msg))
            }
        }
    }

    /// The one payload's type of variant `v` of enum type `ty`, its type arguments in place.
    pub(super) fn payload_ty(&self, ty: &Ty, v: &str) -> Option<Ty> {
        let Ty::Named(n, _, args) = ty else {
            return None;
        };
        let en = self.idx.enum_decl(n)?;
        let var = en.variants.iter().find(|x| x.name == v)?;
        let [(ft, _)] = &var.fields[..] else {
            return None;
        };
        Some(ft.subst_ty(&subst_for(&en.tparams, args)))
    }

    /// For a result `ret` of an enum type with an integer payload, how a guard names it.
    fn guard_hint(&self, ret: &Ty) -> String {
        let Ty::Named(n, _, _) = ret else {
            return String::new();
        };
        let found = (self
            .idx
            .enum_decl(n)
            .into_iter()
            .flat_map(|en| &en.variants))
        .find(|v| {
            self.payload_ty(ret, &v.name)
                .is_some_and(|t| int_range(&t).is_some())
        });
        match found {
            Some(v) => format!(
                "; a variant's payload is named under a guard, `{}(x) => x < …`",
                v.name
            ),
            None => String::new(),
        }
    }

    /// R-EnsureFact clause 3 for a parameter alone whose argument is no value of the fragment:
    /// a fresh ghost term for the value the callee receives, within the argument's bounds
    /// (R-OverflowFact clauses 17–19), as R-EntryFact clause 7 reads them; none without bounds.
    fn bounded_ghost(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        f: &Promise,
        path: &[String],
        args: &[Expr],
    ) -> Option<Affine> {
        let [root] = path else {
            return None;
        };
        let i = f.params.iter().position(|p| p.name == *root)?;
        let bounds = self.value_bounds(ctx, flow, args.get(i)?);
        if bounds.is_empty() {
            return None;
        }
        let g = Affine::term(Term::Ghost(ctx.ghosts.len()));
        ctx.ghosts.push(f.params[i].ty.clone());
        for b in bounds {
            flow.facts.assume(match b {
                Bound::Le(v) => Atom::Le(g, v),
                Bound::Ge(v) => Atom::Le(v, g),
            });
        }
        Some(g)
    }

    /// The type of the integer field path `fields` of a result of type `ret` (`ret` itself
    /// for none), through struct fields, a view's or `Str`'s `len` among them.
    fn result_path_ty(&self, ret: &Ty, fields: &[String]) -> Option<Ty> {
        let Some((first, rest)) = fields.split_first() else {
            return int_range(ret).is_some().then(|| ret.clone());
        };
        let sized = match ret {
            Ty::Borrow(_, t, _) => matches!(**t, Ty::Slice(..)),
            _ => *ret == Ty::Str,
        };
        if sized && rest.is_empty() && first == "len" {
            return Some(Ty::Fixed(IntTy::Usize));
        }
        let Ty::Named(n, _, args) = ret else {
            return None;
        };
        let s = self.idx.struct_decl(n)?;
        let fd = s.fields.iter().find(|fd| fd.name == *first)?;
        let ty = fd.ty.subst_ty(&subst_for(&s.tparams, args));
        self.result_path_ty(&ty, rest)
    }

    /// R-EnsureFact at a return of value `e` (the body's tail or a `return e`), at `span`: the
    /// declared atoms judged (`judge_ensures`).
    pub(super) fn check_ensures(&mut self, ctx: &mut Ctx, flow: &Flow, e: &Expr, span: Span) {
        if flow.dead {
            return;
        }
        // Moved out while the rest of `ctx` judges the return, then back.
        let Returns { atoms, entry } = std::mem::take(&mut ctx.ensures.returns);
        self.judge_ensures(ctx, flow, (e, span), (&atoms, &entry));
        ctx.ensures.returns = Returns { atoms, entry };
    }

    /// R-EnsureFact clause 2 at a return of `e` at `span`: the facts here entail each declared
    /// atom of `atoms`, `result` replaced by `e` (its value of the fragment, else its bounds, as
    /// an argument's at a call) or a guard's binder by the payload `e` holds
    /// (`returned_payload`), and each parameter term by its value at entry, `entry`.
    fn judge_ensures(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (e, span): (&Expr, Span),
        (atoms, entry): (&[Ensure], &[(Vec<String>, Affine)]),
    ) {
        let who = if ctx.clause.is_some() {
            "its op"
        } else {
            "the function"
        };
        for en in atoms {
            let r = &en.fact;
            let (root, value, given) = match &en.guard {
                None => (RESULT, Returned::Value(e), &[][..]),
                Some(g) => match self.returned_payload(ctx, flow, e, &g.variant) {
                    PayloadOwed::Nothing => continue,
                    PayloadOwed::Value(p) => (g.binder.as_str(), Returned::Value(p), &[][..]),
                    PayloadOwed::Ghosts(p) => {
                        (g.binder.as_str(), Returned::Ghosts(&p.ghosts), &p.atoms[..])
                    }
                    PayloadOwed::Unread => {
                        let msg = format!(
                            "`{HERE}` returns where {who} ensures `{}`, and {} is neither a `{}(…)` nor a call whose `ensures` names that payload, so no fact reads its payload; return `{}(v)` of a value the facts bound, or `match` the value and return each arm",
                            crate::print::ensure_text(en),
                            operand_name(e, "the returned value"),
                            g.variant,
                            g.variant
                        );
                        self.err(Rule::EnsureFact, span, msg);
                        continue;
                    }
                },
            };
            let small = match r.op {
                FactOp::Lt | FactOp::Le => Some(true),
                FactOp::Gt | FactOp::Ge => Some(false),
                FactOp::Eq | FactOp::Ne => None,
            };
            let (mut ls, mut rs) = (Vec::new(), Vec::new());
            let at = (root, value, entry);
            self.returned_side(ctx, flow, &r.lhs, at, (small, &mut ls));
            self.returned_side(ctx, flow, &r.rhs, at, (small.map(|s| !s), &mut rs));
            let atoms: Vec<Atom> = (ls.iter())
                .flat_map(|&a| rs.iter().map(move |&b| fact_atom(r.op, a, b)))
                .collect();
            let extra: Vec<Affine> = atoms.iter().flat_map(Atom::affines).collect();
            let mut facts = self.facts_with_ranges(ctx, flow, &extra);
            for &a in given {
                facts.assume(a);
            }
            if atoms.iter().any(|&a| facts.entails_atom(a)) {
                continue;
            }
            let terms: Vec<Term> = (atoms.iter().flat_map(Atom::affines))
                .filter_map(|x| x.term)
                .filter(|t| !matches!(t, Term::Ghost(_)))
                .collect();
            let why = if atoms.is_empty() {
                format!(
                    "{} is no value facts name and has no bound they give",
                    match value {
                        Returned::Value(v) => operand_name(v, "the returned value"),
                        Returned::Ghosts(_) => "the returned payload".to_string(),
                    }
                )
            } else {
                format!("no fact here proves it; {}", ctx.facts_about(flow, &terms))
            };
            let fact = crate::print::ensure_text(en);
            // A local view's length is a term of no fact unless it was sliced by one.
            let view = (terms.iter()).any(|&t| match t {
                Term::Field(i) => ctx.fields.borrow().path(i).path.last() == Some(&Step::Len),
                _ => false,
            });
            let how = match view {
                true => {
                    "compute the count first and slice by it (`let n = if b.len() < max { b.len() } else { max }; … &b[..n] …; n`), since a view picked by an `if` has a length no fact names"
                }
                false => "establish it with a dominating `if`, or return a value it bounds",
            };
            let msg = format!("`{HERE}` returns where {who} ensures `{fact}`, and {why}; {how}");
            self.err(Rule::EnsureFact, span, msg);
        }
    }

    /// What a return of `e` owes a fact guarded by variant `variant` (R-EnsureFact clause 5):
    /// nothing for a construction of another variant, the fact of the payload a construction
    /// of `variant` holds, the fact over the ghosts of a call (or of a local bound to one)
    /// whose payload facts its callee declares, and else a payload nothing reads.
    fn returned_payload<'e, 'c>(
        &self,
        ctx: &'c Ctx,
        flow: &Flow,
        e: &'e Expr,
        variant: &str,
    ) -> PayloadOwed<'e, 'c> {
        if let ExprKind::Call { callee, args, .. } = &e.kind
            && self.idx.variant(callee).is_some()
        {
            return match (callee == variant, &args[..]) {
                (false, _) => PayloadOwed::Nothing,
                (true, [p]) => PayloadOwed::Value(p),
                (true, _) => PayloadOwed::Unread,
            };
        }
        // A unit variant written bare (`Miss`, no `()`) holds no payload, so it is never the
        // guard's one-payload variant.
        if let ExprKind::Var(x) = &e.kind
            && ctx.lookup(x).is_none()
            && self.idx.variant(x).is_some()
        {
            return PayloadOwed::Nothing;
        }
        match self.subject_of(ctx, flow, e, Some(variant)) {
            Some(p) => PayloadOwed::Ghosts(p),
            None => PayloadOwed::Unread,
        }
    }

    /// Term `t` of an `ensures` atom at a return: a parameter term's value at entry, or the
    /// subject `root` names (and fields of it): read from the returned value (through a
    /// struct literal's fields, where evaluating the literal's fields writes nothing, as
    /// R-Invariant clause 2 reads a literal) as an argument is read at a call (`call_bounds`),
    /// or a parameter term's ghost of `entry`; each pushed onto `out`.
    fn returned_side(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        t: &FactTerm,
        (root, value, entry): (&str, Returned<'_>, &[(Vec<String>, Affine)]),
        (upper, out): (Option<bool>, &mut Vec<Affine>),
    ) {
        match (t.path.split_first(), value) {
            (Some((x, fields)), Returned::Ghosts(gs)) if x == root => {
                let g = gs.iter().find(|(p, _)| p == fields).map(|&(_, g)| g);
                out.extend(fact_value(t, |_| g.map(Affine::term)));
            }
            (Some((x, fields)), Returned::Value(e)) if x == root => {
                // A field's term is read after every field is evaluated: it is the field's value
                // only when evaluating the fields writes nothing (`inert`).
                let (mut e, mut fields, mut inert) = (e, fields, true);
                while let (ExprKind::StructLit(_, _, fs), Some((f, rest))) =
                    (&e.kind, fields.split_first())
                    && let Some(v) = fs.iter().find(|x| x.name == *f)
                {
                    inert &= fs.iter().all(|x| self.inert(ctx, &x.value));
                    (e, fields) = (&v.value, rest);
                }
                // A returned call's result path its own result facts name is their ghost
                // (`f0(x)` returned where both declare `result.hi < 8`).
                if let Some(g) = ctx.result_ghost(e.id, fields) {
                    out.extend(fact_value(t, |_| Some(Affine::term(g))));
                    return;
                }
                // The term as the returned expression's own fields name it.
                let t = match fields.len() + 1 == t.path.len() {
                    true => Cow::Borrowed(t),
                    false => {
                        let mut path = vec![root.to_string()];
                        path.extend(fields.iter().cloned());
                        Cow::Owned(FactTerm { path, ..t.clone() })
                    }
                };
                let at = (std::slice::from_ref(e), usize::from(!inert));
                self.call_bounds(ctx, flow, &[root], &t, at, (upper, out));
            }
            _ => {
                let v = fact_value(t, |path| {
                    (entry.iter().find(|(p, _)| p == path)).map(|&(_, a)| a)
                });
                out.extend(v);
            }
        }
    }

    /// R-EnsureFact clause 3, before the call of `f` (or perform of op `f`) runs and after its
    /// arguments: each atom it declares, its parameter terms replaced by ghost terms equal to
    /// the terms the arguments name here, their values at the callee's entry. Of an argument
    /// evaluated before one that may write (`settled_from`), only a constant, an array's length
    /// and a view's as it was passed (`lens`, `passed_len`) are the callee's; an atom naming
    /// another term of it, or one no argument names (`call_term`), is dropped.
    pub(super) fn ensured_at_call<'f>(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        f: &Promise<'f, '_>,
        (args, lens): (&[Expr], &[Option<Affine>]),
    ) -> Vec<CallAtom<'f>> {
        if f.is_empty() || args.len() != f.params.len() {
            return Vec::new();
        }
        let from = self.settled_from(ctx, args);
        let params: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let mut snaps: Vec<(Term, Affine)> = Vec::new();
        let mut out = Vec::new();
        for e in f.atoms() {
            let r = &e.fact;
            let root = subject_root(e);
            let mut side = |t: &FactTerm| -> Option<EnsureSide> {
                let k = t.constant()?;
                match t.path.split_first() {
                    None => Some(EnsureSide::Value(Affine::constant(k))),
                    Some((x, fields)) if x == root => Some(EnsureSide::Subject(fields.to_vec(), k)),
                    Some((x, fields)) => {
                        let bare = FactTerm {
                            path: t.path.clone(),
                            offset: 0,
                            consts: Vec::new(),
                        };
                        let i = params.iter().position(|p| p == x)?;
                        let a = match self.call_term(ctx, flow, &params, &bare, args, from) {
                            Some(a) => a,
                            None if i >= from => self.bounded_ghost(ctx, flow, f, &t.path, args)?,
                            None if fields == ["len"] => lens.get(i).copied().flatten()?,
                            None => return None,
                        };
                        let snap = match a.term {
                            Some(x) => match snaps.iter().find(|(y, _)| *y == x) {
                                Some(&(_, s)) => s,
                                None => {
                                    let s = ctx.snapshot(flow, Affine::term(x));
                                    snaps.push((x, s));
                                    s
                                }
                            },
                            None => Affine::constant(0),
                        };
                        Some(EnsureSide::Value(snap.plus(a.offset + k)))
                    }
                }
            };
            if let (Some(a), Some(b)) = (side(&r.lhs), side(&r.rhs)) {
                let variant = e.guard.as_ref().map(|g| g.variant.as_str());
                out.push(CallAtom {
                    variant,
                    op: r.op,
                    sides: [a, b],
                });
            }
        }
        out
    }

    /// R-EnsureFact clause 3, after the call `site` of a function declaring result facts,
    /// returning `ret`, has run: per subject (the result, or the payload of one variant) a
    /// fresh ghost term for each path of it the atoms name, and its atoms of `ensured`
    /// (`ensured_at_call`) over them. The result's are assumed here, where the call binds it;
    /// a payload's only where a `match` arm binds it (`bind_payload`, clause 5).
    pub(super) fn assume_ensured(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (site, ret): (ExprId, &Ty),
        ensured: Vec<CallAtom<'_>>,
    ) {
        let mut subjects: Vec<Subject> = Vec::new();
        for CallAtom { variant, op, sides } in ensured {
            let ty = match variant {
                None => Cow::Borrowed(ret),
                Some(v) => match self.payload_ty(ret, v) {
                    Some(t) => Cow::Owned(t),
                    None => continue,
                },
            };
            let k = match subjects
                .iter()
                .position(|s| s.variant.as_deref() == variant)
            {
                Some(k) => k,
                None => {
                    subjects.push(Subject {
                        variant: variant.map(str::to_string),
                        ghosts: Vec::new(),
                        atoms: Vec::new(),
                    });
                    subjects.len() - 1
                }
            };
            let s = &mut subjects[k];
            if let Some(a) = self.ensured_atom(ctx, (&ty, &mut s.ghosts), op, sides) {
                s.atoms.push(a);
            }
        }
        for s in subjects.iter().filter(|s| s.variant.is_none()) {
            for &a in &s.atoms {
                flow.facts.assume(a);
            }
        }
        if subjects.is_empty() {
            ctx.subjects.remove(&site);
        } else {
            ctx.subjects.insert(site, subjects.into());
        }
    }

    /// One atom of `ensured_at_call` with its subject's paths (of a value of type `ty`) as
    /// ghost terms, each fresh at its first use and pushed to `ghosts`.
    fn ensured_atom(
        &self,
        ctx: &mut Ctx,
        (ty, ghosts): (&Ty, &mut Vec<(Vec<String>, Term)>),
        op: FactOp,
        [a, b]: [EnsureSide; 2],
    ) -> Option<Atom> {
        let mut side = |s: EnsureSide| -> Option<Affine> {
            let (fields, k) = match s {
                EnsureSide::Value(a) => return Some(a),
                EnsureSide::Subject(fields, k) => (fields, k),
            };
            if let Some((_, g)) = ghosts.iter().find(|(p, _)| *p == fields) {
                return Some(Affine::term(*g).plus(k));
            }
            let ty = self.result_path_ty(ty, &fields)?;
            let g = Term::Ghost(ctx.ghosts.len());
            ctx.ghosts.push(ty);
            ghosts.push((fields, g));
            Some(Affine::term(g).plus(k))
        };
        let (a, b) = (side(a), side(b));
        Some(fact_atom(op, a?, b?))
    }

    /// R-EnsureFact clause 5 at a by-value `match` arm of variant `variant` whose one payload
    /// binder is local `id`: the payload's atoms (`subject_of`), assumed, with the binder and
    /// its fields equal to their ghost terms. The ghosts, for the `match`'s value when the arm
    /// returns its binder (the surface's `?`).
    pub(super) fn bind_payload(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        scrutinee: &Expr,
        (variant, id): (&str, usize),
    ) -> Option<Vec<(Vec<String>, Term)>> {
        let p = self.subject_of(ctx, flow, scrutinee, Some(variant))?;
        for &a in &p.atoms {
            flow.facts.assume(a);
        }
        if let Some(g) = p.ghost(&[]) {
            ctx.bind_fact(flow, id, Some(Affine::term(g)));
        }
        self.tie_subject(ctx, flow, id, None, &p.ghosts);
        Some(p.ghosts.clone())
    }

    /// R-EnsureFact clause 4 at `with` `site` of handler `handler` and body `body`: where every
    /// op of its effect is `tail`, no clause value, `abort` or `raise` clause reaches the `with`,
    /// whose value is its body's tail, so it carries the subjects of that tail (a call, a `?`
    /// `match` or such a `with`, through block tails); else none. The atoms name ghosts alone,
    /// which nothing run since writes.
    pub(super) fn with_subjects(&self, ctx: &mut Ctx, site: ExprId, handler: &str, body: &Block) {
        let tail_only = (self.idx.handler(handler))
            .and_then(|h| self.idx.effect_decl(&h.effect))
            .is_some_and(|e| e.ops.iter().all(|o| o.kind == Kind::Tail));
        let mut tail = body.tail.as_deref();
        while let Some(ExprKind::Block(b)) = tail.map(|t| &t.kind) {
            tail = b.tail.as_deref();
        }
        let carried = (tail.filter(|_| tail_only)).and_then(|t| ctx.subjects.get(&t.id).cloned());
        match carried {
            Some(ss) => ctx.subjects.insert(site, ss),
            None => ctx.subjects.remove(&site),
        };
    }

    /// The subject of variant `variant` (`None`: the result) a value `e` carries (R-EnsureFact
    /// clauses 4, 5): that of `e`'s own call, or, for a local a `let` bound to such a call, that
    /// of that call while each of its terms in the local still equals its ghost, so nothing
    /// has written it since.
    pub(super) fn subject_of<'c>(
        &self,
        ctx: &'c Ctx,
        flow: &Flow,
        e: &Expr,
        variant: Option<&str>,
    ) -> Option<&'c Subject> {
        let find = |ss: &'c Rc<[Subject]>| ss.iter().find(|s| s.variant.as_deref() == variant);
        if let Some(ss) = ctx.subjects.get(&e.id) {
            return find(ss);
        }
        let id = ctx.var_local(e)?;
        let s = find(ctx.subject_lets.get(&id)?)?;
        let tied = |(fields, g): &(Vec<String>, Term)| {
            self.subject_term(ctx, flow, id, variant, fields)
                .is_some_and(|t| {
                    (flow.facts).entails_atom(Atom::Eq(Affine::term(t), Affine::term(*g)))
                })
        };
        s.ghosts.iter().all(tied).then_some(s)
    }

    /// The term reading field path `fields` of local `id` (`variant` `None`) or of the
    /// payload of `variant` it holds, which every write to the local forgets (R-OverflowFact
    /// clauses 7–12).
    fn subject_term(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        variant: Option<&str>,
        fields: &[String],
    ) -> Option<Term> {
        let (mut p, ty) = ctx.local_path(id);
        let ty = match variant {
            None => ty,
            Some(v) => {
                p.path.push(Step::Payload(v.into(), 0));
                Cow::Owned(self.payload_ty(&ty, v)?)
            }
        };
        let (p, ty) = self.extend_path(p, ty, fields.iter().map(Step::field))?;
        ctx.path_term(flow, p, ty)
    }

    /// Each of `ghosts` equal to the term its path reads in local `id`, or in the payload of
    /// `variant` it holds; a whole value's ghost is the local's own fact, bound where the
    /// local is (`bind_fact`).
    fn tie_subject(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        id: usize,
        variant: Option<&str>,
        ghosts: &[(Vec<String>, Term)],
    ) {
        for (fields, g) in ghosts {
            if variant.is_none() && fields.is_empty() {
                continue;
            }
            if let Some(t) = self.subject_term(ctx, flow, id, variant, fields) {
                flow.facts
                    .assume(Atom::Eq(Affine::term(t), Affine::term(*g)));
            }
        }
    }

    /// After local `id` is bound to `init`: what each field of a struct literal was given, of a
    /// local that surface lowering names, which nothing writes or borrows (`Ctx::only_part`).
    pub(super) fn tie_parts(&self, ctx: &mut Ctx, id: usize, init: &Expr) {
        let parts = match &init.kind {
            ExprKind::StructLit(_, _, fields) if ctx.locals[id].name.starts_with(LOWERED) => {
                (fields.first()).and_then(|f| ctx.literals.get(&f.value.id).cloned())
            }
            _ => None,
        };
        match parts {
            Some(p) => ctx.literal_lets.insert(id, p),
            None => ctx.literal_lets.remove(&id),
        };
    }

    /// After local `id` is bound to `init`, a call whose callee declares result facts: each
    /// term of `id` a subject's atoms name equals its ghost, so a later read or `match` of
    /// `id` finds them while nothing has written it (`subject_of`).
    pub(super) fn tie_subjects(&self, ctx: &mut Ctx, flow: &mut Flow, id: usize, init: &Expr) {
        let Some(ss) = ctx.subjects.get(&init.id).cloned() else {
            ctx.subject_lets.remove(&id);
            return;
        };
        for s in ss.iter() {
            self.tie_subject(ctx, flow, id, s.variant.as_deref(), &s.ghosts);
        }
        ctx.subject_lets.insert(id, ss);
    }

    /// Term `t` read in this code unit: a local and integer fields from it, or a constant.
    pub(super) fn local_term(&self, ctx: &Ctx, t: &FactTerm) -> Option<Affine> {
        fact_value(t, |path| {
            self.local_path_term(ctx, path).ok().map(Affine::term)
        })
    }

    /// The term `path`, a local and struct fields read from it, names in this code unit.
    fn local_path_term(&self, ctx: &Ctx, path: &[String]) -> Result<Term, NotTerm> {
        let (root, fields) = path.split_first().ok_or(NotTerm::Local)?;
        let Some(&Binding::Local(id)) = ctx.lookup(root) else {
            return Err(NotTerm::Local);
        };
        let (base, ty) = ctx.local_path(id);
        let steps = fields.iter().map(Step::field);
        let (p, ty) = self.extend_path(base, ty, steps).ok_or(NotTerm::Path)?;
        if int_range(&ty).is_none() {
            return Err(NotTerm::Int(ty.into_owned()));
        }
        Ok(if p.path.is_empty() {
            Term::Local(id)
        } else {
            ctx.fields.borrow_mut().intern(p, ty)
        })
    }

    /// R-EntryFact at a call of `f` with `args`, before the call runs: each fact `f` declares,
    /// its parameters replaced by the arguments, is entailed here. `flow` holds the facts
    /// where argument `from` begins, the first evaluated after every argument whose evaluation
    /// may write (`settled_from`): an argument from `from` on, or a constant anywhere, stands
    /// for a term (`call_term`), its value the one the callee receives; one that is no value of
    /// the fragment stands for its bounds (`call_bounds`), and one of them must entail it.
    pub(super) fn check_entry_facts(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (name, params, requires): (&str, &[&str], &[Require]),
        (args, from): (&[Expr], usize),
        span: Span,
    ) {
        if requires.is_empty() || args.len() != params.len() {
            return;
        }
        let (atoms, facts) = self.entry_atoms(ctx, flow, (params, requires), (args, from));
        for (r, atoms, exact) in atoms {
            let mut declare = None;
            // The side that is no term, and the argument it reads.
            let arg = || {
                [&r.lhs, &r.rhs]
                    .into_iter()
                    .find(|t| self.call_term(ctx, flow, params, t, args, from).is_none())
                    .and_then(|t| t.path.first())
                    .and_then(|root| params.iter().position(|p| p == root))
                    .and_then(|i| Some((i, args.get(i)?)))
            };
            let mut rewrite = None;
            let why = match atoms.first() {
                None => match arg() {
                    Some((i, _)) if i < from => {
                        "evaluating the arguments may change what it names".to_string()
                    }
                    Some((i, e)) => {
                        let call = (params, r);
                        // A wrapping operand's trapping form where the facts keep it in range
                        // and it proves what is asked; else a `let` naming a test of it as
                        // written that does; else that trapping form, in range; else the bind.
                        let unwrap = self.unwrap_entry(ctx, flow, call, (args, from), i);
                        let all = (params, requires);
                        let bind = || self.tested_bind(ctx, flow, all, (args, from), i);
                        rewrite = match unwrap {
                            Some(Rewrite::Unwrap { fixes: true, .. }) => unwrap,
                            Some(Rewrite::Unwrap { in_range: true, .. }) => match bind() {
                                fixing @ Some(Rewrite::Bind { fixes: true, .. }) => fixing,
                                _ => unwrap,
                            },
                            _ => bind().or(unwrap),
                        };
                        match rewrite {
                            Some(Rewrite::Unwrap { .. }) => {
                                "an argument may wrap (`+%`, `-%`), and no fact follows a value that may".to_string()
                            }
                            Some(_) => "an argument is no value facts name".to_string(),
                            None => {
                                let promise = fact_naming(r, params, args, (i, "result"))
                                    .zip(fact_naming(r, params, args, (i, LOCAL_MARK)));
                                let (why, name) = self.not_term_why(ctx, flow, e, promise);
                                rewrite = name;
                                why
                            }
                        }
                    }
                    None => "a term it names is not a value facts name".to_string(),
                },
                Some(_) if atoms.iter().any(|&a| facts.entails_atom(a)) => continue,
                Some(&a) if exact => {
                    let terms: Vec<Term> = a.affines().into_iter().filter_map(|x| x.term).collect();
                    let known = ctx.facts_about(flow, &terms);
                    declare = ctx.entry_requires(&facts, a);
                    format!("no fact here proves it; {known}")
                }
                Some(_) => {
                    let arg = arg();
                    rewrite = arg.and_then(|(i, _)| {
                        self.tested_bind(ctx, flow, (params, requires), (args, from), i)
                    });
                    let shown =
                        arg.map_or_else(|| OPERAND.to_string(), |(_, e)| operand_name(e, OPERAND));
                    let terms: Vec<Term> = (atoms.iter().flat_map(Atom::affines))
                        .filter_map(|x| x.term)
                        .collect();
                    let known = if terms.is_empty() {
                        "they are constants that do not".to_string()
                    } else {
                        ctx.facts_about(flow, &terms)
                    };
                    format!(
                        "{shown} is no value facts name, and no bound the facts give it from its operands (R-OverflowFact clauses 17–19) proves it; {known}"
                    )
                }
            };
            let fact = crate::print::require_text(r);
            let here = fact_at_call(r, params, args).filter(|f| *f != fact);
            let needs = match here {
                Some(h) => format!("`{HERE}` needs `{h}`: `{name}` requires `{fact}` at entry"),
                None => format!("`{HERE}` calls `{name}`, which requires `{fact}` at entry"),
            };
            match (rewrite, declare) {
                (Some(rewrite), _) => {
                    self.err_rewrite(Rule::EntryFact, span, format!("{needs}, and {why}"), rewrite)
                }
                (None, Some(d)) => {
                    let msg = format!(
                        "{needs}, and {why}; establish it with a dominating `if`, write `requires {}` on `{}` so its callers establish it, or call a checked form",
                        d.text,
                        user_label(&d.function)
                    );
                    self.err_declare_fact(Rule::EntryFact, span, msg, d);
                }
                (None, None) => self.err(
                    Rule::EntryFact,
                    span,
                    format!(
                        "{needs}, and {why}; establish it with a dominating `if`, or call a checked form"
                    ),
                ),
            }
        }
    }

    /// Each fact of `requires` at a call (`check_entry_facts`), its parameters `params`
    /// replaced by the arguments: the atoms any one of which entails it, and whether both its
    /// sides stand for one value exactly; and the facts that judge them.
    fn entry_atoms<'r>(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (params, requires): (&[&str], &'r [Require]),
        call: (&[Expr], usize),
    ) -> (EntryAtoms<'r>, Facts) {
        let atoms: EntryAtoms = (requires.iter())
            .map(|r| {
                let small = match r.op {
                    FactOp::Lt | FactOp::Le => Some(true),
                    FactOp::Gt | FactOp::Ge => Some(false),
                    FactOp::Eq | FactOp::Ne => None,
                };
                let (mut ls, mut rs) = (Vec::new(), Vec::new());
                let l = self.call_bounds(ctx, flow, params, &r.lhs, call, (small, &mut ls));
                let r_exact = self.call_bounds(
                    ctx,
                    flow,
                    params,
                    &r.rhs,
                    call,
                    (small.map(|s| !s), &mut rs),
                );
                let atoms = (ls.iter())
                    .flat_map(|&a| rs.iter().map(move |&b| fact_atom(r.op, a, b)))
                    .collect();
                (r, atoms, l && r_exact)
            })
            .collect();
        let extra: Vec<Affine> = (atoms.iter())
            .flat_map(|(_, a, _)| a.iter().flat_map(Atom::affines))
            .collect();
        let facts = self.facts_with_ranges(ctx, flow, &extra);
        (atoms, facts)
    }

    /// R-EntryFact at built-in site `s`, whose proved form's entry facts `site` names: written
    /// without `Panic`, each call of the proved form entails them (`check_entry_facts`); a `[p]`
    /// form traps instead, and the same judgement, asked once here, reporting nothing, is
    /// recorded for native lowering
    /// (`Literals::entailed`).
    pub(super) fn builtin_entry_facts(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        s: &BuiltinSite,
        site: (&str, &[&str], &[Require]),
        call: (&[Expr], usize),
    ) {
        if s.caps.is_empty() {
            self.check_entry_facts(ctx, flow, site, call, s.span);
            return;
        }
        let (_, params, requires) = site;
        let Some(id) = s.id.filter(|_| call.0.len() == params.len()) else {
            return;
        };
        let (atoms, facts) = self.entry_atoms(ctx, flow, (params, requires), call);
        let ok = (atoms.iter()).all(|(_, a, _)| a.iter().any(|&a| facts.entails_atom(a)));
        self.literals.note_entailed(id, ok);
    }

    /// Term `t` of a callee's entry fact at a call, as the values it may stand for, pushed onto
    /// `out`, and whether it stands for one exactly: its `call_term`; else, for a parameter
    /// alone whose argument, from `from` on, is no value of the fragment, that argument's bounds
    /// (`value_bounds`) on the side `upper` the atom compares it from, an upper one where the
    /// atom needs it small and a lower one where large (`None`, for `==` and `!=`: no bound
    /// serves); and for the `len` of an argument that is a reflected name or its bytes, which
    /// no evaluation changes, `1` where the atom needs it large (W-FieldLoop clause 1).
    fn call_bounds(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        params: &[&str],
        t: &FactTerm,
        (args, from): (&[Expr], usize),
        (upper, out): (Option<bool>, &mut Vec<Affine>),
    ) -> bool {
        if let Some(a) = self.call_term(ctx, flow, params, t, args, from) {
            out.push(a);
            return true;
        }
        let arg = match t.path.as_slice() {
            [root] => (params.iter().position(|p| p == root))
                .filter(|&i| i >= from)
                .and_then(|i| args.get(i)),
            [root, len] if len == "len" && upper == Some(false) => {
                let named = (params.iter().position(|p| p == root))
                    .and_then(|i| args.get(i))
                    .is_some_and(reflected_name);
                if named {
                    out.extend(fact_value(t, |_| Some(Affine::constant(1))));
                }
                return false;
            }
            _ => None,
        };
        let (Some(arg), Some(upper)) = (arg, upper) else {
            return false;
        };
        out.extend(
            (self.value_bounds(ctx, flow, arg).into_iter()).filter_map(|b| match (b, upper) {
                (Bound::Le(v), true) | (Bound::Ge(v), false) => fact_value(t, |_| Some(v)),
                _ => None,
            }),
        );
        false
    }

    /// Why operand `e` is no value of the fact fragment here, for a diagnostic; `promise`, the
    /// entry fact asked of it with `e` as `result`, what a callee whose result it is would have
    /// to promise, and with `e` as `i`, the test of a local bound to it.
    fn not_term_why(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        e: &Expr,
        promise: Option<(String, String)>,
    ) -> (String, Option<Rewrite>) {
        let place = match &e.kind {
            ExprKind::Borrow(_, p) => &**p,
            _ => e,
        };
        let unsettled = self
            .field_path(ctx, place)
            .is_some_and(|(p, _)| !p.deref && flow.facts.is_unstable(Term::Local(p.root)));
        let shown = user_place(e).unwrap_or_else(|| show(e));
        let why = if unsettled {
            format!(
                "no fact names `{shown}` from here on: an `&mut` borrow of it was taken that something may still write through (a function or `with` it was handed may keep it), or a closure or `par` body that writes it was made"
            )
        } else if let ExprKind::Deref(b, _) = &place.kind
            && let ExprKind::Var(x) = &b.kind
        {
            behind_borrow(&user_label(x))
        } else if user_place(e).is_some() {
            format!(
                "no fact names `{shown}` (facts name integer literals, integer locals and fields, unchanged by evaluating the arguments)"
            )
        } else if let ExprKind::Call { callee, .. } = &place.kind
            && Builtin::from_name(callee).is_none_or(|b| b.arith().is_none())
        {
            let what = match (Builtin::from_name(callee), &promise) {
                (Some(_), _) => format!(
                    "an argument is the value of built-in `{callee}`, which no fact names (an element read, `v[i]`, is one)"
                ),
                (None, Some((p, _))) => format!(
                    "an argument is the result of `{callee}`, whose `ensures` promises nothing of it, so nothing here gives `{p}`"
                ),
                (None, None) => format!(
                    "an argument is the result of `{callee}`, whose `ensures` promises nothing of it"
                ),
            };
            // The test is named where the file's text is read, by a name it never spells.
            let test = promise.map(|(_, t)| t);
            return (what, Some(Rewrite::Name { at: e.span, test }));
        } else {
            "an argument is not a value facts name: they name integer literals, integer locals and fields, and a call's result only where its callee's `ensures` names it (a `Bool` a function returns establishes no fact either); bind it with `let` and test that local, or declare the bound the callee's result keeps with `ensures`".to_string()
        };
        (why, None)
    }

    /// Term `t` of `f`'s entry facts at a call, its root parameter replaced by its argument:
    /// the argument's own value, or a field read through the place it is or borrows. An
    /// argument stands for its term from `from` on, where nothing evaluated after it writes
    /// (`settled_from`), and a constant anywhere.
    fn call_term(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        params: &[&str],
        t: &FactTerm,
        args: &[Expr],
        from: usize,
    ) -> Option<Affine> {
        fact_value(t, |path| {
            let (root, fields) = path.split_first()?;
            let i = params.iter().position(|p| p == root)?;
            let arg = args.get(i).filter(|a| i >= from || constant_operand(a))?;
            if fields.is_empty() {
                return self.affine_of(ctx, flow, arg);
            }
            if fields == ["len"] {
                return self.len_term(ctx, flow, arg);
            }
            let place = match &arg.kind {
                ExprKind::Borrow(_, place) => place,
                _ => arg,
            };
            let (p, ty) = self.field_path(ctx, place)?;
            let (p, ty) = self.extend_path(p, ty, fields.iter().map(Step::field))?;
            ctx.path_term(flow, p, ty).map(Affine::term)
        })
    }

    /// The length of the view that argument `e`, of type `ty`, just evaluated, is: the value's
    /// own, whatever a later argument does to the place it was read from (R-EnsureFact clause 3).
    pub(super) fn passed_len(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        ty: &Ty,
    ) -> Option<Affine> {
        let view = matches!(ty, Ty::Borrow(_, t, _) if matches!(**t, Ty::Slice(_)));
        let len = view.then(|| self.len_term(ctx, flow, e)).flatten()?;
        Some(ctx.snapshot(flow, len))
    }

    /// The length `e` has, or the one of what it borrows (`&v`, `v`): a `Str` literal's or
    /// `const`'s, a byte string's or a byte view `const`'s, an `Array[n] T`'s is the constant,
    /// wherever the place is (through a box or a borrow too), and so is an array view's
    /// (`view_len`); `str_bytes(s)`'s is `s`'s, a `len` field (a `Buf`'s, a slice's or a
    /// `Str`'s) its term.
    pub(super) fn len_term(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<Affine> {
        if let Some(g) = ctx.result_term(e, Some("len")) {
            return Some(Affine::term(g));
        }
        let place = match &e.kind {
            ExprKind::Str(s) => return Some(Affine::constant(s.len() as i128)),
            ExprKind::ByteStr(b) => return Some(Affine::constant(b.len() as i128)),
            ExprKind::Const(_, Some(v)) => {
                return match &v.value {
                    Frozen::Str(s) => Some(Affine::constant(s.len() as i128)),
                    Frozen::View(b) => Some(Affine::constant(b.len() as i128)),
                    _ => None,
                };
            }
            ExprKind::Call { callee, args, .. }
                if args.len() == 1
                    && Builtin::from_name(callee) == Some(Builtin::Bytes(BytesOp::StrBytes)) =>
            {
                return self.len_term(ctx, flow, &args[0]);
            }
            ExprKind::Borrow(_, x) if let Some(n) = constant_len(x) => {
                return Some(Affine::constant(n));
            }
            ExprKind::Borrow(_, place) => self.slice_view(ctx, place),
            ExprKind::Call { .. } | ExprKind::Block(_) => return self.view_len(ctx, flow, e),
            _ => e,
        };
        if let Some(p) = self.pure_place(ctx, place)
            && let Ty::Array(n, _) = strip_borrows(&p.ty)
        {
            return n.value().map(|n| Affine::constant(i128::from(n)));
        }
        let (p, ty) = self.field_path(ctx, place)?;
        let (p, ty) = self.extend_path(p, ty, [Step::field("len")])?;
        ctx.path_term(flow, p, ty).map(Affine::term)
    }

    /// The length of the view `e` makes of an array, `array_view(a)` or `array_view_mut(a)`: the
    /// array's (R-Array); of a byte range `slice(b, c, hi)` or `slice_mut(b, c, hi)` from a
    /// constant `c` whose operands write nothing, `hi − c` (`&a[..]`, R-Bytes: a `lo` naming a
    /// term would make it three terms). `None` for any other value.
    pub(super) fn view_len(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<Affine> {
        let e = match &e.kind {
            ExprKind::Block(b) => transparent_tail(b)?,
            _ => e,
        };
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return None;
        };
        match (Builtin::from_name(callee)?, &args[..]) {
            (Builtin::Array(ArrayOp::View | ArrayOp::ViewMut), [a]) => self.len_term(ctx, flow, a),
            (Builtin::Bytes(BytesOp::Slice | BytesOp::SliceMut), [b, lo, hi])
                if self.inert(ctx, b) && self.inert(ctx, lo) && self.inert(ctx, hi) =>
            {
                let lo = self.affine_of(ctx, flow, lo).filter(|a| a.term.is_none())?;
                Some(self.affine_of(ctx, flow, hi)?.plus(-lo.offset))
            }
            _ => None,
        }
    }

    /// After local `id` is bound to an array's view of length `len` (`view_len`, read before
    /// the binding): `id.len == len`, which the proved slice functions' entry facts read.
    pub(super) fn bind_view_fact(
        &self,
        ctx: &Ctx,
        flow: &mut Flow,
        id: usize,
        len: Option<Affine>,
    ) {
        let Some(len) = len else {
            return;
        };
        let (p, ty) = ctx.local_path(id);
        if let Some((p, ty)) = self.extend_path(p, ty, [Step::field("len")])
            && let Some(t) = ctx.path_term(flow, p, ty)
        {
            flow.facts.assume(Atom::Eq(Affine::term(t), len));
        }
    }

    /// Whether evaluating `e` writes nothing: it runs no code but built-ins that leave fields
    /// and calls that change no term (`call_writes_nothing`), and makes no closure that lends
    /// a place.
    pub(super) fn inert(&self, ctx: &Ctx, e: &Expr) -> bool {
        match &e.kind {
            _ if e.is_literal() => true,
            // `b.name`, `b.index`, `type_name<T>()`: constants of the instance.
            ExprKind::Var(_) | ExprKind::Const(..) | ExprKind::Reflect(_) => true,
            ExprKind::Field(b, _)
            | ExprKind::ReflectField(b, _)
            | ExprKind::Deref(b, _)
            | ExprKind::Borrow(_, b) => self.inert(ctx, b),
            ExprKind::Binary(_, a, b) => self.inert(ctx, a) && self.inert(ctx, b),
            // A literal runs no code: it writes what its values' evaluation writes.
            ExprKind::StructLit(_, _, fields) => fields.iter().all(|f| self.inert(ctx, &f.value)),
            ExprKind::ArrayLit(es) => es.iter().all(|e| self.inert(ctx, e)),
            ExprKind::Block(b) => self.inert_block(ctx, b),
            // Making a closure runs nothing: it writes what it lends where it is made, the
            // outer places its body assigns or borrows mutably (R-OverflowFact clause 11).
            ExprKind::Closure { .. } => free_writes_of(e).is_empty(),
            // The surface's `!`, `!=`, `&&` and `||`.
            ExprKind::If(c, t, e) => {
                self.inert(ctx, c) && self.inert_block(ctx, t) && self.inert_block(ctx, e)
            }
            ExprKind::Call {
                callee, caps, args, ..
            } => {
                let quiet = match Builtin::from_name(callee) {
                    Some(b) => b.spec().quiet,
                    // A local is a closure or a callback parameter: it runs code.
                    None if ctx.lookup(callee).is_some() => false,
                    None if self.idx.variant(callee).is_some() => caps.is_empty(),
                    None => self.call_writes_nothing(callee, caps, args),
                };
                quiet && args.iter().all(|a| self.inert(ctx, a))
            }
            _ => false,
        }
    }

    /// `inert` for block `b`: its statements bind literals and its tail writes nothing.
    fn inert_block(&self, ctx: &Ctx, b: &Block) -> bool {
        transparent_tail(b).is_some_and(|t| self.inert(ctx, t))
    }

    /// The first of `args` evaluated after every one whose evaluation may write (`inert`): from
    /// it on, the facts where it begins hold of each argument's term at the callee's entry, as
    /// they would after `let` statements binding the earlier ones (R-EntryFact clause 3).
    pub(super) fn settled_from(&self, ctx: &Ctx, args: &[Expr]) -> usize {
        (args.iter())
            .rposition(|a| !self.inert(ctx, a))
            .map_or(0, |k| k + 1)
    }

    /// Whether a call of function `callee` changes no term, as the facts after it would
    /// assume: it is handed no capability, and what it may write through each argument,
    /// read from the summary its check used (R-Footprint), forgets nothing (`handed_writes`);
    /// nor does a borrow it sees only at its own type parameters (`opaque`, which no `&mut` is),
    /// which `forget_call` skips, a borrow having no drop glue to run.
    fn call_writes_nothing(&self, callee: &str, caps: &[CapArg], args: &[Expr]) -> bool {
        let Some(f) = self.idx.callee(callee) else {
            return false;
        };
        let Some(summary) = self.summary_read(f.unit) else {
            return false;
        };
        let named = met_tparams(&self.idx, &f).seen;
        let blind = |ty: &Ty| matches!(ty, Ty::Borrow(..)) && self.opaque(ty, &named);
        caps.is_empty()
            && args.len() == f.params.len()
            && (f.params.iter().zip(args).enumerate()).all(|(i, (p, a))| {
                blind(&p.ty)
                    || !self.handed_writes(
                        (a, &p.ty),
                        summary.writes.get(&i).unwrap_or(Footprint::NONE),
                    )
            })
    }

    /// The `Element` node for elements `lo..hi` of storage `of` that a call of `f` with `args`
    /// lends through a declared result origin `{v.f[lo..hi]}`, depending on `deps` (the storage
    /// and its shape). Its bounds become ghost terms, fixed at the call. `None` when a bound is
    /// no value of the fact fragment here: then the call lends the whole storage.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lend_elements(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (f, args, inert): (&Callee, &[Expr], bool),
        origin: &OriginPath,
        (of, deps): (BTreeSet<usize>, BTreeSet<usize>),
        ty: Ty,
        span: Span,
    ) -> Option<usize> {
        let (lo, hi) = origin.range.as_ref()?;
        let params: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        // Only a constant bound stands where an argument may write (`call_term`).
        let from = if inert { 0 } else { args.len() };
        let lo = self.call_term(ctx, flow, &params, lo, args, from)?;
        let hi = self.call_term(ctx, flow, &params, hi, args, from)?;
        let within = match &origin.path[..] {
            [param, fields @ ..] => (f.params.iter().find(|p| p.name == *param))
                .map_or_else(|| [].into(), |p| self.fields_within(&p.ty, fields)),
            [] => [].into(),
        };
        let id = ctx.element_node(flow, (of, within), (lo, hi), ty, span);
        flow.set(id, true);
        flow.set_origins(&ctx.locals, id, deps);
        Some(id)
    }

    /// The fields an origin names below what a parameter of type `param` lends, where each is
    /// held in that storage: none past a borrow or a handle, whose target is storage of its own.
    pub(super) fn fields_within(&self, param: &Ty, fields: &[String]) -> Rc<[path::Step]> {
        let mut at = Some(match param {
            Ty::Borrow(_, t, _) => (**t).clone(),
            t => t.clone(),
        });
        let held = fields.iter().map(|x| {
            let Some(Ty::Named(n, _, args)) = &at else {
                return None;
            };
            at = self.idx.field_ty(n, args, x);
            let inline = at.as_ref().is_some_and(|t| {
                matches!(t, Ty::Named(..) | Ty::Array(..) | Ty::Ptr(..)) && !self.carries_borrow(t)
            });
            inline.then(|| path::Step::field(x))
        });
        held.collect::<Option<_>>().unwrap_or_else(|| [].into())
    }

    /// Whether element nodes `a` and `b` may share an element on this path: they lend the same
    /// storage and the facts do not separate their ranges, one ending before the other starts
    /// or both one element at indexes the facts make differ (R-Disjoint clause 3). A range of a
    /// view lies inside the view's range, so the nearest ancestors that lend from one storage
    /// are compared (sub-ranges of disjoint ranges are disjoint), for each of the views either
    /// may be a range of. `seen` holds the pairs answered, one being answered as overlapping.
    /// `facts` caches this path's facts with every range bound's type range: bounds are ghost
    /// terms, so one's range says nothing of another's.
    fn elements_overlap(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (a, b): (usize, usize),
        (seen, facts): (&mut BTreeMap<(usize, usize), bool>, &mut Option<Facts>),
    ) -> bool {
        if let Some(&known) = seen.get(&(a, b)) {
            return known;
        }
        seen.insert((a, b), true);
        let (x, y) = (&ctx.nodes.elements[&a], &ctx.nodes.elements[&b]);
        let mut apart = None;
        let mut overlap = |p: usize, q: usize| {
            if p != q {
                // `a` lies in `p` and `b` in `q`, so what they share both views do.
                let (up, over) = (ctx.is_element(p), ctx.is_element(q));
                let mut meet = |pair| self.elements_overlap(ctx, flow, pair, (seen, facts));
                return (up || over)
                    && (!(up && over) || meet((p, q)))
                    && (!up || meet((p, b)))
                    && (!over || meet((a, q)));
            }
            !*apart.get_or_insert_with(|| {
                // Ranges of two fields of one storage share nothing, whatever their bounds.
                if loanstate::spots_apart(&x.at, &y.at, None)
                    || ctx.is_element(p) && loanstate::spots_apart(&x.at, &y.at, Some(p))
                {
                    return true;
                }
                if !x.same_start(y) {
                    return false;
                }
                let f = facts.get_or_insert_with(|| {
                    let bounds: Vec<Affine> = (ctx.nodes.elements.values())
                        .flat_map(|r| [r.lo, r.hi])
                        .collect();
                    self.facts_with_ranges(ctx, flow, &bounds)
                });
                let one = |r: &ElementRange| f.entails(r.hi, r.lo, 1);
                f.entails(x.hi, y.lo, 0)
                    || f.entails(y.hi, x.lo, 0)
                    || (one(x) && one(y) && f.entails_atom(Atom::Ne(x.lo, y.lo)))
            })
        };
        let meet = (x.of.iter()).any(|&p| y.of.iter().any(|&q| overlap(p, q)));
        seen.insert((a, b), meet);
        meet
    }

    /// Whether what one value reaches meets what another writes, both as `reach_atoms` and
    /// `value_writes_in` give them: a shared node, an element range and the storage it lends
    /// from, or two ranges of the same storage the facts do not keep apart.
    pub(super) fn atoms_meet(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        a: &BTreeSet<usize>,
        b: &BTreeSet<usize>,
    ) -> bool {
        if (a.intersection(b)).any(|&x| ctx.locals[x].kind != LocalKind::Frame) {
            return true;
        }
        if ctx.nodes.elements.is_empty() {
            return false;
        }
        let chains: BTreeMap<usize, Vec<usize>> = (a.iter().chain(b))
            .filter(|&&x| ctx.is_element(x))
            .map(|&x| (x, ctx.element_ancestors(x)))
            .collect();
        let none = Vec::new();
        let chain = |x: usize| chains.get(&x).unwrap_or(&none);
        // `x` lends from `y`, or from a view that does. A perform site's frame is a lifetime,
        // not storage (R-Loan clause 18), so lending from it makes no two values meet.
        let part = |x: usize, y: usize| {
            ctx.locals[y].kind != LocalKind::Frame
                && (chain(x).iter()).any(|e| ctx.nodes.elements[e].of.contains(&y))
        };
        let (mut seen, mut facts) = (BTreeMap::new(), None);
        a.iter().any(|&x| {
            b.iter().any(|&y| {
                part(x, y)
                    || part(y, x)
                    || !chain(x).is_empty()
                        && !chain(y).is_empty()
                        && self.elements_overlap(ctx, flow, (x, y), (&mut seen, &mut facts))
            })
        })
    }
}

/// What a call runs beside the borrows in scope (`Checker::forget_call`): the nodes of the code
/// it runs (the capability instances it is supplied, the called closure), and whether it writes
/// region storage through handles beyond them, an unknown write (`forget_unknown_writes`).
pub(super) type CallCode<'a> = (&'a [usize], bool);

/// `t` with every type parameter it names replaced by `Unit` but those in `keep`: what a value
/// of `t` holds besides values of those type parameters.
pub(super) fn erase_params_but(t: &Ty, keep: &[String]) -> Ty {
    let mut names = Vec::new();
    super::tywalk::ty_params(t, &mut names);
    let sub: Vec<(String, Ty)> = (names.into_iter())
        .filter(|n| !keep.contains(n))
        .map(|n| (n, Ty::Unit))
        .collect();
    t.subst_ty(&sub)
}

/// What of its type parameters callee `f` meets code typed at (`met_tparams`).
pub(super) struct Met {
    /// Those whose values that code may be handed, so writes through, or puts a borrow in.
    pub(super) seen: Vec<String>,
    /// Those and the ones whose values that code only answers (an iterator's items, `R` of
    /// `F: Fn(&mut T) -> R`): what holds one may hold what the code was lent.
    pub(super) answered: Vec<String>,
}

/// The type parameters of callee `f` that code other than its own knows, by all of `f`'s
/// signature, the one way such code reaches `f`: what else `f` calls is given it by one of these.
/// Seen are those the effect arguments of its capabilities name, the only ones an op may be
/// handed or return a value of; those bounded `canon(…)` or `reflect(…)`, whose canonical
/// handlers it may install and hand values of them; those an argument of such a trait names that
/// an op of it takes (`F: Fn(A)`) or answers in a value that holds code as the bound gives it
/// (`M: Mk<T>`, `mk() -> Box<dyn Fn(&T)>`; an iterator of such boxes, a closure answering one;
/// an associated type is one more argument); and those a parameter holding code names
/// (`holds_code`: a callback, a `dyn` box, a value holding one), which `f` may hand a value of
/// them. An argument an op otherwise answers is only answered.
pub(super) fn met_tparams(idx: &Index<'_>, f: &Callee<'_>) -> Met {
    let mut seen = Vec::new();
    for (t, _) in f.caps.iter().flat_map(|c| &c.effect_args) {
        super::tywalk::ty_params(t, &mut seen);
    }
    for p in f.params.iter().filter(|p| idx.holds_code(&p.ty)) {
        super::tywalk::ty_params(&p.ty, &mut seen);
    }
    let handled = |p: &&TypeParam| !p.bound.canon.is_empty() || p.bound.reflect.is_some();
    seen.extend(f.tparams.iter().filter(handled).map(|p| p.name.clone()));
    let mut only_answered = Vec::new();
    for b in f.tparams.iter().flat_map(|p| &p.bound.canon) {
        let Some(e) = idx.effect_decl(&b.effect) else {
            continue;
        };
        // Its first type parameter is the one bounded.
        let args: Vec<(String, Ty)> = (e.tparams.iter().skip(1).zip(&b.args))
            .map(|(p, (t, _))| (p.name.clone(), t.clone()))
            .collect();
        let (mut met, mut given) = (Vec::new(), Vec::new());
        for o in &e.ops {
            for p in &o.params {
                super::tywalk::ty_params(&p.ty, &mut met);
            }
            let to = match idx.holds_code(&o.ret.subst_ty(&args)) {
                true => &mut met,
                false => &mut given,
            };
            super::tywalk::ty_params(&o.ret, to);
        }
        for (p, t) in &args {
            if met.contains(p) {
                super::tywalk::ty_params(t, &mut seen);
            } else if given.contains(p) {
                super::tywalk::ty_params(t, &mut only_answered);
            }
        }
    }
    let answered = seen.iter().cloned().chain(only_answered).collect();
    Met { seen, answered }
}

/// The type parameters of a unit (`tparams`, its capabilities `caps`) whose values it may hand
/// an op that declares a `keep` parameter (R-HandOut clause 4): those a capability's effect
/// arguments name where its effect has such an op, and a parameter bounded `canon(E<…>)` and
/// those `E`'s arguments name where the trait effect `E` has one. That op's clause sees the
/// type, so a borrow it keeps may land behind an `&` of one, in a `Mutex` payload (R-Store
/// clause 5); a callback or an op without `keep` stores none (R-Store clause 8).
pub(super) fn kept_tparams(
    idx: &Index<'_>,
    caps: &[CapParam],
    tparams: &[TypeParam],
) -> Vec<String> {
    let keeps = |e: &str| {
        (idx.effect_decl(e)).is_some_and(|d| d.ops.iter().any(|o| o.params.iter().any(|p| p.keep)))
    };
    let mut names = Vec::new();
    for c in caps.iter().filter(|c| keeps(&c.effect)) {
        for (t, _) in &c.effect_args {
            super::tywalk::ty_params(t, &mut names);
        }
    }
    for p in tparams {
        for b in p.bound.canon.iter().filter(|b| keeps(&b.effect)) {
            names.push(p.name.clone());
            for (t, _) in &b.args {
                super::tywalk::ty_params(t, &mut names);
            }
        }
    }
    names
}

/// `tparams` with each of `kept` (`kept_tparams`) marked `kept`.
pub(super) fn mark_kept<'a>(tparams: &'a [TypeParam], kept: &[String]) -> Cow<'a, [TypeParam]> {
    if !tparams.iter().any(|p| kept.contains(&p.name)) {
        return Cow::Borrowed(tparams);
    }
    let mark = |p: &TypeParam| {
        let mut p = p.clone();
        p.bound.kept |= kept.contains(&p.name);
        p
    };
    Cow::Owned(tparams.iter().map(mark).collect())
}

/// A callee's type parameters `tparams` as its write-back reads them (R-Store clause 5): one
/// not in `named` (`met_tparams`) is bounded `copy`, as its code writes through no value of
/// it; a value of it may still be stored whole into storage of its type. One among `kept`
/// (`kept_tparams`) is marked so: an op's clause may write behind an `&` of it.
pub(super) fn opaque_bounds<'a>(
    tparams: &'a [TypeParam],
    named: &[String],
    kept: &[String],
) -> Cow<'a, [TypeParam]> {
    if tparams
        .iter()
        .all(|p| (p.bound.copy || named.contains(&p.name)) && !kept.contains(&p.name))
    {
        return Cow::Borrowed(tparams);
    }
    let opaque = |p: &TypeParam| {
        let mut p = p.clone();
        p.bound.copy |= !named.contains(&p.name);
        p.bound.kept |= kept.contains(&p.name);
        p
    };
    Cow::Owned(tparams.iter().map(opaque).collect())
}

/// What R-Invariant needs of a field write, taken before it (`invariant_before_write`).
pub(super) struct InvariantWrite<'p> {
    facts: Facts,
    target: Option<Term>,
    value: Option<Affine>,
    decl: &'p StructDecl,
    checked: Vec<(&'p Require, Option<Atom>)>,
}

/// Whether one side of `r` reads field `f` of the struct it constrains.
fn names_field(r: &Require, f: &str) -> bool {
    [&r.lhs, &r.rhs]
        .iter()
        .any(|t| t.path.first().is_some_and(|p| p == f))
}

/// The root `e` names its subject by: `result`, or its guard's binder.
fn subject_root(e: &Ensure) -> &str {
    e.guard.as_ref().map_or(RESULT, |g| g.binder.as_str())
}

/// A declaration of result facts as written (R-EnsureFact clause 1): a function's, or a `tail`
/// or `fallible` op's, whose clauses are its bodies and whose performs are its calls (clause
/// 7). `Checker::promise_defects` judges it; `Promise` is what survives.
#[derive(Clone, Copy)]
pub(super) struct Declared<'p> {
    pub(super) name: &'p str,
    pub(super) params: &'p [Param],
    pub(super) ret: &'p Ty,
    pub(super) ensures: &'p [Ensure],
}

impl<'p> Declared<'p> {
    fn of_fn(f: &'p FnDecl) -> Self {
        Declared {
            name: &f.name,
            params: &f.params,
            ret: &f.ret,
            ensures: &f.ensures,
        }
    }

    fn of_callee(f: &Callee<'p>) -> Self {
        Declared {
            name: f.name,
            params: f.params,
            ret: f.ret,
            ensures: f.ensures,
        }
    }

    pub(super) fn of_op(op: &'p OpDecl) -> Self {
        Declared {
            name: &op.name,
            params: &op.params,
            ret: &op.ret,
            ensures: &op.ensures,
        }
    }
}

/// A function's or op's result facts, only those well formed (`Index::promises`): what its
/// bodies are judged against and what its calls or performs assume, so the two read one list.
pub(super) struct Promise<'a, 'k> {
    params: &'a [Param],
    ensures: &'a [Ensure],
    /// The positions of the well-formed atoms.
    formed: &'k [usize],
}

impl<'a> Promise<'a, '_> {
    fn is_empty(&self) -> bool {
        self.formed.is_empty()
    }

    fn atoms(&self) -> impl Iterator<Item = &'a Ensure> + '_ {
        self.formed.iter().map(|&i| &self.ensures[i])
    }
}

/// A side of an `ensures` atom at a call (`Checker::ensured_at_call`): a path of its subject
/// (fields after `result`, or after a guard's binder) plus a constant, or a value of the
/// fragment over entry ghosts.
#[derive(Clone, Debug)]
pub(super) enum EnsureSide {
    Subject(Vec<String>, i128),
    Value(Affine),
}

/// An `ensures` atom at a call (`Checker::ensured_at_call`): `sides[0] op sides[1]`, of the
/// result, or under a guard of the payload of `variant`.
#[derive(Clone, Debug)]
pub(super) struct CallAtom<'p> {
    pub(super) variant: Option<&'p str>,
    pub(super) op: FactOp,
    pub(super) sides: [EnsureSide; 2],
}

/// What a return owes a guarded `ensures` atom (`Checker::returned_payload`).
enum PayloadOwed<'e, 'c> {
    /// A construction of another variant: nothing.
    Nothing,
    /// A construction of the guard's variant: the atom of this payload expression.
    Value(&'e Expr),
    /// A call, or a local bound to one, whose callee declares the variant's payload facts: the
    /// atom over their ghosts, given those facts.
    Ghosts(&'c Subject),
    /// Anything else: a payload no fact reads.
    Unread,
}

/// The subject an `ensures` atom is judged of at a return (`Checker::returned_side`): the
/// returned value or a payload expression, or a payload's ghost terms by path.
#[derive(Clone, Copy)]
enum Returned<'e> {
    Value(&'e Expr),
    Ghosts(&'e [(Vec<String>, Term)]),
}

/// The atom `a op b` holds by.
fn fact_atom(op: FactOp, a: Affine, b: Affine) -> Atom {
    match op {
        FactOp::Lt => Atom::Lt(a, b),
        FactOp::Le => Atom::Le(a, b),
        FactOp::Gt => Atom::Lt(b, a),
        FactOp::Ge => Atom::Le(b, a),
        FactOp::Eq => Atom::Eq(a, b),
        FactOp::Ne => Atom::Ne(a, b),
    }
}

/// Fact term `t` as a value of the fragment, its path (a root and struct fields) read by
/// `path`: `None` where that reads nothing, or `t` names a `const` without a value (R-Comptime
/// clause 2).
fn fact_value(t: &FactTerm, path: impl FnOnce(&[String]) -> Option<Affine>) -> Option<Affine> {
    let k = t.constant()?;
    match t.path.as_slice() {
        [] => Some(Affine::constant(k)),
        p => path(p).map(|a| a.plus(k)),
    }
}

/// When code writes a place `forget_writes` is told of.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum WriteSpan {
    /// The write happens here (an assignment).
    Now,
    /// Code may write it at any time from now on (an `&mut` borrow handed on, a closure).
    FromNow,
}

/// What R-OverflowFact clause 13 finds missing at an arithmetic site (`Checker::clause13`), as
/// data: `Checker::unproved_why` formats it only where it is reported.
#[derive(Clone, Copy)]
enum Unproved {
    /// The operands are no one value of the fragment, and their bounds keep the result out.
    SumBounds,
    /// Both are values of the fragment, their sum or difference none.
    SumTerm,
    /// No fact keeps the result within the type on `side`, of operand terms `terms`; `step`:
    /// the literal operand's size where one of size one would be in range.
    Sum {
        side: Side,
        terms: [Option<Term>; 2],
        step: Option<i128>,
    },
    Divisor,
    MinByMinusOne,
    /// A shift amount not within `0..bits`.
    Amount(u32),
}

/// Which bound of a type range `Ctx::within` checks.
#[derive(Clone, Copy)]
enum Side {
    Upper,
    Lower,
}

/// Why a path names no integer term of the code unit.
enum NotTerm {
    /// Its root is no local.
    Local,
    /// Its fields are no path of struct fields from the root.
    Path,
    /// It reads a value of this type, not an integer.
    Int(Ty),
}

/// The rule and message for parameter path `path` of `name`'s `clause` naming no integer term.
fn not_term_msg(e: NotTerm, name: &str, path: &[String], clause: &str) -> (Rule, String) {
    let (root, what) = (&path[0], path.join("."));
    match e {
        NotTerm::Local => (
            Rule::Name,
            format!("`{root}` in `{clause}` is not a parameter of `{name}`"),
        ),
        NotTerm::Path => (
            Rule::Type,
            format!("`{what}` in `{clause}` is not a path of struct fields from `{root}`"),
        ),
        NotTerm::Int(ty) => (
            Rule::Type,
            format!("`{what}` in `{clause}` has type `{ty}`, not an integer type"),
        ),
    }
}

/// A local's name as its author wrote it: a method's receiver `__self` is `self`.
pub(super) fn user_label(name: &str) -> String {
    match name {
        "__self" => "self".into(),
        n => n.into(),
    }
}

/// Argument `e` as the place it names, written as its author would (`self.slots`, `rows`, `k`),
/// borrows and dereferences dropped; `None` when it is no place or literal.
pub(super) fn user_place(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(x) => Some(user_label(x)),
        ExprKind::Int(_) | ExprKind::IntLit(..) | ExprKind::Const(..) => {
            Some(crate::print::expr(e))
        }
        ExprKind::Borrow(_, b) | ExprKind::Deref(b, _) => user_place(b),
        ExprKind::Field(b, f) => Some(format!("{}.{f}", user_place(b)?)),
        _ => None,
    }
}

/// `show(e)` in backticks, or `what` for an operand `show` does not print.
fn operand_name(e: &Expr, what: &str) -> String {
    match show(e) {
        s if s == OPERAND => what.to_string(),
        s => format!("`{s}`"),
    }
}

/// How a diagnostic names an operand it does not print.
const OPERAND: &str = "the operand";

/// An operand as diagnostics name it.
fn show(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::Int(_)
        | ExprKind::IntLit(..)
        | ExprKind::Const(..)
        | ExprKind::Field(..)
        | ExprKind::Deref(..) => crate::print::expr(e),
        _ => OPERAND.into(),
    }
}

/// The length of the array `e` makes, when `e` is one written out (`&[a, b]`'s operand).
fn constant_len(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::ArrayLit(es) => Some(es.len() as i128),
        ExprKind::Call { callee, args, .. } => match (Builtin::from_name(callee)?, &args[..]) {
            (Builtin::Array(ArrayOp::Empty), []) => Some(0),
            (Builtin::Array(ArrayOp::Repeat), [_, n]) => n.kind.as_len()?.value().map(i128::from),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `e` is a constant (R-EntryFact clause 6): a literal, a `const` or a reflection
/// constant, whose value no evaluation changes, or a built-in the facts read (`fact_value`)
/// handed no capability over constants, as a negative literal is (`sub_proved(0i64, 1i64)`).
fn constant_operand(e: &Expr) -> bool {
    match &e.kind {
        _ if e.is_literal() => true,
        ExprKind::Const(..) | ExprKind::Reflect(_) => true,
        ExprKind::Call {
            callee, caps, args, ..
        } => {
            caps.is_empty()
                && Builtin::from_name(callee).is_some_and(Builtin::fact_value)
                && args.iter().all(constant_operand)
        }
        _ => false,
    }
}

/// Whether every statement of `b` binds a literal: running them changes no local.
pub(super) fn inert_lets(b: &Block) -> bool {
    b.stmts.iter().all(|s| {
        matches!(s, Stmt::Let { init, .. }
            if init.is_literal() || matches!(init.kind, ExprKind::Const(..)))
    })
}

/// A block's tail, when its statements cannot change what the tail names: `let`s of literals
/// binding no name the tail takes from outside it (`free_names_of`).
pub(super) fn transparent_tail(b: &Block) -> Option<&Expr> {
    let t = b.tail.as_ref()?;
    if b.stmts.is_empty() {
        return Some(t);
    }
    if !inert_lets(b) {
        return None;
    }
    let names = walk::free_names_of(t);
    let shadows = (b.stmts.iter())
        .any(|s| matches!(s, Stmt::Let { name, .. } if names.contains(name.as_str())));
    (!shadows).then_some(t)
}

/// R-OverflowFact's hint in a body whose row trait `tr` fixes, where no `Panic` can be added.
fn fixed_note(tr: &str) -> String {
    format!(
        "this body implements trait `{tr}`, whose row fixes this body's and names no `Panic` to trap with"
    )
}

/// A built-in's proved form's entry facts (`BytesOp::proved`, `ArrayOp::proved`) as the
/// requires R-EntryFact judges: each side a path over its parameter names (`b.len`).
pub(super) fn proved_requires(facts: &[(&str, FactOp, &str)]) -> Vec<Require> {
    let term = |t: &str| FactTerm {
        path: t.split('.').map(str::to_string).collect(),
        ..FactTerm::default()
    };
    (facts.iter())
        .map(|&(l, op, r)| Require {
            lhs: term(l),
            op,
            rhs: term(r),
            span: Span::default(),
        })
        .collect()
}

/// Each entry fact at a call (`Checker::entry_atoms`): the require, the atoms any one of which
/// entails it, and whether both its sides stand for one value exactly.
type EntryAtoms<'r> = Vec<(&'r Require, Vec<Atom>, bool)>;

impl Ctx {
    /// The term integer field path `p` of type `ty` reads, unless code may change it behind
    /// this path.
    fn path_term(&self, flow: &Flow, p: FieldPath, ty: Cow<'_, Ty>) -> Option<Term> {
        if p.path.is_empty()
            || int_range(&ty).is_none()
            || !p.deref && flow.facts.is_unstable(Term::Local(p.root))
        {
            return None;
        }
        let t = self.fields.borrow_mut().intern(p, ty);
        (!flow.facts.is_unstable(t)).then_some(t)
    }

    /// `v` within `side` of type range `r` on every target: against the narrowest bound, or
    /// against a term of the same type, which no target's value exceeds.
    fn within(&self, f: &Facts, v: Affine, r: IntRange, ty: &Ty, side: Side) -> bool {
        let holds = |t: Affine| match side {
            Side::Upper => f.entails(v, t, 0),
            Side::Lower => f.entails(t, v, 0),
        };
        let bound = match side {
            Side::Upper => r.require.1,
            Side::Lower => r.require.0,
        };
        holds(Affine::constant(bound))
            || r.target_width
                && f.named().any(|t| {
                    self.on_term_ty(t, |x| x == ty) == Some(true) && holds(Affine::term(t))
                })
    }

    /// The ghost term of a call's result, or of an integer field path read from it (`f(x).n`),
    /// `last` after what `e` reads, when the call's declared result facts name it
    /// (`assume_ensured`).
    fn result_term(&self, e: &Expr, last: Option<&str>) -> Option<Term> {
        let mut fields: Vec<String> = last.into_iter().map(str::to_string).collect();
        let mut e = e;
        while let ExprKind::Field(b, f) = &e.kind {
            fields.push(f.clone());
            e = b;
        }
        fields.reverse();
        // A `match` that stands for a payload binds one (`Checker::check_match`, the `?`), and
        // a `with` evaluating to such a value carries it (`Checker::with_subjects`).
        let (ExprKind::Call { .. }
        | ExprKind::Perform { .. }
        | ExprKind::Match { .. }
        | ExprKind::With { .. }
        | ExprKind::WithCanon { .. }) = e.kind
        else {
            return None;
        };
        self.result_ghost(e.id, &fields)
    }

    /// The ghost term of path `fields` of the result of call (or `?` `match`) `e`.
    pub(super) fn result_ghost(&self, e: ExprId, fields: &[String]) -> Option<Term> {
        let ss = self.subjects.get(&e)?;
        ss.iter().find(|s| s.variant.is_none())?.ghost(fields)
    }
}

impl Ctx {
    /// An integer local's id, if `name` binds one whose facts are tracked.
    fn int_local(&self, flow: &Flow, name: &str) -> Option<usize> {
        match self.lookup(name) {
            Some(&Binding::Local(id))
                if int_range(self.locals[id].ty()).is_some()
                    && !flow.facts.is_unstable(Term::Local(id)) =>
            {
                Some(id)
            }
            _ => None,
        }
    }

    /// `let`/assignment of integer local `id` to `init`.
    pub(super) fn bind_fact(&self, flow: &mut Flow, id: usize, v: Option<Affine>) {
        if let Some(r) = int_range(self.locals[id].ty()) {
            flow.facts.assign(Term::Local(id), v, r.assume);
        }
    }

    /// After integer local `id` is bound to the value `p` picks: the join of the two branches'
    /// paths, each with `id` bound to its branch's value (R-OverflowFact clause 6), as `if c {
    /// x = t } else { x = u }` leaves it. A bound naming `id` speaks of its old value: none.
    pub(super) fn bind_picked(&self, flow: &mut Flow, id: usize, p: Option<Picked>) {
        let (Some(p), Some(r)) = (p, int_range(self.locals[id].ty())) else {
            return;
        };
        let x = Term::Local(id);
        let [yes, no] = p.arms.map(|(tested, value, bounds)| {
            let mut f = p.base.clone();
            f.assume(tested);
            f.assign(x, value, r.assume);
            for b in bounds {
                match b {
                    Bound::Le(v) | Bound::Ge(v) if v.term == Some(x) => {}
                    Bound::Le(v) => f.assume(Atom::Le(Affine::term(x), v)),
                    Bound::Ge(v) => f.assume(Atom::Le(v, Affine::term(x))),
                }
            }
            f
        });
        flow.facts = Facts::join(&yes, &no);
    }

    /// Whether `place` lies in element storage: it reads through a borrow local whose origins
    /// are all `Element` nodes, so writing it writes no field a term reads (R-Disjoint).
    fn in_elements(&self, flow: &Flow, place: &Expr) -> bool {
        let Some(root) = self.place_root_local(place) else {
            return false;
        };
        // Loans are no storage (R-Loan): an element borrow holds its range's. Nor is the shape
        // a payload borrow depends on (R-ShapeStable clause 3): its place is the element's.
        let mut storage =
            (flow.origins(root).iter()).filter(|&&o| !self.loan_marker(o) && !self.shape_node(o));
        self.through_root_borrow(place, root)
            && storage.clone().next().is_some()
            && storage.all(|&o| self.is_element(o))
    }

    /// R-EntryFact at a site of a private function (decision 12742): `atom`, which the facts
    /// here (`facts`) do not entail, as a `requires` its author may write, when each side is a
    /// constant or a term the facts make equal to a parameter's entry value (`EntryTerms`), the
    /// fact R-EntryFact clause 6 inferred before that decision. Where the facts here, a guard's
    /// among them, make `a <= b` entail `a < b`, the weaker `a <= b` is the one offered: what a
    /// recursive call one step on can still establish (`i <= v.len` under `i != v.len`).
    pub(super) fn entry_requires(&self, facts: &Facts, atom: Atom) -> Option<FactDecl> {
        let et = self.entry_terms.as_deref()?;
        let at_entry = |a: Affine| -> Option<FactTerm> {
            let Some(t) = a.term.filter(|&t| t != Term::Zero) else {
                return Some(FactTerm {
                    offset: a.offset,
                    ..FactTerm::default()
                });
            };
            let same = |u: Term| {
                let (x, y) = (Affine::term(t), Affine::term(u));
                t == u || facts.entails(x, y, 0) && facts.entails(y, x, 0)
            };
            (et.terms.iter().find(|(u, _)| same(*u))).map(|(_, path)| FactTerm {
                path: path.clone(),
                offset: a.offset,
                consts: Vec::new(),
            })
        };
        let weaker = |a, b| {
            let mut f = facts.clone();
            f.assume(Atom::Le(a, b));
            f.entails_atom(atom)
        };
        let (op, a, b) = match atom {
            Atom::Le(a, b) => (FactOp::Le, a, b),
            Atom::Lt(a, b) if weaker(a, b) => (FactOp::Le, a, b),
            Atom::Lt(a, b) => (FactOp::Lt, a, b),
            Atom::Eq(a, b) => (FactOp::Eq, a, b),
            Atom::Ne(a, b) => (FactOp::Ne, a, b),
        };
        let (lhs, rhs) = (at_entry(a)?, at_entry(b)?);
        if lhs.path.is_empty() && rhs.path.is_empty() {
            return None;
        }
        let r = Require {
            lhs,
            op,
            rhs,
            span: Span::default(),
        };
        Some(FactDecl {
            function: et.function.clone(),
            header: et.header,
            body: et.body,
            after: et.after,
            text: crate::print::require_text(&r),
            sides: [r.lhs, r.rhs],
            recursive: et.recursive,
        })
    }

    /// `a` as a value no later code changes: a ghost term equal to it here, plus its offset.
    fn snapshot(&mut self, flow: &mut Flow, a: Affine) -> Affine {
        let Some(t) = a.term.filter(|t| !matches!(t, Term::Zero | Term::Ghost(_))) else {
            return a;
        };
        let Some(ty) = self.on_term_ty(t, Ty::clone) else {
            return a;
        };
        let g = Term::Ghost(self.ghosts.len());
        self.ghosts.push(ty);
        flow.facts
            .assume(Atom::Eq(Affine::term(g), Affine::term(t)));
        Affine {
            term: Some(g),
            offset: a.offset,
        }
    }

    /// What the facts on this path say about `terms`, for a diagnostic: `they know a < n, …`,
    /// or that they know nothing of them beyond their types.
    pub(super) fn facts_about(&self, flow: &Flow, terms: &[Term]) -> String {
        let label = |id: usize| user_label(&self.locals[id].label());
        let names: Vec<String> = (terms.iter())
            .filter(|&&t| t != Term::Zero)
            .map(|&t| self.term_name(t, &label))
            .collect();
        // A fact the author can read: it names one of `terms`, no ghost or generated local,
        // and no constant only a type's range gives.
        let readable = |f: &String| {
            let words: Vec<&str> = f.split_whitespace().collect();
            let generated = |w: &&str| {
                w.starts_with(['#', '_'])
                    || (w.starts_with('<') && w[1..].starts_with(|c: char| c.is_alphabetic()))
            };
            words.iter().any(|w| names.iter().any(|n| n == w))
                && !words.iter().any(generated)
                && words.iter().all(|w| w.trim_start_matches('-').len() <= 9)
        };
        let mut known: Vec<String> = (flow.facts.describe(&|t| self.term_name(t, &label)))
            .into_iter()
            .filter(readable)
            .map(|f| match f.strip_suffix(" - 1") {
                Some(lt) => lt.replacen(" <= ", " < ", 1),
                None => f,
            })
            .collect();
        known.truncate(6);
        let named = names
            .iter()
            .map(|n| format!("`{n}`"))
            .collect::<Vec<_>>()
            .join(", ");
        if names.is_empty() {
            // Every term is a literal: had the fact held, the check would have proved it.
            "it names only literals, and it is false of them".to_string()
        } else if known.is_empty() {
            let its = if names.len() == 1 {
                "its type"
            } else {
                "their types"
            };
            format!("no fact here names {named} beyond {its}")
        } else {
            let known = known.join(", ");
            format!("the facts here about {named}: {known}")
        }
    }
}

impl Flow {
    /// After integer local `id` is bound to a value `result_bounds` read: each bound. Nothing
    /// from one that names `id` itself, whose old value the binding replaced.
    pub(super) fn bind_result_bounds(&mut self, id: usize, bounds: Vec<Bound>) {
        let x = Affine::local(id);
        for b in bounds {
            match b {
                Bound::Le(v) | Bound::Ge(v) if v.term == Some(Term::Local(id)) => {}
                Bound::Le(v) => self.facts.assume(Atom::Le(x, v)),
                Bound::Ge(v) => self.facts.assume(Atom::Le(v, x)),
            }
        }
    }

    /// Forgets each field term the facts name that `hit` accepts (by its index in
    /// `Ctx::fields`).
    fn kill_fields(&mut self, mut hit: impl FnMut(&Flow, usize) -> bool) {
        let doomed: Vec<Term> = (self.facts.named_fields())
            .filter(|&t| matches!(t, Term::Field(i) if hit(self, i)))
            .collect();
        for t in doomed {
            self.facts.kill(t);
        }
    }
}

/// Entry fact `r` of a callee with parameters `params`, its parameters replaced by the
/// places `args` name as written (`user_place`), when each is one.
fn fact_at_call(r: &Require, params: &[&str], args: &[Expr]) -> Option<String> {
    fact_with(r, params, |i| user_place(args.get(i)?))
}

/// Entry fact `r` with argument `i` named `name` and each other as `fact_at_call` names it:
/// with `result`, what a callee whose result argument `i` is would have to promise for it;
/// with a local's name, the test that local would have to pass.
fn fact_naming(
    r: &Require,
    params: &[&str],
    args: &[Expr],
    (i, name): (usize, &str),
) -> Option<String> {
    fact_with(r, params, |j| match j == i {
        true => Some(name.to_string()),
        false => user_place(args.get(j)?),
    })
}

/// Entry fact `r` over parameters `params`, each path's root parameter, by position, named
/// as `place` names it.
fn fact_with(
    r: &Require,
    params: &[&str],
    place: impl Fn(usize) -> Option<String>,
) -> Option<String> {
    let side = |t: &FactTerm| -> Option<FactTerm> {
        let Some((root, fields)) = t.path.split_first() else {
            return Some(t.clone());
        };
        let i = params.iter().position(|p| p == root)?;
        let mut path: Vec<String> = place(i)?.split('.').map(str::to_string).collect();
        path.extend(fields.iter().cloned());
        Some(FactTerm { path, ..t.clone() })
    };
    let r = Require {
        lhs: side(&r.lhs)?,
        rhs: side(&r.rhs)?,
        ..r.clone()
    };
    Some(crate::print::require_text(&r))
}

/// In a private function (`Ctx::entry_terms`): the function, where its header and body are, its
/// last written `requires` atom, whether it lies on a call cycle, and the terms that hold a
/// parameter's entry value throughout, each with its path as `requires` writes it.
pub(super) struct EntryTerms {
    function: String,
    header: Span,
    body: Span,
    after: Option<Span>,
    recursive: bool,
    terms: Vec<(Term, Vec<String>)>,
}

/// Whether `e` assigns or lends `&mut` a place rooted at local `name`: a callee may write what
/// it was lent, and past the call the place is a term again, no longer its entry value. A
/// `match` by `&mut` needs no test here: past it no fact names the place (R-OverflowFact), so
/// no site there asks for an entry fact of it.
fn writes_root(e: &Expr, name: &str) -> bool {
    let mut place: &Expr = match &e.kind {
        ExprKind::Assign(place, _) | ExprKind::Borrow(Mutability::Mut, place) => place,
        _ => return false,
    };
    loop {
        match &place.kind {
            ExprKind::Field(b, _) => place = b,
            ExprKind::Var(x) => return x == name,
            _ => return false,
        }
    }
}

/// Why `*x`, an integer behind borrow `x`, is no value facts name, and what to write instead.
fn behind_borrow(x: &str) -> String {
    format!(
        "no fact names `*{x}`, an integer read through a borrow (facts name a field read through one, as `p.len`, never the integer it points to): copy it into a local first (`let v = *{x};`), test that and use it, and store it back (`*{x} = …`)"
    )
}
