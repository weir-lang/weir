//! Integer and float operators (surface.md §8, §10): comparisons, bitwise and wrapping operators,
//! `!`, `-`, the trapping, proved or wrapping form of `+ - * / % << >>` on integers, deferred
//! while an operand is an unsuffixed literal, and the plain float built-ins on floats.

use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::{BinOp, Block, Builtin, CapArg, Expr, ExprKind, FloatOp, Lane, ProvedOp, Span};
use crate::syntax::{BitsOp, ConvertOp, IntTy, Ty};

use super::BodyLowerer;

/// An arithmetic operator whose Core form depends on its context: trapping under `Panic`,
/// checker-proved without one, or wrapping inside `wrapping { … }`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
}

impl Arith {
    /// The trapping built-in, under `Panic`.
    fn trapping(self) -> Builtin {
        match self {
            Arith::Add => Builtin::Add,
            Arith::Sub => Builtin::Sub,
            Arith::Mul => Builtin::Mul,
            Arith::Div => Builtin::Div,
            Arith::Rem => Builtin::Rem,
            Arith::Shl => Builtin::Shl,
            Arith::Shr => Builtin::Shr,
        }
    }

    /// The checker-proved built-in, which needs no `Panic`; `*` has none.
    fn proved(self) -> Option<Builtin> {
        let op = match self {
            Arith::Add => ProvedOp::Add,
            Arith::Sub => ProvedOp::Sub,
            Arith::Div => ProvedOp::Div,
            Arith::Rem => ProvedOp::Rem,
            Arith::Shl => ProvedOp::Shl,
            Arith::Shr => ProvedOp::Shr,
            Arith::Mul => return None,
        };
        Some(Builtin::Proved(op))
    }

    /// The wrapping operator; `/`, `%` and the shifts have none.
    fn wrapping(self) -> Option<BinOp> {
        match self {
            Arith::Add => Some(BinOp::WrapAdd),
            Arith::Sub => Some(BinOp::WrapSub),
            Arith::Mul => Some(BinOp::WrapMul),
            Arith::Div | Arith::Rem | Arith::Shl | Arith::Shr => None,
        }
    }

    /// The float built-in; the shifts have none.
    fn float(self) -> Option<FloatOp> {
        match self {
            Arith::Add => Some(FloatOp::Add),
            Arith::Sub => Some(FloatOp::Sub),
            Arith::Mul => Some(FloatOp::Mul),
            Arith::Div => Some(FloatOp::Div),
            Arith::Rem => Some(FloatOp::Rem),
            Arith::Shl | Arith::Shr => None,
        }
    }
}

/// How a surface binary operator lowers.
enum OpClass {
    /// `&&` (`and`) or `||`: a conditional.
    Logic { and: bool },
    /// `< > <= >= ==`, and `!=` as `==` negated.
    Cmp { core: BinOp, negated: bool },
    /// `+% -% *%`.
    Wrap(BinOp),
    /// `+| -| *|`: the `saturating_*` built-in (decision 4303).
    Sat(Builtin),
    /// `& | ^`: total on `Int` and fixed-width types, so no `Panic`, and allowed in `wrapping`.
    Bit(Builtin),
    /// `<< >>`: a shift past the width traps (or is proved in range), so not in `wrapping`.
    Shift(Arith),
    /// `+ - * / %`.
    Arith(Arith),
}

fn class(op: ast::BinOp) -> OpClass {
    match op {
        ast::BinOp::And => OpClass::Logic { and: true },
        ast::BinOp::Or => OpClass::Logic { and: false },
        ast::BinOp::Lt => OpClass::Cmp {
            core: BinOp::Lt,
            negated: false,
        },
        ast::BinOp::Gt => OpClass::Cmp {
            core: BinOp::Gt,
            negated: false,
        },
        ast::BinOp::Le => OpClass::Cmp {
            core: BinOp::Le,
            negated: false,
        },
        ast::BinOp::Ge => OpClass::Cmp {
            core: BinOp::Ge,
            negated: false,
        },
        ast::BinOp::Eq => OpClass::Cmp {
            core: BinOp::Eq,
            negated: false,
        },
        ast::BinOp::Ne => OpClass::Cmp {
            core: BinOp::Eq,
            negated: true,
        },
        ast::BinOp::WrapAdd => OpClass::Wrap(BinOp::WrapAdd),
        ast::BinOp::WrapSub => OpClass::Wrap(BinOp::WrapSub),
        ast::BinOp::WrapMul => OpClass::Wrap(BinOp::WrapMul),
        ast::BinOp::SatAdd => OpClass::Sat(Builtin::SaturatingAdd),
        ast::BinOp::SatSub => OpClass::Sat(Builtin::SaturatingSub),
        ast::BinOp::SatMul => OpClass::Sat(Builtin::SaturatingMul),
        ast::BinOp::BitAnd => OpClass::Bit(Builtin::BitAnd),
        ast::BinOp::BitOr => OpClass::Bit(Builtin::BitOr),
        ast::BinOp::BitXor => OpClass::Bit(Builtin::BitXor),
        ast::BinOp::Shl => OpClass::Shift(Arith::Shl),
        ast::BinOp::Shr => OpClass::Shift(Arith::Shr),
        ast::BinOp::Add => OpClass::Arith(Arith::Add),
        ast::BinOp::Sub => OpClass::Arith(Arith::Sub),
        ast::BinOp::Mul => OpClass::Arith(Arith::Mul),
        ast::BinOp::Div => OpClass::Arith(Arith::Div),
        ast::BinOp::Rem => OpClass::Arith(Arith::Rem),
    }
}

/// Whether `e` is a call of a `Simd::…` static form (`Simd::splat(n)`), whose vector type comes
/// from the expected one (surface.md §10).
fn vector_path(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::Call { callee, .. }
        if matches!(&callee.kind, ast::ExprKind::Path(p) if p.first().is_some_and(|id| id.name == "Simd")))
}

/// The operator `x op= e` applies (`None` for `=`).
pub(super) fn compound_op(op: ast::AssignOp) -> Option<ast::BinOp> {
    match op {
        ast::AssignOp::Set => None,
        ast::AssignOp::Add => Some(ast::BinOp::Add),
        ast::AssignOp::Sub => Some(ast::BinOp::Sub),
        ast::AssignOp::Mul => Some(ast::BinOp::Mul),
        ast::AssignOp::Div => Some(ast::BinOp::Div),
        ast::AssignOp::Rem => Some(ast::BinOp::Rem),
        ast::AssignOp::WrapAdd => Some(ast::BinOp::WrapAdd),
        ast::AssignOp::WrapSub => Some(ast::BinOp::WrapSub),
        ast::AssignOp::WrapMul => Some(ast::BinOp::WrapMul),
        ast::AssignOp::SatAdd => Some(ast::BinOp::SatAdd),
        ast::AssignOp::SatSub => Some(ast::BinOp::SatSub),
        ast::AssignOp::SatMul => Some(ast::BinOp::SatMul),
        ast::AssignOp::BitAnd => Some(ast::BinOp::BitAnd),
        ast::AssignOp::BitOr => Some(ast::BinOp::BitOr),
        ast::AssignOp::BitXor => Some(ast::BinOp::BitXor),
        ast::AssignOp::Shl => Some(ast::BinOp::Shl),
        ast::AssignOp::Shr => Some(ast::BinOp::Shr),
    }
}

/// The call of float built-in `op` on `args`.
fn float_call(op: FloatOp, args: Vec<Expr>) -> ExprKind {
    ExprKind::Call {
        callee: op.name().to_string(),
        targs: Vec::new(),
        caps: Vec::new(),
        args,
    }
}

/// Arithmetic `l op r` (`-a` as `0 - a`, `neg`) on an unsuffixed literal's type, whose Core form
/// depends on the type inference settles: `settle_deferred` replaces the placeholder node that
/// carries its operands once the body is lowered. `cap` is the `Panic` a checked op traps with
/// (`None` inside `wrapping { … }`). `lit` is `k` of a negated literal `-k`, which settles to
/// the constant on an integer type (decision 4302).
pub(super) struct Deferred {
    op: Arith,
    neg: bool,
    cap: Option<Result<CapArg, SurfaceError>>,
    lit: Option<u64>,
}

/// Whether evaluating `e`, a value read, does no more than answer: a literal, a place, or a
/// comparison of two, alone or in an `if`.
pub(super) fn quiet(e: &Expr) -> bool {
    let tail = |b: &Block| b.stmts.is_empty() && b.tail.as_deref().is_some_and(quiet);
    match &e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Field(b, _) => quiet(b),
        ExprKind::Deref(b, caps) => caps.is_empty() && quiet(b),
        ExprKind::Binary(_, a, b) => quiet(a) && quiet(b),
        ExprKind::If(c, t, f) => quiet(c) && tail(t) && tail(f),
        _ => e.is_literal(),
    }
}

impl BodyLowerer<'_> {
    /// The `Panic` an arithmetic operator at `span` traps with, unreported, or `None` inside
    /// `wrapping { … }`.
    fn arith_cap(&self, span: Span) -> Option<Result<CapArg, SurfaceError>> {
        (!self.wrapping).then(|| self.resolve_panic_cap_quiet(span))
    }

    /// The capabilities deferred arithmetic lowered from expression `from` on traps with: a
    /// closure body's, which its row holds.
    pub(super) fn deferred_caps_since(&self, from: u32) -> Vec<String> {
        (self.per.deferred.iter())
            .filter(|(id, _)| id.local >= from)
            .filter_map(|(_, d)| match &d.cap {
                Some(Ok(CapArg {
                    kind: crate::syntax::CapArgKind::Name(n),
                    ..
                })) => Some(n.clone()),
                _ => None,
            })
            .collect()
    }

    /// Arithmetic on an operand whose type is still an unsuffixed literal's: `placeholder`, of
    /// two operands, which `settle_deferred` completes once inference has settled the type.
    fn defer_arith(
        &mut self,
        (op, neg, lit): (Arith, bool, Option<u64>),
        placeholder: ExprKind,
        span: Span,
        ty: ITy,
    ) -> (Expr, ITy) {
        let cap = self.arith_cap(span);
        let out = self.mk(placeholder, span, ty.clone());
        self.per
            .deferred
            .insert(out.id, Deferred { op, neg, cap, lit });
        (out, ty)
    }

    /// The built-in and capability list of `op` outside `wrapping`: the trapping form under
    /// `Panic` when one is in scope, else the checker-proved form; a missing `Panic` is reported
    /// when `op` has no proved form (`*` also names the forms that need none), as on a vector,
    /// whose operations have none but a shift by one amount (systems.md §18.2).
    fn trapping_or_proved(
        &mut self,
        op: Arith,
        cap: Result<CapArg, SurfaceError>,
        fixed_width: bool,
        vector: bool,
    ) -> (Builtin, Vec<CapArg>) {
        match (cap, op.proved().filter(|_| !vector)) {
            (Ok(c), _) => (op.trapping(), vec![c]),
            (Err(_), Some(proved)) => (proved, Vec::new()),
            (Err(mut err), None) => {
                let forms = if vector && matches!(op, Arith::Shl | Arith::Shr) {
                    "a vector shift by a vector of amounts has no proved form; a shift by one amount of the lane type (`v >> 4`) needs no `Panic`"
                } else if vector {
                    "a vector operation has no proved form; `+%`, `-%`, `*%` and the `saturating_*` methods need no `Panic`"
                } else if fixed_width {
                    "`*%`, `saturating_mul` or `checked_mul` need no `Panic`"
                } else {
                    "`*%` needs no `Panic`"
                };
                err.msg.push_str(&format!("; {forms}"));
                self.push_missing(err, "Panic", None, &[], None);
                (op.trapping(), Vec::new())
            }
        }
    }

    /// The Core form of `l op r` (`neg`: the `0 - a` of `-a`) on `Int`, fixed-width or integer
    /// vector `ty`: the trapping or proved call under `cap`, or the wrapping operator inside
    /// `wrapping { … }` (`cap` is `None`).
    /// `Err` is the `S-Type` message.
    fn arith_form(
        &mut self,
        op: Arith,
        neg: bool,
        ty: &ITy,
        cap: Option<Result<CapArg, SurfaceError>>,
        operands: [Expr; 2],
    ) -> Result<ExprKind, String> {
        let (fixed_width, vector) = match ty {
            ITy::Int => (false, false),
            ITy::Fixed(it) if neg && !it.signed() => {
                return Err(format!("cannot negate unsigned integer type `{it}`"));
            }
            ITy::Fixed(_) => (true, false),
            ITy::Simd(..) if neg => {
                return Err("cannot negate a vector: subtract it from a splat".into());
            }
            ITy::Simd(..) if matches!(op, Arith::Div | Arith::Rem) => {
                return Err("a vector has no lane-wise `/` or `%`".into());
            }
            ITy::Simd(..) => (true, true),
            _ => unreachable!("arithmetic settles on `Int`, a fixed-width type or a vector"),
        };
        match cap {
            Some(cap) => {
                let [l, r] = operands;
                let (callee, caps) = self.trapping_or_proved(op, cap, fixed_width, vector);
                Ok(ExprKind::Call {
                    callee: callee.name().to_string(),
                    targs: Vec::new(),
                    caps,
                    args: vec![l, r],
                })
            }
            None => match op.wrapping() {
                Some(wop) => {
                    let [l, r] = operands;
                    Ok(ExprKind::Binary(wop, Box::new(l), Box::new(r)))
                }
                None => Err("`/` and `%` are not allowed inside `wrapping { … }`".into()),
            },
        }
    }

    /// `l op r` on `ty`, settled or deferred while `ty` is an unsuffixed integer literal's; the
    /// float built-in on a float type, whatever `wrapping` says (no float operation traps);
    /// `S-Type` on an unknown type or a non-numeric one.
    fn mk_arith(
        &mut self,
        op: Arith,
        neg: bool,
        operands: [Expr; 2],
        ty: ITy,
        span: Span,
    ) -> (Expr, ITy) {
        if self.is_float_lanes(&ty)
            && let Some(fop) = op.float()
        {
            let call = float_call(fop, Vec::from(operands));
            return self.typed(call, span, ty);
        }
        if self.infer.is_literal(&ty) {
            let [l, r] = operands;
            let placeholder = ExprKind::Binary(BinOp::WrapAdd, Box::new(l), Box::new(r));
            return self.defer_arith((op, neg, None), placeholder, span, ty);
        }
        match self.infer.shallow_resolve(&ty).clone() {
            ty @ (ITy::Int | ITy::Fixed(_) | ITy::Simd(_, Lane::Int(_))) => {
                let cap = self.arith_cap(span);
                match self.arith_form(op, neg, &ty, cap, operands) {
                    Ok(kind) => self.typed(kind, span, ty),
                    Err(msg) => {
                        self.err(SRule::Type, span, msg);
                        self.error_node(span)
                    }
                }
            }
            ITy::Var(_) => {
                let what = if neg { "`-`" } else { "arithmetic" };
                self.err(
                    SRule::Type,
                    span,
                    format!("operand type of {what} is unknown; annotate"),
                );
                self.error_node(span)
            }
            other if neg => {
                self.err(SRule::Type, span, format!("cannot negate `{other}`"));
                self.error_node(span)
            }
            // Core W reports W-Type on `+% -% *%` of other types.
            other => match op.wrapping() {
                Some(wop) => {
                    let [l, r] = operands;
                    self.typed(ExprKind::Binary(wop, Box::new(l), Box::new(r)), span, other)
                }
                None => {
                    self.err(SRule::Type, span, format!("cannot divide `{other}`"));
                    self.error_node(span)
                }
            },
        }
    }

    /// Rewrites a placeholder arithmetic node into the Core form its settled type takes.
    pub(super) fn settle_deferred(&mut self, e: &mut Expr, d: Deferred) {
        let operands = match std::mem::replace(&mut e.kind, ExprKind::Unit) {
            ExprKind::Binary(_, l, r) => [*l, *r],
            ExprKind::Call { args, .. } => args.try_into().expect("`0 - k` has two operands"),
            _ => unreachable!("a deferred arithmetic node is a placeholder of two operands"),
        };
        let ty = self.infer.resolve(self.ity(e.id));
        let form = match (d.lit, &ty) {
            (Some(k), ITy::Int | ITy::Fixed(_)) => self.int_const(-i128::from(k), &ty, e.span),
            _ => self.arith_form(d.op, d.neg, &ty, d.cap, operands),
        };
        match form {
            Ok(kind) => e.kind = kind,
            Err(msg) => {
                self.err(SRule::Type, e.span, msg);
                *self.ity_mut(e.id) = ITy::Error;
            }
        }
    }

    /// The Core W constant `v` of integer type `ty` (`Int` or a fixed-width type), performing
    /// nothing (decision 4302): a literal when `v ≥ 0`, else `sub_proved(0, k)` for `v = -k`, and
    /// the minimum `sub_proved(sub_proved(0, MAX), 1)`; each is a constant of the fact fragment
    /// (R-OverflowFact clause 2), as a literal is. `Err` is the `S-Type` message of a `v` outside
    /// `ty`'s range.
    pub(super) fn int_const(&mut self, v: i128, ty: &ITy, span: Span) -> Result<ExprKind, String> {
        let (min, max, name) = match ty {
            ITy::Int => (
                i128::from(i64::MIN),
                i128::from(i64::MAX),
                "Int".to_string(),
            ),
            ITy::Fixed(it) => (it.min_val(), it.max_val(), it.to_string()),
            _ => unreachable!("an integer constant has `Int` or a fixed-width type"),
        };
        if !(min..=max).contains(&v) {
            return Err(format!(
                "integer literal `{v}` is out of range for `{name}` ({min}..={max})"
            ));
        }
        let lit = |n: i128| match ty {
            ITy::Fixed(it) => ExprKind::IntLit(n as u64, Some(*it)),
            _ => ExprKind::Int(n as i64),
        };
        if v >= 0 {
            return Ok(lit(v));
        }
        let sub = |me: &mut Self, a: ExprKind, b: ExprKind| {
            let args = vec![me.mk(a, span, ty.clone()), me.mk(b, span, ty.clone())];
            ExprKind::Call {
                callee: Builtin::Proved(ProvedOp::Sub).name().to_string(),
                targs: Vec::new(),
                caps: Vec::new(),
                args,
            }
        };
        Ok(if v == min {
            let neg_max = sub(self, lit(0), lit(max));
            sub(self, neg_max, lit(1))
        } else {
            sub(self, lit(0), lit(-v))
        })
    }

    /// `T::MIN`, `T::MAX` and `T::BITS` of `Int` or a fixed-width type `T` (decision 4304):
    /// `int_const` of the bound, and `BITS` a `u32` literal, as Rust's are. `isize` and `usize`
    /// are as wide as the target's pointers, so their bounds are the expressions that compute
    /// them there, performing nothing: `usize::MAX` is `0usize -% 1usize`, `isize::MIN`
    /// `rotate_right(1isize, 1isize)`, `isize::MAX` its `bit_not`, and their `BITS` the
    /// `count_ones` of `usize::MAX` (`usize::MIN` is the literal `0usize`). `None` when the path
    /// names none of these (a type parameter named so included).
    pub(super) fn lower_int_bound(
        &mut self,
        ty_id: &ast::Ident,
        name: &ast::Ident,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        if self.tparams.contains(&ty_id.name) || !matches!(&*name.name, "MIN" | "MAX" | "BITS") {
            return None;
        }
        let ty = match &*ty_id.name {
            "Int" => ITy::Int,
            w => ITy::Fixed(IntTy::from_name(w)?),
        };
        let call = |callee: Builtin, targs: Vec<(Ty, Span)>, args: Vec<Expr>| ExprKind::Call {
            callee: callee.name().to_string(),
            targs,
            caps: Vec::new(),
            args,
        };
        let lit = |me: &mut Self, it: IntTy, n: u64| {
            me.mk(ExprKind::IntLit(n, Some(it)), span, ITy::Fixed(it))
        };
        let usize_max = |me: &mut Self| {
            let (zero, one) = (lit(me, IntTy::Usize, 0), lit(me, IntTy::Usize, 1));
            let kind = ExprKind::Binary(BinOp::WrapSub, Box::new(zero), Box::new(one));
            me.mk(kind, span, ITy::Fixed(IntTy::Usize))
        };
        let isize_min = |me: &mut Self| {
            let args = vec![lit(me, IntTy::Isize, 1), lit(me, IntTy::Isize, 1)];
            let kind = call(Builtin::Bits(BitsOp::RotateRight), Vec::new(), args);
            me.mk(kind, span, ITy::Fixed(IntTy::Isize))
        };
        let (kind, out) = match (&*name.name, &ty) {
            ("BITS", ITy::Fixed(IntTy::Isize | IntTy::Usize)) => {
                let max = usize_max(self);
                let ones = call(Builtin::Bits(BitsOp::CountOnes), Vec::new(), vec![max]);
                let ones = self.mk(ones, span, ITy::Fixed(IntTy::Usize));
                let targs = vec![
                    (Ty::Fixed(IntTy::Usize), span),
                    (Ty::Fixed(IntTy::U32), span),
                ];
                let wrap = call(Builtin::Convert(ConvertOp::Wrap), targs, vec![ones]);
                (wrap, ITy::Fixed(IntTy::U32))
            }
            ("BITS", ITy::Fixed(it)) => (
                ExprKind::IntLit(u64::from(it.bits()), Some(IntTy::U32)),
                ITy::Fixed(IntTy::U32),
            ),
            ("BITS", _) => (
                ExprKind::IntLit(64, Some(IntTy::U32)),
                ITy::Fixed(IntTy::U32),
            ),
            ("MAX", ITy::Fixed(IntTy::Usize)) => (usize_max(self).kind, ty),
            ("MIN", ITy::Fixed(IntTy::Isize)) => (isize_min(self).kind, ty),
            ("MAX", ITy::Fixed(IntTy::Isize)) => {
                let min = isize_min(self);
                (call(Builtin::BitNot, Vec::new(), vec![min]), ty)
            }
            (bound, _) => {
                let v = match (bound, &ty) {
                    ("MIN", ITy::Fixed(it)) => it.min_val(),
                    ("MAX", ITy::Fixed(it)) => it.max_val(),
                    ("MIN", _) => i128::from(i64::MIN),
                    _ => i128::from(i64::MAX),
                };
                let kind = self
                    .int_const(v, &ty, span)
                    .expect("a type's bound is in its range");
                (kind, ty)
            }
        };
        self.unify_expected(expected, &out);
        Some(self.typed(kind, span, out))
    }

    /// `!a`: `bit_not(a)` on an integer, `if a { false } else { true }` on `Bool`.
    pub(super) fn lower_not(
        &mut self,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (inner_expr, inner_ty) = self.lower_expr(inner, expected);
        let is_int = matches!(
            self.infer.shallow_resolve(&inner_ty),
            ITy::Int | ITy::Fixed(_) | ITy::Simd(_, Lane::Int(_))
        ) || self.infer.is_literal(&inner_ty);
        if is_int {
            self.unify_expected(expected, &inner_ty);
            let call = ExprKind::Call {
                callee: Builtin::BitNot.name().to_string(),
                targs: Vec::new(),
                caps: Vec::new(),
                args: vec![inner_expr],
            };
            return self.typed(call, span, inner_ty);
        }
        self.infer.unify(&ITy::Bool, &inner_ty);
        let negated = self.negate(inner_expr, span);
        (negated, ITy::Bool)
    }

    /// `-a`: `fneg(a)` on a float, else `0 - a` with the arithmetic of `a`'s type, which must be
    /// signed. `-k` of an integer literal `k` is the constant `-k` (`int_const`), checked against
    /// its type's range as one literal, so `-128i8` is an `i8` (decision 4302).
    pub(super) fn lower_neg(
        &mut self,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (inner_expr, inner_ty) = self.lower_expr(inner, expected);
        self.unify_expected(expected, &inner_ty);
        if self.is_float_lanes(&inner_ty) {
            let call = float_call(FloatOp::Neg, vec![inner_expr]);
            return self.typed(call, span, inner_ty);
        }
        if let ast::ExprKind::Int(k, _) = inner.kind {
            if self.infer.is_literal(&inner_ty) {
                // A constant (`Expr::is_constant`) before its type is known, as `k` is.
                let zero = self.mk(ExprKind::Int(0), span, inner_ty.clone());
                let placeholder = ExprKind::Call {
                    callee: Builtin::Proved(ProvedOp::Sub).name().to_string(),
                    targs: Vec::new(),
                    caps: Vec::new(),
                    args: vec![zero, inner_expr],
                };
                return self.defer_arith((Arith::Sub, true, Some(k)), placeholder, span, inner_ty);
            }
            let ty = self.infer.shallow_resolve(&inner_ty).clone();
            if let ITy::Int | ITy::Fixed(_) = ty {
                return match self.int_const(-i128::from(k), &ty, span) {
                    Ok(kind) => self.typed(kind, span, ty),
                    Err(msg) => {
                        self.err(SRule::Type, span, msg);
                        self.error_node(span)
                    }
                };
            }
        }
        let zero = self.mk(ExprKind::Int(0), span, inner_ty.clone());
        self.mk_arith(Arith::Sub, true, [zero, inner_expr], inner_ty, span)
    }

    pub(super) fn lower_binary(
        &mut self,
        op: ast::BinOp,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        match class(op) {
            OpClass::Logic { and } => {
                // `a && b` -> `if a { b } else { false }`; `a || b` -> `if a { true } else { b }`
                let (l_expr, l_ty) = self.lower_expr(lhs, Some(&ITy::Bool));
                self.infer.unify(&ITy::Bool, &l_ty);
                let (r_expr, r_ty) = self.lower_scoped(rhs, Some(&ITy::Bool));
                self.infer.unify(&ITy::Bool, &r_ty);
                let (then_b, else_b) = if and {
                    let rb = self.mk_block(Vec::new(), Some(Box::new(r_expr)), rhs.span, rhs.span);
                    (rb, self.bool_block(false, span))
                } else {
                    let tb = self.bool_block(true, span);
                    let rb = self.mk_block(Vec::new(), Some(Box::new(r_expr)), rhs.span, rhs.span);
                    (tb, rb)
                };
                self.unify_expected(expected, &ITy::Bool);
                let kind = ExprKind::If(Box::new(l_expr), then_b, else_b);
                self.typed(kind, span, ITy::Bool)
            }
            OpClass::Cmp { core, negated } => {
                let (l_expr, r_expr, op_ty) = self.lower_arith_operands(lhs, rhs, None);
                // A vector comparison is lane by lane, so it gives a `Mask`, not a `Bool`.
                if self.is_vector(&op_ty) {
                    let (text, method) = super::simd::compare_method(op);
                    let msg = format!(
                        "`{text}` on vectors has no `Bool` to give: `a.{method}(b)` gives a `Mask` of the lanes"
                    );
                    self.err(SRule::Type, span, msg);
                    return self.error_node(span);
                }
                self.unify_expected(expected, &ITy::Bool);
                let written = Some([lhs, rhs]);
                self.lower_comparison(op, core, negated, written, [l_expr, r_expr], &op_ty, span)
            }
            OpClass::Wrap(core) => {
                let (l_expr, r_expr, op_ty) = self.lower_arith_operands(lhs, rhs, expected);
                let kind = ExprKind::Binary(core, Box::new(l_expr), Box::new(r_expr));
                self.typed(kind, span, op_ty)
            }
            OpClass::Sat(builtin) => {
                let (l_expr, r_expr, op_ty) = self.lower_arith_operands(lhs, rhs, expected);
                let integer = self.infer.is_literal(&op_ty)
                    || matches!(
                        self.infer.shallow_resolve(&op_ty),
                        ITy::Int | ITy::Fixed(_) | ITy::Simd(_, Lane::Int(_)) | ITy::Error
                    );
                if !integer {
                    let text = match builtin {
                        Builtin::SaturatingAdd => "+|",
                        Builtin::SaturatingSub => "-|",
                        _ => "*|",
                    };
                    let msg = if self.is_float_lanes(&op_ty) {
                        format!(
                            "`{text}` saturates at an integer type's bounds; float arithmetic never traps, so a float takes `+`, `-` or `*`"
                        )
                    } else {
                        format!(
                            "`{text}` saturates at an integer type's bounds, and `{}` is none: it takes `Int`, a fixed-width integer or a vector of them",
                            self.infer.resolve(&op_ty)
                        )
                    };
                    self.err(SRule::Type, span, msg);
                    return self.error_node(span);
                }
                let call = ExprKind::Call {
                    callee: builtin.name().to_string(),
                    targs: Vec::new(),
                    caps: Vec::new(),
                    args: vec![l_expr, r_expr],
                };
                self.typed(call, span, op_ty)
            }
            OpClass::Bit(builtin) => {
                let (l_expr, r_expr, op_ty) = self.lower_arith_operands(lhs, rhs, expected);
                let tys = [&l_expr, &r_expr].map(|e| self.infer.resolve(self.ity(e.id)));
                if tys.contains(&ITy::Bool) {
                    // An operand that never returns fits any type.
                    if tys.iter().all(|t| matches!(t, ITy::Bool | ITy::Never)) {
                        return self.lower_bool_bits(op, l_expr, r_expr, rhs.span, span);
                    }
                    // An operand in error is no mismatch.
                    if !tys.contains(&ITy::Error) {
                        let [l, r] = tys.map(|t| {
                            let t = self.infer.literal_default(&t).unwrap_or(t);
                            self.infer.zonk_lossy(&t)
                        });
                        let msg = format!(
                            "`|`, `&` and `^` take two `Bool`s or two integers of one type: the left is `{l}`, the right `{r}`"
                        );
                        self.err(SRule::Type, span, msg);
                    }
                    return self.error_node(span);
                }
                let open = matches!(self.infer.shallow_resolve(&op_ty), ITy::Var(_))
                    && !self.infer.is_literal(&op_ty);
                let r_expr = match open {
                    true => self.bits_operand(op, r_expr, &op_ty, rhs.span),
                    false => r_expr,
                };
                let call = ExprKind::Call {
                    callee: builtin.name().to_string(),
                    targs: Vec::new(),
                    caps: Vec::new(),
                    args: vec![l_expr, r_expr],
                };
                let out = self.typed(call, span, op_ty);
                if open {
                    self.per.deferred_bits.insert(out.0.id, op);
                }
                out
            }
            OpClass::Shift(op) => {
                // The amount has the left operand's type, or on a vector its lane type too.
                let mut es = Vec::with_capacity(2);
                let op_ty = self.lower_shared_operands(&[lhs], expected, &mut es);
                let (r_expr, one) = self.shift_amount(rhs, &op_ty, true);
                let l_expr = es.pop().expect("an operand");
                if self.wrapping {
                    self.err(
                        SRule::Type,
                        span,
                        "`<<` and `>>` are not allowed inside `wrapping { … }`",
                    );
                    return self.error_node(span);
                }
                let cap = self.resolve_panic_cap_quiet(span);
                let vector = self.is_vector(&op_ty);
                let operands = [l_expr, r_expr];
                // One amount for every lane has the proved form; one per lane has none.
                let (builtin, caps) = self.trapping_or_proved(op, cap, true, vector && !one);
                let call = ExprKind::Call {
                    callee: builtin.name().to_string(),
                    targs: Vec::new(),
                    caps,
                    args: Vec::from(operands),
                };
                self.typed(call, span, op_ty)
            }
            OpClass::Arith(op) => {
                let (l_expr, r_expr, op_ty) = self.lower_arith_operands(lhs, rhs, expected);
                self.mk_arith(op, false, [l_expr, r_expr], op_ty, span)
            }
        }
    }

    /// `l | r`, `l & r` and `l ^ r` of two `Bool`s, both always evaluated, as Rust's
    /// (`bool_bits`).
    fn lower_bool_bits(
        &mut self,
        op: ast::BinOp,
        l: Expr,
        r: Expr,
        r_at: Span,
        span: Span,
    ) -> (Expr, ITy) {
        let r = self.bits_operand(op, r, &ITy::Bool, r_at);
        let kind = self.bool_bits(op, l, r, span);
        self.typed(kind, span, ITy::Bool)
    }

    /// The right operand `r` of `op` as one `bool_bits` may leave unevaluated, or read twice, any
    /// other bound before the statement.
    fn bits_operand(&mut self, op: ast::BinOp, r: Expr, ty: &ITy, at: Span) -> Expr {
        match op {
            ast::BinOp::BitXor if !matches!(r.kind, ExprKind::Var(_) | ExprKind::Bool(_)) => {
                self.bind_value_temp(r, ty, at)
            }
            _ if quiet(&r) => r,
            // A `Gen`'s node, whose read checks its generation.
            _ if r.is_place() => self.bind_value_temp(r, ty, at),
            _ => self.hoist_borrowed_temp(r, ty, at),
        }
    }

    /// `op` on `Bool`s: `if l { true } else { r }` for `|`, `if l { r } else { false }` for `&`,
    /// `if l { !r } else { r }` for `^`, `r` from `bits_operand`.
    pub(super) fn bool_bits(&mut self, op: ast::BinOp, l: Expr, r: Expr, span: Span) -> ExprKind {
        let at = r.span;
        let tail = |bl: &mut Self, e: Expr| bl.mk_block(Vec::new(), Some(Box::new(e)), at, at);
        let (then_b, else_b) = match op {
            ast::BinOp::BitOr => (self.bool_block(true, span), tail(self, r)),
            ast::BinOp::BitAnd => (tail(self, r), self.bool_block(false, span)),
            _ => {
                let again = self.mk(r.kind.clone(), at, ITy::Bool);
                let not = self.negate(again, span);
                (tail(self, not), tail(self, r))
            }
        };
        ExprKind::If(Box::new(l), then_b, else_b)
    }

    /// Infers operand types for binary arithmetic/comparison where an unsuffixed integer literal on
    /// the left can take the fixed-width type of the right operand.
    pub(super) fn lower_arith_operands(
        &mut self,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        expected: Option<&ITy>,
    ) -> (Expr, Expr, ITy) {
        let mut es = Vec::with_capacity(2);
        let ty = self.lower_shared_operands(&[lhs, rhs], expected, &mut es);
        let r = es.pop().expect("two operands");
        (es.pop().expect("two operands"), r, ty)
    }

    /// The amount `k` of a shift of a `t`: beside a scalar `t`, `t`'s type or any unsigned
    /// fixed-width type (decision 9422), typed on its own so its literals take the type of the
    /// rest of `k` (`x << (64 - s)` with `s: usize` is a `usize` amount), an amount of literals
    /// alone taking `t`'s; beside a vector `t`, one amount of its lane type for every lane (an
    /// unsuffixed literal takes it), or with `per_lane` a vector of type `t`, one amount per
    /// lane. Returns it and whether it is one amount for every lane of a vector.
    pub(super) fn shift_amount(&mut self, k: &ast::Expr, t: &ITy, per_lane: bool) -> (Expr, bool) {
        let Some(lane) = self.lane_ty(t) else {
            let (e, kt) = self.lower_expr(k, None);
            if !matches!(self.infer.shallow_resolve(&kt), ITy::Fixed(it) if !it.signed()) {
                self.infer.unify(t, &kt);
            }
            return (e, false);
        };
        // A `Simd::…` static form takes its vector type from the expected one (§10); anything
        // else types itself, so a scalar amount is not pushed toward the vector type.
        let exp = vector_path(k).then(|| t.clone());
        let (e, kt) = self.lower_expr(k, exp.as_ref());
        if per_lane && self.is_vector(&kt) {
            self.infer.unify(t, &kt);
            return (e, false);
        }
        self.infer.unify(&lane, &kt);
        (e, true)
    }

    /// Operands of one type, lowered into `out`, and that type: each takes an earlier one's
    /// numeric type, else the expected one, else a later one's evident one (`peek_num_ty`), so an
    /// unsuffixed literal takes the fixed width of the operands beside it.
    pub(super) fn lower_shared_operands(
        &mut self,
        ops: &[&ast::Expr],
        expected: Option<&ITy>,
        out: &mut Vec<Expr>,
    ) -> ITy {
        let hint = match expected.and_then(|t| self.num_ty(t)) {
            None => ops.iter().skip(1).find_map(|e| self.peek_num_ty(e)),
            arith_exp => arith_exp,
        };
        let mut ty: Option<ITy> = None;
        for e in ops {
            let exp = ty
                .as_ref()
                .and_then(|t| self.num_ty(t))
                .or_else(|| hint.clone());
            let (e, t) = self.lower_expr(e, exp.as_ref());
            if let Some(first) = &ty {
                self.infer.unify(first, &t);
            } else {
                ty = Some(t);
            }
            out.push(e);
        }
        let ty = self.infer.resolve(&ty.expect("an operand"));
        self.unify_expected(expected, &ty);
        self.infer.resolve(&ty)
    }

    /// Peeks at an expression to see if it has an obvious numeric type (`Fixed(it)`, `Int`, a
    /// float type), so `1 + x` where `x: u8` types `1` as `u8`.
    fn peek_num_ty(&self, e: &ast::Expr) -> Option<ITy> {
        match &e.kind {
            ast::ExprKind::Int(_, Some(it)) => Some(ITy::Fixed(*it)),
            ast::ExprKind::Float(_, Some(ft)) => Some(ITy::Float(*ft)),
            ast::ExprKind::Name(id) => self.num_ty(&self.local(&id.name)?.ty),
            ast::ExprKind::Binary(op, l, r)
                if !matches!(class(*op), OpClass::Logic { .. } | OpClass::Cmp { .. }) =>
            {
                self.peek_num_ty(l).or_else(|| self.peek_num_ty(r))
            }
            ast::ExprKind::Unary(ast::UnOp::Neg, x) => self.peek_num_ty(x),
            _ => None,
        }
    }

    /// `t`, when it resolves to `Int`, a fixed-width type or a float type.
    fn num_ty(&self, t: &ITy) -> Option<ITy> {
        match self.infer.shallow_resolve(t) {
            t @ (ITy::Int | ITy::Fixed(_) | ITy::Float(_) | ITy::Simd(..)) => Some(t.clone()),
            _ => None,
        }
    }
}
