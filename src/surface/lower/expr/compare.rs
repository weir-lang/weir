//! Comparison operators (surface.md §5, decision 4294): Core W's on numbers and `char`, through
//! references; `==` and `!=` inline on `Bool`; on any other type `std::cmp`'s `Eq::eq` for `==`
//! and `!=`, and a test of its `Ord::cmp` against `Order`'s variants for `<`, `<=`, `>`, `>=`.

use super::BodyLowerer;
use super::apply::LoweredRecv;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::surface::{EditFix, SRule};
use crate::syntax::{
    BinOp, Expr, ExprKind, MatchArm, MatchMode, Mutability, Span, Stmt, VariantPat,
};

/// The Core W names of `std::cmp`'s traits and of its `Order`.
const EQ: &str = "Eq__std__cmp";
pub(super) const ORD: &str = "Ord__std__cmp";
const ORDER: &str = "Order__std__cmp";

/// What two operands of one type compare as, `depth` the borrows above the compared type.
enum Compared {
    /// Core W's comparison of the operands read through `depth` borrows: numbers, and `char`s
    /// by scalar value (R-Char).
    Number(usize),
    /// `Bool`, read through `depth` borrows.
    Bool(usize),
    /// `std::cmp`'s impl for `Self`, each operand passed as a `&Self`.
    Trait { self_ty: ITy, depth: usize },
    /// A type inference has not settled (or an error): Core W's comparison judges it.
    Open,
}

/// Whether `e` is a number, `char` or `Bool` literal.
fn is_literal(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Int(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Char(_)
            | ExprKind::Bool(_)
    )
}

/// The edit that reads what `e` points to through `depth` borrows: `*x`, or `*(a ?? b)` where a
/// `*` before `e` would take less than the whole of it.
pub(super) fn read_through(e: &ast::Expr, depth: usize, title: &str) -> EditFix {
    let stars = "*".repeat(depth);
    let point = |at: u32| Span {
        lo: at,
        hi: at,
        ..e.span
    };
    let binds_tight = match &e.kind {
        // `__` is in no name a program writes: this one holds an operand of elaboration's.
        ast::ExprKind::Name(id) => !id.name.contains("__"),
        ast::ExprKind::Path(_)
        | ast::ExprKind::Field(..)
        | ast::ExprKind::Index { .. }
        | ast::ExprKind::Call { .. }
        | ast::ExprKind::MethodCall { .. }
        | ast::ExprKind::Try(_)
        | ast::ExprKind::Borrow(..)
        | ast::ExprKind::Unary(ast::UnOp::Deref, _) => true,
        _ => false,
    };
    let edits = match binds_tight {
        true => vec![(point(e.span.lo), stars)],
        false => vec![
            (point(e.span.lo), format!("{stars}(")),
            (point(e.span.hi), ")".to_string()),
        ],
    };
    EditFix {
        title: title.to_string(),
        applicable: true,
        edits,
    }
}

/// How the surface writes comparison operator `op`.
fn op_text(op: ast::BinOp) -> &'static str {
    match op {
        ast::BinOp::Lt => "<",
        ast::BinOp::Gt => ">",
        ast::BinOp::Le => "<=",
        ast::BinOp::Ge => ">=",
        ast::BinOp::Eq => "==",
        _ => "!=",
    }
}

impl BodyLowerer<'_> {
    /// `l op r` (`core` the Core W operator, `negated` for `!=`) on operands of one type
    /// `op_ty`, which `lower_arith_operands` lowered from `written`; none
    /// for a string pattern's test, whose types are known to agree.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_comparison(
        &mut self,
        op: ast::BinOp,
        core: BinOp,
        negated: bool,
        written: Option<[&ast::Expr; 2]>,
        [l, r]: [Expr; 2],
        op_ty: &ITy,
        span: Span,
    ) -> (Expr, ITy) {
        let r_ty = self.infer.resolve(self.ity(r.id));
        let compared = self.compared(op_ty);
        // Operands of two types: Core W reports a number against anything else and a `Bool` it
        // tests for equality, the surface a value it compares through `std::cmp` (a `Bool` it
        // orders among them), before naming the trait: a literal operand makes the comparison
        // one std's reach (`lazy::builtin_comparison`) took no `std::cmp` for.
        let through_std = match compared {
            Compared::Trait { .. } => true,
            Compared::Bool(_) => !matches!(op, ast::BinOp::Eq | ast::BinOp::Ne),
            Compared::Number(_) | Compared::Open => false,
        };
        if through_std && !self.infer.unify(op_ty, &r_ty) {
            let r_ty = self.infer.literal_default(&r_ty).unwrap_or(r_ty);
            let msg = format!(
                "`{}` compares two values of one type: the left is `{}`, the right `{}`",
                op_text(op),
                self.infer.zonk_lossy(op_ty),
                self.infer.zonk_lossy(&r_ty),
            );
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        // `x > 1` with `x: &Int`: a comparison goes through the borrows of both sides alike, and
        // a literal has none.
        // A `-1` is settled later: it is known by its text.
        let negative = |e: &ast::Expr| {
            matches!(&e.kind, ast::ExprKind::Unary(ast::UnOp::Neg, n)
                if matches!(n.kind, ast::ExprKind::Int(..) | ast::ExprKind::Float(..)))
        };
        let literal = |e: &Expr, k: usize| is_literal(e) || written.is_some_and(|w| negative(w[k]));
        let beside_literal = match (written, literal(&l, 0), literal(&r, 1)) {
            (Some([lhs, _]), false, true) => Some((lhs, op_ty)),
            (Some([_, rhs]), true, false) => Some((rhs, &r_ty)),
            _ => None,
        };
        if let Some((borrowed, ty)) = beside_literal
            && let Compared::Number(depth @ 1..) | Compared::Bool(depth @ 1..) = self.compared(ty)
        {
            let stars = "*".repeat(depth);
            let msg = format!(
                "`{}` compares two values of one type, and here a literal with a `{}`: write `{stars}` before the borrow, for what it points to",
                op_text(op),
                self.infer.zonk_lossy(ty),
            );
            let fix = read_through(borrowed, depth, "compare what it points to");
            // The middle operand of `0 <= x < 10` is one mistake in two comparisons.
            let told = (self.errors.iter())
                .any(|e| (e.fix.as_ref()).is_some_and(|f| f.edits == fix.edits));
            if !told {
                self.err_fix(SRule::Type, span, msg, fix);
            }
            return self.error_node(span);
        }
        // The temporaries the operands are bound to, in order.
        let mut stmts = Vec::new();
        let test = match compared {
            Compared::Open => self.mk(
                ExprKind::Binary(core, Box::new(l), Box::new(r)),
                span,
                ITy::Bool,
            ),
            Compared::Number(depth) => {
                let [l, r] = self.read_operands([l, r], depth, &mut stmts);
                self.mk(
                    ExprKind::Binary(core, Box::new(l), Box::new(r)),
                    span,
                    ITy::Bool,
                )
            }
            Compared::Bool(depth) if op == ast::BinOp::Eq || op == ast::BinOp::Ne => {
                // `a == b` -> `{ let __bN = a; let __bM = b; if __bN { __bM } else { !__bM } }`
                let [l, r] = self.read_operands([l, r], depth, &mut stmts);
                let l = self.bind_temp(l, ITy::Bool, &mut stmts);
                let r = self.bind_temp(r, ITy::Bool, &mut stmts);
                let r2 = self.mk(r.kind.clone(), span, ITy::Bool);
                let not_r = self.negate(r2, span);
                let then_b = self.mk_block(Vec::new(), Some(Box::new(r)), span, span);
                let else_b = self.mk_block(Vec::new(), Some(Box::new(not_r)), span, span);
                self.mk(ExprKind::If(Box::new(l), then_b, else_b), span, ITy::Bool)
            }
            Compared::Bool(depth) => {
                let ordered = self.std_compare(op, [l, r], ITy::Bool, depth, &mut stmts, span);
                let Some(e) = ordered else {
                    return self.error_node(span);
                };
                e
            }
            Compared::Trait { self_ty, depth } => {
                let ordered = self.std_compare(op, [l, r], self_ty, depth, &mut stmts, span);
                let Some(e) = ordered else {
                    return self.error_node(span);
                };
                e
            }
        };
        let test = if stmts.is_empty() {
            test
        } else {
            let block = self.mk_block(stmts, Some(Box::new(test)), span, span);
            self.mk(ExprKind::Block(block), span, ITy::Bool)
        };
        // `a != b` -> `if a == b { false } else { true }`
        let out = if negated {
            self.negate(test, span)
        } else {
            test
        };
        (out, ITy::Bool)
    }

    /// What operands of type `ty` compare as: through every borrow, but that a shared borrow of
    /// an unsized view (`&[T]`, a byte view among them) is itself the type `std::cmp`'s impls
    /// are for (decision 4033), and a `&mut` one compares as that shared borrow.
    fn compared(&self, ty: &ITy) -> Compared {
        let mut cur = self.infer.shallow_resolve(ty).clone();
        let mut depth = 0;
        loop {
            if self.infer.is_literal(&cur) || self.is_float(&cur) {
                return Compared::Number(depth);
            }
            match cur {
                ITy::Borrow(_, inner, _) => {
                    let inner = self.infer.shallow_resolve(&inner).clone();
                    if matches!(inner, ITy::Slice(_)) {
                        let self_ty = ITy::Borrow(Mutability::Shared, Box::new(inner), None);
                        return Compared::Trait { self_ty, depth };
                    }
                    cur = inner;
                    depth += 1;
                }
                ITy::Int | ITy::Fixed(_) | ITy::Char => return Compared::Number(depth),
                ITy::Bool => return Compared::Bool(depth),
                ITy::Var(_) | ITy::Error | ITy::Never => return Compared::Open,
                self_ty => return Compared::Trait { self_ty, depth },
            }
        }
    }

    /// `*…*e`: `e` read through `n` borrows; `*&x` is `x`, and a borrow that is no place is
    /// bound to a temporary of `stmts` first.
    pub(super) fn deref_n(&mut self, mut e: Expr, n: usize, stmts: &mut Vec<Stmt>) -> Expr {
        for _ in 0..n {
            if let ExprKind::Borrow(_, inner) = e.kind {
                e = *inner;
                continue;
            }
            let ty = self.infer.resolve(self.ity(e.id));
            if !self.is_local_place(&e) {
                e = self.bind_temp(e, ty.clone(), stmts);
            }
            let inner = self.deref_ty(&ty);
            let at = e.span;
            e = self.mk(ExprKind::Deref(Box::new(e), Vec::new()), at, inner);
        }
        e
    }

    /// Both operands read through `depth` borrows (`deref_n`), each that is neither a place nor
    /// a borrow (whose `*&x` is `x`) bound to a temporary of `stmts` first, and the left one
    /// too when the right one is, so they are evaluated in order.
    fn read_operands(
        &mut self,
        [l, r]: [Expr; 2],
        depth: usize,
        stmts: &mut Vec<Stmt>,
    ) -> [Expr; 2] {
        if depth == 0 {
            return [l, r];
        }
        let needs =
            |s: &Self, e: &Expr| !s.is_local_place(e) && !matches!(e.kind, ExprKind::Borrow(..));
        let r_bind = needs(self, &r);
        let l_bind = needs(self, &l) || (r_bind && !self.is_local_place(&l));
        let [l, r] = [(l, l_bind), (r, r_bind)].map(|(e, bind)| {
            let e = if bind {
                let ty = self.infer.resolve(self.ity(e.id));
                self.bind_temp(e, ty, stmts)
            } else {
                e
            };
            self.deref_n(e, depth, stmts)
        });
        [l, r]
    }

    /// `__bN`, a temporary of `stmts` bound to `e` of type `ty`.
    pub(super) fn bind_temp(&mut self, e: Expr, ty: ITy, stmts: &mut Vec<Stmt>) -> Expr {
        let span = e.span;
        self.next_b += 1;
        let name = format!("__b{}", self.next_b);
        stmts.push(Stmt::Let {
            name: name.clone(),
            ty: None,
            ty_span: Span::default(),
            span,
            init: e,
        });
        self.mk(ExprKind::Var(name), span, ty)
    }

    /// `l op r` through `std::cmp` at `Self = self_ty`, the operands `depth` borrows above it:
    /// `Eq::eq(&l, &r)`, a place borrowed where it is and any other operand bound to a
    /// temporary of `stmts` first, in order; `<` and the rest test `Ord::cmp` against `Order`'s
    /// variants. Two `&[T]` have `std::cmp`'s impl where `T` names no type parameter; else, and
    /// where a capability in scope serves `T`, they are compared by that of `T`, as slices of it
    /// (`Eq::eq_slice`, `Ord::cmp_slice`), so generic code needs no more than `T`'s bound. `None`
    /// once `S-Type` is reported: `Self`, or `T`, has no impl.
    #[allow(clippy::too_many_arguments)]
    fn std_compare(
        &mut self,
        op: ast::BinOp,
        [l, r]: [Expr; 2],
        self_ty: ITy,
        depth: usize,
        stmts: &mut Vec<Stmt>,
        span: Span,
    ) -> Option<Expr> {
        let eq = matches!(op, ast::BinOp::Eq | ast::BinOp::Ne);
        let tr = if eq { EQ } else { ORD };
        let elem = match &self_ty {
            ITy::Borrow(_, s, _) => match self.infer.shallow_resolve(s) {
                ITy::Slice(t) => Some((**t).clone()),
                _ => None,
            },
            _ => None,
        };
        let by = elem.as_ref().unwrap_or(&self_ty).clone();
        if !self.trait_resolves(tr, &by, span) {
            let float = matches!(
                (elem.as_ref()).map(|t| self.infer.shallow_resolve(t)),
                Some(ITy::Float(_))
            );
            let msg = match float {
                true => format!(
                    "`{0}` on two slices compares their elements by the impl of `{1}` for the element type, which a float has none of, though `{0}` takes two of them: compare the lengths, then the elements in a loop, `for x in a, y in b {{ … }}`",
                    op_text(op),
                    if eq { "Eq" } else { "Ord" }
                ),
                false => self.missing_impl(op, &by, tr, span),
            };
            self.err(SRule::Type, span, msg);
            return None;
        }
        let by_elements = elem.is_some_and(|t| {
            self.infer.resolve(&t).names_param(&|_| true) || self.trait_in_scope(tr, &t, span)
        });
        // A later operand bound before the comparison binds an earlier one too, in order.
        let r_bind = self.needs_temp(&r, depth);
        let l_bind = self.needs_temp(&l, depth) || (r_bind && !self.is_local_place(&l));
        let l = self.cmp_operand(l, &self_ty, depth, l_bind, stmts);
        let r = self.cmp_operand(r, &self_ty, depth, r_bind, stmts);
        let ret = if eq {
            ITy::Bool
        } else {
            ITy::Named(ORDER.to_string(), None, Vec::new())
        };
        let method = |name: &str| ast::Ident {
            name: name.to_string(),
            span,
        };
        let call = if by_elements {
            let args = [l, r].map(|e| {
                let view = self.deref_n(e, 1, stmts);
                self.lowered_ast(view)
            });
            let m = method(if eq { "eq_slice" } else { "cmp_slice" });
            let p = (self.env.decls.provided(&m.name).into_iter().flatten())
                .find(|p| p.trait_ == tr)
                .expect("`std::cmp` provides it")
                .clone();
            self.lower_provided_call(&p, &by, None, &m, None, &args, span, Some(&ret))
                .0
        } else {
            let ref_ty = ITy::Borrow(Mutability::Shared, Box::new(self_ty.clone()), None);
            let recv = LoweredRecv {
                expr: l,
                ty: ref_ty,
                ref_depth: 1,
            };
            let recv_ast = ast::Expr {
                kind: ast::ExprKind::Unit,
                span,
            };
            let method = method(if eq { "eq" } else { "cmp" });
            let arg = self.lowered_ast(r);
            self.lower_trait_call(
                &[tr.to_string()],
                &self_ty,
                Some((&recv_ast, recv)),
                &method,
                None,
                &[arg],
                span,
                Some(&ret),
            )?
            .0
        };
        if eq {
            return Some(call);
        }
        // `a < b` -> `match cmp(&a, &b) { Less => true, Equal | Greater => false }`
        let holds: &[&str] = match op {
            ast::BinOp::Lt => &["Less"],
            ast::BinOp::Le => &["Less", "Equal"],
            ast::BinOp::Gt => &["Greater"],
            _ => &["Equal", "Greater"],
        };
        let (yes, no): (Vec<&str>, Vec<&str>) = ["Less", "Equal", "Greater"]
            .into_iter()
            .partition(|v| holds.contains(v));
        let arms = [(yes, true), (no, false)].map(|(vs, b)| {
            let pats = (vs.into_iter())
                .map(|v| VariantPat {
                    variant: (self.env.decls.variant_core(ORDER, v))
                        .unwrap_or(v)
                        .to_string(),
                    variant_span: span,
                    binders: Vec::new(),
                    has_parens: false,
                })
                .collect();
            let body = self.mk(ExprKind::Bool(b), span, ITy::Bool);
            MatchArm { pats, body, span }
        });
        let kind = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: Box::new(call),
            arms: Vec::from(arms),
        };
        Some(self.mk(kind, span, ITy::Bool))
    }

    /// Whether operand `e`, `depth` borrows above the compared type, is bound to a temporary
    /// before the comparison: a value that is no place and that the comparison borrows (`depth`
    /// 0), dereferences (more than one borrow) or reborrows (a `&mut`). A `&T` value is passed
    /// as it is, as a method's receiver is.
    fn needs_temp(&self, e: &Expr, depth: usize) -> bool {
        if self.is_local_place(e) {
            return false;
        }
        let ty = self.infer.resolve(self.ity(e.id));
        depth != 1 || matches!(ty, ITy::Borrow(Mutability::Mut, ..))
    }

    /// Operand `e`, `depth` borrows above `self_ty`, as the `&Self` an impl's method takes,
    /// bound to a temporary of `stmts` first when `bind`: a place borrowed, a borrow read
    /// through all but one of its layers, a `&mut` one reborrowed shared (a `&mut [u8]`
    /// compared as the `&[u8]` it reborrows).
    fn cmp_operand(
        &mut self,
        e: Expr,
        self_ty: &ITy,
        depth: usize,
        bind: bool,
        stmts: &mut Vec<Stmt>,
    ) -> Expr {
        let span = e.span;
        let mut e = e;
        if bind {
            let ty = self.infer.resolve(self.ity(e.id));
            e = self.bind_temp(e, ty, stmts);
        }
        e = self.deref_n(e, depth.saturating_sub(1), stmts);
        let ty = self.infer.resolve(self.ity(e.id));
        if let ITy::Borrow(Mutability::Mut, inner, _) = &ty
            && (depth > 0 || matches!(self_ty, ITy::Borrow(..)))
        {
            let deref = self.mk(
                ExprKind::Deref(Box::new(e), Vec::new()),
                span,
                (**inner).clone(),
            );
            let shared = ITy::Borrow(Mutability::Shared, inner.clone(), None);
            e = self.mk(
                ExprKind::Borrow(Mutability::Shared, Box::new(deref)),
                span,
                shared,
            );
            if depth == 0 {
                e = self.bind_temp(e, self_ty.clone(), stmts);
            }
        }
        if depth > 0 {
            return e;
        }
        let ref_ty = ITy::Borrow(Mutability::Shared, Box::new(self_ty.clone()), None);
        self.mk(
            ExprKind::Borrow(Mutability::Shared, Box::new(e)),
            span,
            ref_ty,
        )
    }

    /// The `S-Type` message of `op` on `self_ty` when trait `tr` (`Eq` or `Ord`) has no impl
    /// for it: what to write, for the type of the program's own that it holds and that has none
    /// where there is one. Every surface program loads `std::cmp` (decision 4365).
    fn missing_impl(&mut self, op: ast::BinOp, self_ty: &ITy, tr: &str, span: Span) -> String {
        let (tr_name, derive) = if tr == EQ {
            ("Eq", "DeriveEq")
        } else {
            ("Ord", "DeriveOrd")
        };
        let shown = self.infer.zonk_lossy(self_ty);
        let head = format!("`{}` on `{shown}` needs an `{tr_name}` impl", op_text(op));
        if let Some(core) = self.part_without(tr, self_ty, span) {
            let name = self.env.scope.declared_name(&core);
            let own =
                matches!(self.infer.shallow_resolve(self_ty), ITy::Named(n, ..) if *n == core);
            let of = match own {
                true => String::new(),
                false => format!(" of `{name}`"),
            };
            return format!(
                "{head}{of}: `impl {tr_name} for {name} = {derive};` in its module, with `use std::cmp::{{{tr_name}, {derive}}};`, or an impl of its own"
            );
        }
        match self.infer.shallow_resolve(self_ty) {
            ITy::Param(p) => format!("{head}: bound `{p}: {tr_name}`"),
            ITy::Array(..) => format!(
                "`{}` on `{shown}` compares views: write `&a[..] {0} &b[..]`",
                op_text(op)
            ),
            _ => format!("{head}, and `std::cmp` has none for it"),
        }
    }

    /// The innermost struct or enum of the program's own that `t` is or holds, as a type argument
    /// or behind a borrow or a box, and that trait `tr` does not serve.
    fn part_without(&mut self, tr: &str, t: &ITy, span: Span) -> Option<String> {
        match self.infer.resolve(t) {
            ITy::Borrow(_, x, _) | ITy::Boxed(_, x) | ITy::Slice(x) => {
                self.part_without(tr, &x, span)
            }
            ITy::Named(core, _, args) => (args.iter())
                .find_map(|a| self.part_without(tr, a, span))
                .or_else(|| {
                    let own = self.env.scope.declared_outside_std(&core);
                    (own && !self.trait_resolves(tr, t, span)).then_some(core)
                }),
            _ => None,
        }
    }
}
