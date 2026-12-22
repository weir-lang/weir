//! A known callee applied to surface arguments (surface.md §7, §10): a function or a method of a
//! known signature instantiated and its arguments weakened to its parameters, an inherent,
//! provided or trait method chosen for a lowered receiver, and the closure-trait bounds a callee
//! places on its type variables. Call syntax is `calls.rs`'s, which chooses the callee.

use super::resolve::{CANON_BOUND_DEPTH, MISSING_CAP, perform_target};
use super::types::{BUF, Inst};
use super::{Before, BodyLowerer, PlaceUse, wrap};
use crate::surface::lower::caps::resolve_cap_param;
use crate::surface::lower::closure::FN_TRAITS;
use crate::surface::lower::env::{
    Head, InherentMethod, ProvidedMethod, TraitImplInfo, hidden_count, subst_for, ty_head,
};
use crate::surface::lower::ity::{ICapParam, IRegion, ITy, fmt_ity, subst_ty_to_ity};
use crate::surface::nav::Target;
use crate::surface::read::ast;
use crate::surface::{EditFix, SRule, SurfaceError};
use crate::syntax::{
    ArrayOp, CapArg, CapParam, Expr, ExprKind, FileId, IntTy, Mutability, Param, ParamSort, Span,
    Ty, TypeParam,
};

/// The parts of a function's or method's signature a call reads.
struct CallSig<'s> {
    tparams: &'s [TypeParam],
    caps: &'s [CapParam],
    params: &'s [Param],
    ret: &'s Ty,
}

/// A method call's receiver, lowered as a place or a value before the method is chosen.
pub(super) struct LoweredRecv {
    pub(super) expr: Expr,
    pub(super) ty: ITy,
    /// The `&` layers above the receiver's own type.
    pub(super) ref_depth: usize,
    /// Where the receiver began: whether a temporary may be bound for it.
    pub(super) before: Before,
    /// The `*`s the author writes on the receiver as written to reach `expr`: one per `Box` or
    /// `Rc` `method_on` dereferenced and per `&` above each.
    pub(super) derefs_above: usize,
}

/// A closure-trait bound `F: FnK<Ā, R>` a callee places on a type variable: the trait's Core W
/// name and its arguments after `Self` at the call's instance.
#[derive(Clone)]
pub(super) struct FnBound {
    pub(super) trait_core: String,
    pub(super) args: Vec<ITy>,
}

/// `std::iter::Iterator`'s Core W name, the trait an `iter()` result answers (`iter_bridge`).
pub(super) const ITERATOR: &str = "Iterator__std__iter";

/// The fix writing `iter().` before method `m` of a call with `args` arguments: the method of
/// the receiver's iterator (`iter_bridge`), whatever parentheses the receiver is written in;
/// machine-applicable when `applicable`, as where `iter` takes no capability out of scope.
pub(super) fn iter_fix(m: &ast::Ident, args: usize, applicable: bool) -> EditFix {
    let call = if args == 0 { "()" } else { "(…)" };
    let title = format!(
        "call `{}` on its iterator: `.iter().{}{call}`",
        m.name, m.name
    );
    let at = Span {
        hi: m.span.lo,
        ..m.span
    };
    EditFix::one(title, applicable, at, "iter().".to_string())
}

/// A receiver as its author wrote it, where it is a name or a field path of one (`r.row`).
pub(super) fn written(e: &ast::Expr) -> Option<String> {
    match &e.kind {
        ast::ExprKind::Name(id) => Some(id.name.clone()),
        ast::ExprKind::Field(base, f) => Some(format!("{}.{}", written(base)?, f.name)),
        _ => None,
    }
}

/// Whether `e` is a literal of a scalar type: a number, `-` before one included, a `Bool`, a
/// `char` or a `Str`.
fn is_literal(e: &ast::Expr) -> bool {
    use ast::ExprKind::{Bool, Byte, Char, Float, Int, Str, Unary};
    match &e.kind {
        Unary(ast::UnOp::Neg, x) => matches!(x.kind, Int(..) | Float(..)),
        kind => matches!(
            kind,
            Bool(_) | Int(..) | Byte(_) | Char(_) | Float(..) | Str(_)
        ),
    }
}

impl BodyLowerer<'_> {
    /// A call of std function `name` (a Core W name) that sugar elaborates to: `S-Name` when the
    /// program loads no module defining it, which only a `Slice` the program names without
    /// `std::slice` can reach.
    pub(super) fn lower_std_call(
        &mut self,
        name: &str,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if !self.env.decls.has_fn(name) {
            // `Buf__std__buf__get`, `range__std__slice`: the module follows `__std__`.
            let module = (name.split_once("__std__"))
                .map_or(name, |(_, m)| m.split("__").next().unwrap_or(m));
            let msg = format!("this form calls std's `{module}`: write `use std::{module}::{{}};`");
            self.err(SRule::Name, span, msg);
            return self.error_node(span);
        }
        self.lower_fn_call(name, None, None, args, span, expected)
    }

    pub(super) fn lower_fn_call(
        &mut self,
        callee_name: &str,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let fsig = self.env.decls.fn_sig(callee_name).cloned();
        let ext = self.env.decls.extern_decl(callee_name).cloned();
        let sig = match (&fsig, &ext) {
            (Some(f), _) => CallSig {
                tparams: &f.tparams,
                caps: &f.caps,
                params: &f.params,
                ret: &f.ret,
            },
            (None, Some(x)) => CallSig {
                tparams: &[],
                caps: &[],
                params: &x.params,
                ret: &x.ret,
            },
            (None, None) => unreachable!("`{callee_name}` is a function or an extern"),
        };
        let targs = match targs {
            Some(ts) => self.written_targs(ts, sig.tparams, span),
            None => {
                let arity = TypeParam::types(sig.tparams).count();
                self.fresh_targs(arity, span)
            }
        };
        let inst = self.instantiate(sig.tparams, targs);
        self.lower_sig_call(callee_name, &sig, inst, None, args, caps, span, expected)
    }

    /// Written type arguments `ts` of a callee over `tparams`, then a fresh variable per hidden
    /// parameter (an associated type a bound leaves open), which the bound's capability fixes.
    pub(super) fn written_targs(
        &mut self,
        ts: &[ast::Ty],
        tparams: &[TypeParam],
        span: Span,
    ) -> Vec<(ITy, Span)> {
        let mut out: Vec<(ITy, Span)> = ts.iter().map(|t| (self.lower_ity(t), t.span)).collect();
        out.extend(self.fresh_targs(hidden_count(tparams), span));
        out
    }

    /// A call of `callee`, a function or method of signature `sig` at `inst`; `recv` is a
    /// method's lowered receiver, its first parameter's argument.
    #[allow(clippy::too_many_arguments)]
    fn lower_sig_call(
        &mut self,
        callee: &str,
        sig: &CallSig,
        mut inst: Inst,
        recv: Option<Expr>,
        args: &[ast::Expr],
        caps: Option<&[CapArg]>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let mut core_args = Vec::new();
        if let Some(recv) = recv {
            let recv_ty = self.ity(recv.id).clone();
            if let Some(p0) = sig.params.first() {
                self.infer.unify(&inst.ty(&p0.ty), &recv_ty);
            }
            core_args.push(recv);
        }
        self.unify_expected(expected, &inst.ty(sig.ret));
        self.note_fn_bounds(sig.caps, sig.tparams, &inst);
        let first = core_args.len();
        for (i, a) in args.iter().enumerate() {
            let param = sig.params.get(first + i);
            let p_exp = param.map(|p| self.infer.resolve(&inst.ty(&p.ty)));
            let declared = param.map(|p| ITy::from_ty(&p.ty));
            let (ae, at) = self.lower_arg(a, declared.as_ref(), sig.tparams, p_exp.as_ref());
            if let Some(pe) = &p_exp
                && !self.infer.unify(pe, &at)
            {
                self.explain_by_value(callee, i + 1, a, pe);
            }
            // A region owner argument (`Arena`, `Tracked`, `Pool`) is the region its parameter names.
            if let Some(p) = param
                && matches!(p.ty, Ty::Owner(..))
                && let ExprKind::Var(arg_var) = &ae.kind
            {
                inst.rmap
                    .insert(p.name.clone(), IRegion::Named(arg_var.clone()));
            }
            core_args.push(ae);
        }
        // A rowful bound is `canon` (surface.md §10): the impl resolving it at the argument's
        // type determines the bound's other arguments (`J: Iterator`'s `J__Item`), as a
        // capability parameter's resolution would.
        self.determine_through_bounds(sig.tparams, &inst, span);
        let mut installed = Vec::new();
        let icaps: Vec<ICapParam> = sig.caps.iter().map(ICapParam::from_cap_param).collect();
        let reported = self.errors.len();
        let core_caps = self.resolve_callee_caps(&icaps, &inst, caps, span, &mut installed);
        // A capability the callee's row needs and none in scope supplies: the message names the
        // callee.
        for e in &mut self.errors[reported..] {
            if e.rule == SRule::Cap && !e.at_call {
                e.msg = format!("{}, which `{callee}` needs", e.msg);
                // Inference does not wait for a later use to pick the capability's type.
                if e.msg.contains("<_") || e.msg.contains(", _") {
                    let hint = "; the type `_` is not known at this call, as inference does not read a later use: write it, on the `let` (`let m: Mutex<HashMap<char, usize>> = …`) or as the call's type arguments (`HashMap::<char, usize>::new()`)";
                    e.msg.push_str(hint);
                }
                e.at_call = true;
                if let Some(l) = e.lack.as_deref_mut() {
                    l.by = Some(callee.to_string());
                }
            }
        }
        // Instantiated again: an owner argument may have named a region of the result.
        let ret = self.infer.resolve(&inst.ty(sig.ret));
        self.unify_expected(expected, &ret);
        let ret = self.infer.resolve(&ret);
        let targs: Vec<(ITy, Span)> = (inst.targs.iter())
            .map(|(t, s)| (self.infer.resolve(t), *s))
            .collect();
        let call = ExprKind::Call {
            callee: callee.to_string(),
            targs: Vec::new(),
            caps: core_caps,
            args: core_args,
        };
        let call_expr = self.mk(call, span, ret.clone());
        self.per.targs_itys.insert(call_expr.id, targs);
        (
            self.wrap_installed_impls(call_expr, &ret, installed, span),
            ret,
        )
    }

    /// Call argument `a` of a parameter the callee declares of type `declared`, in its own terms
    /// over its type parameters `tparams`, and this call instantiates at `param` (both `None`
    /// past the last parameter): lent where a reference is declared (`lend_arg`), then weakened
    /// to that reference (`weaken_arg`).
    pub(super) fn lower_arg(
        &mut self,
        a: &ast::Expr,
        declared: Option<&ITy>,
        tparams: &[TypeParam],
        param: Option<&ITy>,
    ) -> (Expr, ITy) {
        let Some(declared) = declared else {
            return self.lower_expr(a, param);
        };
        let before = self.before();
        let lent = matches!(
            self.infer.shallow_resolve(declared),
            ITy::Borrow(Mutability::Shared, ..)
        );
        let (e, t) = match lent {
            true => self.lend_arg(a, param),
            false => self.lower_expr(a, param),
        };
        self.weaken_arg(declared, tparams, before, e, t)
    }

    /// Argument `a` where a `&T` is declared, `param` as instantiated. With `T` a scalar or still
    /// open, a literal is borrowed, `&a` (`println("a")`, `v.contains(3)`), and so is any `Str`,
    /// a view already as a `&[u8]` is (surface.md §8).
    fn lend_arg(&mut self, a: &ast::Expr, param: Option<&ITy>) -> (Expr, ITy) {
        let Some(ITy::Borrow(_, p, _)) = param.map(|t| self.infer.shallow_resolve(t)) else {
            return self.lower_expr(a, param);
        };
        let (scalar, text) = match self.infer.shallow_resolve(p) {
            ITy::Var(_) | ITy::Str => (true, true),
            ITy::Int | ITy::Fixed(_) | ITy::Float(_) | ITy::Bool | ITy::Char => (true, false),
            _ => (false, false),
        };
        if scalar && is_literal(a) {
            return self.lower_borrow(false, a, a.span, param);
        }
        let before = self.before();
        let (e, t) = self.lower_expr(a, param);
        if !text || !matches!(self.infer.shallow_resolve(&t), ITy::Str) {
            return (e, t);
        }
        let e = self.hoist_borrowed_temp(before, e, &t, a.span);
        if !self.is_local_place(&e) && *self.ity(e.id) != ITy::Error {
            let msg = "this `Str` is lent, `&…`, as its parameter is a `&T`, and code the statement ran before it leaves no place to keep it: bind the arguments that run code with `let` before the statement, in order, `let s = …;`, and pass `s`";
            self.err(SRule::Type, a.span, msg.to_string());
            return self.error_node(a.span);
        }
        let ty = ITy::Borrow(Mutability::Shared, Box::new(t), None);
        self.typed(
            ExprKind::Borrow(Mutability::Shared, Box::new(e)),
            a.span,
            ty,
        )
    }

    /// Argument `n` of `callee`, `a`, failed to unify with its parameter's `pe`. If that is `&T`,
    /// `a` is no borrow (any borrow unifies with it), so a `T` left unsolved is left so because
    /// the argument is passed by value: the `S-Type` it reports then says so, with the `&` that
    /// removes it (a borrow only lends what the value held, so it is machine-applicable).
    /// `InferTable::explain` records nothing for a `T` already solved.
    fn explain_by_value(&mut self, callee: &str, n: usize, a: &ast::Expr, pe: &ITy) {
        let ITy::Borrow(Mutability::Shared, inner, _) = pe else {
            return;
        };
        let msg = format!(
            "argument {n} of `{callee}` is a value, and its parameter is a reference, `&T`, so `T` cannot be inferred: borrow the argument, `&…`"
        );
        let title = "borrow the argument: `&`".to_string();
        let mut e = SurfaceError::new(SRule::Type, a.span, msg);
        e.fix = Some(Box::new(wrap(a, ("&", ""), title, true)));
        self.infer.explain(inner, e);
    }

    /// At an expected slice, turn a borrowed array or buffer into its view. Reborrow shared
    /// before taking the view, using the operand's original evaluation position for temporaries.
    fn unsize_arg(&mut self, declared: &ITy, before: Before, ae: Expr, at: ITy) -> (Expr, ITy) {
        let ITy::Borrow(pm, p0, _) = self.infer.shallow_resolve(declared) else {
            return (ae, at);
        };
        if !matches!(self.infer.shallow_resolve(p0), ITy::Slice(_)) {
            return (ae, at);
        }
        let ITy::Borrow(am, a0, _) = self.infer.shallow_resolve(&at) else {
            return (ae, at);
        };
        if pm.is_mut() && !am.is_mut() {
            return (ae, at);
        }
        let array_elem = match self.infer.shallow_resolve(a0) {
            ITy::Array(_, elem) => Some(elem.clone()),
            ITy::Named(n, ..) if n == BUF => None,
            _ => return (ae, at),
        };
        let (pm, am) = (*pm, *am);
        let span = ae.span;
        let arg = match (pm, am, ae) {
            (Mutability::Shared, Mutability::Mut, ae) => {
                let shared = ITy::Borrow(Mutability::Shared, a0.clone(), None);
                let place = match ae {
                    Expr {
                        kind: ExprKind::Borrow(_, place),
                        ..
                    } => *place,
                    ae => {
                        let ty = (**a0).clone();
                        let tmp = self.hoist_borrowed_temp(before, ae, &at, span);
                        self.mk(ExprKind::Deref(Box::new(tmp), Vec::new()), span, ty)
                    }
                };
                self.mk(
                    ExprKind::Borrow(Mutability::Shared, Box::new(place)),
                    span,
                    shared,
                )
            }
            (_, _, ae) => ae,
        };
        let Some(elem) = array_elem else {
            // Read the length in the method so even an effectful operand runs exactly once.
            let name = if pm.is_mut() {
                "Buf__std__buf__as_mut_slice"
            } else {
                "Buf__std__buf__as_slice"
            };
            let arg = self.lowered_ast(arg);
            return self.lower_std_call(name, &[arg], span, None);
        };
        let op = match pm {
            Mutability::Mut => ArrayOp::ViewMut,
            Mutability::Shared => ArrayOp::View,
        };
        let call = ExprKind::Call {
            callee: op.name().to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args: vec![arg],
        };
        let (e, t) = self.typed(
            call,
            span,
            ITy::Borrow(pm, Box::new(ITy::Slice(elem)), None),
        );
        self.per.targs_itys.insert(e.id, Vec::new());
        (e, t)
    }

    /// Argument `a` of a byte built-in's view parameter `&[u8]` (`&mut [u8]` when `m`): lowered
    /// with no expected type, then a byte array viewed and an `&mut` view reborrowed shared
    /// where a shared one is taken (`weaken_arg`); an operand of no known type yet is settled
    /// to the view.
    pub(super) fn byte_view_arg(&mut self, a: &ast::Expr, m: Mutability) -> Expr {
        let want = ITy::byte_view(m);
        let before = self.before();
        let (e, t) = self.lower_expr(a, None);
        let (e, t) = self.weaken_arg(&want, &[], before, e, t);
        if matches!(self.infer.shallow_resolve(&t), ITy::Var(_)) {
            self.infer.unify(&want, &t);
        }
        e
    }

    /// Argument `ae` of type `at`, begun at `before`, of a parameter the callee declares of type
    /// `declared` (in its own terms, over its type parameters `tparams`): an array viewed where
    /// a view is declared (`unsize_arg`); reborrowed when the reference it is gives more than
    /// the parameter takes, `&*x` for an `&mut` where `&` is declared, one more `*` per `Box`
    /// layer the declared pointee's head does not have (surface.md §8, "Reference weakening").
    /// Reads those two types only. A `let`'s written type, a `return`'s, a struct literal's
    /// field type and a built-in's parameter type are declared with no `tparams`.
    pub(super) fn weaken_arg(
        &mut self,
        declared: &ITy,
        tparams: &[TypeParam],
        before: Before,
        ae: Expr,
        at: ITy,
    ) -> (Expr, ITy) {
        let (ae, at) = self.unsize_arg(declared, before, ae, at);
        let ITy::Borrow(pm, p0, _) = self.infer.shallow_resolve(declared).clone() else {
            return (ae, at);
        };
        let ITy::Borrow(am, a0, _) = self.infer.shallow_resolve(&at).clone() else {
            return (ae, at);
        };
        let mut layers = vec![self.infer.shallow_resolve(&a0).clone()];
        if self.names_constructor(&p0, tparams) {
            while let Some(ITy::Boxed(_, t)) = layers.last() {
                let t = self.infer.shallow_resolve(t).clone();
                layers.push(t);
            }
        }
        // An `&` where `&mut` is declared: weakened by no `*`, and through a `Box` the reborrow
        // `&mut **x` that Core W refuses, as it does the written one.
        let weakens = pm == Mutability::Shared && am == Mutability::Mut;
        if !weakens && layers.len() == 1 {
            return (ae, at);
        }
        let span = ae.span;
        let (mut place, derefs) = match ae {
            // A written `&b` (`&mut b`) of `P`'s mutability is not borrowed to be dereferenced
            // again: `&**&b` is `&*b`.
            Expr {
                kind: ExprKind::Borrow(m, inner),
                ..
            } if m == pm && self.is_local_place(&inner) => (*inner, &layers[1..]),
            ae => {
                // A non-place §5 does not bind to a temporary cannot be dereferenced (W-Type):
                // it is passed as it is, and W-Type's fix names the rewrite.
                let place = self.hoist_borrowed_temp(before, ae, &at, span);
                if !self.is_local_place(&place) {
                    return (place, at);
                }
                (place, &layers[..])
            }
        };
        for t in derefs {
            place = self.mk(
                ExprKind::Deref(Box::new(place), Vec::new()),
                span,
                t.clone(),
            );
        }
        let pointee = layers.pop().expect("the borrow's pointee");
        let ty = ITy::Borrow(pm, Box::new(pointee), None);
        self.typed(ExprKind::Borrow(pm, Box::new(place)), span, ty)
    }

    /// Whether a declared pointee `p0` has a head that is no `Box`: not one of the callee's type
    /// parameters `tparams`, an unsolved variable or a `Box` (a rigid parameter of the enclosing
    /// item, a callback's `fn(&T)`, is no `Box`).
    fn names_constructor(&self, p0: &ITy, tparams: &[TypeParam]) -> bool {
        match self.infer.shallow_resolve(p0) {
            ITy::Var(_) | ITy::Boxed(..) => false,
            ITy::Param(n) => !tparams.iter().any(|tp| tp.name == *n),
            _ => true,
        }
    }

    pub(super) fn adapt_method_receiver(
        &mut self,
        recv_ast: &ast::Expr,
        lowered: LoweredRecv,
        recv_kind: Option<ast::RecvKind>,
        span: Span,
    ) -> Expr {
        let LoweredRecv {
            expr: raw_recv_expr,
            ty: raw_recv_ty,
            ref_depth,
            before,
            derefs_above: _,
        } = lowered;
        let Some(rk) = recv_kind else {
            return raw_recv_expr;
        };
        // The receiver `recv_use` is resolving the call of: the use its method makes of it.
        if let Some(probe) = &mut self.recv_probe
            && std::ptr::eq(probe.recv, recv_ast)
        {
            probe.found = match rk {
                ast::RecvKind::Value => PlaceUse::Read,
                ast::RecvKind::Shared => PlaceUse::Borrow(Mutability::Shared),
                ast::RecvKind::Mut => PlaceUse::Borrow(Mutability::Mut),
            };
        }
        match rk {
            ast::RecvKind::Value => {
                // If `recv` was a place local and `ref_depth == 0`, mark it moved if needed
                if ref_depth == 0
                    && let ast::ExprKind::Name(id) = &recv_ast.kind
                {
                    self.caps.mark_moved(&id.name);
                }
                self.deref_layers(before, raw_recv_expr, &raw_recv_ty, ref_depth, span)
                    .0
            }
            ast::RecvKind::Shared | ast::RecvKind::Mut => {
                let want_mut = rk == ast::RecvKind::Mut;
                if ref_depth == 0 {
                    // Auto-borrow `&x` or `&mut x`; a temporary receiver as `&e` borrows one.
                    let m = Mutability::of(want_mut);
                    let recv = self.hoist_borrowed_temp(before, raw_recv_expr, &raw_recv_ty, span);
                    let b_ty = ITy::Borrow(m, Box::new(raw_recv_ty), None);
                    self.mk(ExprKind::Borrow(m, Box::new(recv)), span, b_ty)
                } else {
                    let n = ref_depth - 1;
                    let (recv, ty) =
                        self.deref_layers(before, raw_recv_expr, &raw_recv_ty, n, span);
                    match ty {
                        // A `&self` method through a `&mut` receiver takes the reborrow `&*x`.
                        ITy::Borrow(Mutability::Mut, inner, origin) if !want_mut => {
                            let mut_ty = ITy::Borrow(Mutability::Mut, inner.clone(), origin);
                            let recv = self.hoist_borrowed_temp(before, recv, &mut_ty, span);
                            let deref = self.mk(
                                ExprKind::Deref(Box::new(recv), Vec::new()),
                                span,
                                (*inner).clone(),
                            );
                            let b_ty = ITy::Borrow(Mutability::Shared, inner, None);
                            self.mk(
                                ExprKind::Borrow(Mutability::Shared, Box::new(deref)),
                                span,
                                b_ty,
                            )
                        }
                        _ => recv,
                    }
                }
            }
        }
    }

    /// `*…*expr`: `n` borrows of `expr`, of type `ty` and begun at `before`, dereferenced, a
    /// non-place bound to a temporary first (`hoist_borrowed_temp`); and the result's type.
    pub(super) fn deref_layers(
        &mut self,
        before: Before,
        mut expr: Expr,
        ty: &ITy,
        n: usize,
        span: Span,
    ) -> (Expr, ITy) {
        let mut cur_ty = self.infer.shallow_resolve(ty).clone();
        for _ in 0..n {
            let ITy::Borrow(_, inner, _) = &cur_ty else {
                break;
            };
            let inner = self.infer.shallow_resolve(inner).clone();
            expr = self.hoist_borrowed_temp(before, expr, &cur_ty, span);
            cur_ty = inner;
            expr = self.mk(
                ExprKind::Deref(Box::new(expr), Vec::new()),
                span,
                cur_ty.clone(),
            );
        }
        (expr, cur_ty)
    }

    /// A call of inherent method `core_fn` on its lowered receiver: the impl's `type_tparams` are
    /// inferred, the method's own `method_tparams` written or inferred.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_inherent_method_call(
        &mut self,
        core_fn: &str,
        type_tparams: usize,
        method_tparams: usize,
        recv_expr: Expr,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let fsig = (self.env.decls.fn_sig(core_fn).expect("declared")).clone();
        let sig = CallSig {
            tparams: &fsig.tparams,
            caps: &fsig.caps,
            params: &fsig.params,
            ret: &fsig.ret,
        };
        let mut core_targs = self.fresh_targs(type_tparams, span);
        match targs {
            Some(ts) => core_targs.extend(self.written_targs(ts, sig.tparams, span)),
            None => {
                let n = method_tparams + hidden_count(sig.tparams);
                core_targs.extend(self.fresh_targs(n, span));
            }
        }
        let inst = self.instantiate(sig.tparams, core_targs);
        let recv = Some(recv_expr);
        self.lower_sig_call(core_fn, &sig, inst, recv, args, None, span, expected)
    }

    /// The trait a call `x.m(…)` names among `candidates`, the traits declaring `m`: the one whose
    /// capability for `x`'s type `base_ty` resolves, in scope or as a canonical impl, preferring
    /// those the calling file names (`prefer_named`; `S-Name` when several remain), else the
    /// first.
    fn pick_trait(
        &mut self,
        candidates: &[String],
        base_ty: &ITy,
        method: &ast::Ident,
    ) -> Option<String> {
        if candidates.len() < 2 {
            return candidates.first().cloned();
        }
        let span = method.span;
        let mut resolving: Vec<&String> = Vec::new();
        for tr in candidates {
            if self.trait_resolves(tr, base_ty, span) {
                resolving.push(tr);
            }
        }
        if resolving.len() > 1 {
            resolving.retain(|tr| !self.by_unwritten_impl(tr, base_ty, span));
        }
        let resolving = self.prefer_named(span.file, resolving, |tr: &String| tr.as_str());
        match resolving[..] {
            [] => candidates.first().cloned(),
            [tr] => Some(tr.clone()),
            [a, b, ..] => {
                let name = |tr: &String| {
                    (self.env.decls.trait_sig(tr).expect("declared"))
                        .surface_name
                        .clone()
                };
                let msg = format!(
                    "method `{}` is ambiguous: `{}` and `{}` both provide it for `{}`",
                    method.name,
                    name(a),
                    name(b),
                    self.infer.zonk_lossy(base_ty)
                );
                self.err(SRule::Name, span, msg);
                Some(a.clone())
            }
        }
    }

    /// Whether a capability of trait `tr` at `Self = base_ty` resolves, in scope or as a
    /// canonical impl whose bounds resolve too; inference is unchanged.
    pub(super) fn trait_resolves(&mut self, tr: &str, base_ty: &ITy, span: Span) -> bool {
        let Some(extra) = (self.env.decls.trait_sig(tr)).map(|t| {
            (t.tparams.iter().skip(1))
                .filter(|tp| tp.bound.sort == ParamSort::Type)
                .count()
        }) else {
            return false;
        };
        let snap = self.infer.snapshot();
        // An unsuffixed literal receiver tries as `Int`, its default; the trial is undone.
        let mut tr_args = vec![self.infer.default_literal(base_ty)];
        tr_args.extend((0..extra).map(|_| self.infer.fresh_var(span, false)));
        let want = self.env.decls.effect_iargs(tr, tr_args);
        let resolves = self.cap_resolves(tr, &want, span, CANON_BOUND_DEPTH);
        self.infer.rollback_to(snap);
        resolves
    }

    /// Whether trait `tr` serves `Self = base_ty` only by an impl the program did not write
    /// (`TraitImplInfo::unwritten`): no capability in scope does.
    pub(super) fn by_unwritten_impl(&mut self, tr: &str, base_ty: &ITy, span: Span) -> bool {
        let head = Head::of(self.infer.shallow_resolve(base_ty));
        let unwritten = head.is_some()
            && (self.env.decls.impls_of(tr))
                .is_some_and(|i| i.candidates(head.as_ref()).iter().any(|i| i.unwritten));
        if !unwritten {
            return false;
        }
        let snap = self.infer.snapshot();
        let want = self.env.decls.effect_iargs(tr, vec![base_ty.clone()]);
        let in_scope = self.cap_in_scope(tr, &want, span);
        self.infer.rollback_to(snap);
        !in_scope
    }

    /// Of the traits that resolve for a call in `file`, the ones `file` declares or imports, if
    /// any, else all: Rust's rule that a trait method needs its trait in scope, as a tie-break,
    /// so a file's own trait wins over one of a module only the program loads (decision 4365).
    /// The import it reads is used: the call names the trait, whose module `unused` sees crossed.
    fn prefer_named<'t, T>(
        &mut self,
        file: FileId,
        resolving: Vec<&'t T>,
        trait_of: impl Fn(&T) -> &str,
    ) -> Vec<&'t T> {
        if resolving.len() < 2 {
            return resolving;
        }
        let named: Vec<&T> = (resolving.iter().copied())
            .filter(|t| self.env.scope.names_item(file, trait_of(t)))
            .collect();
        if named.is_empty() {
            return resolving;
        }
        named
    }

    /// The provided method named `m` a call on `base_ty` names: the one whose trait's
    /// capability resolves, preferring those the calling file names (`S-Name` when several
    /// remain), with `true`; else the first, with `false`. `None` when no trait provides `m`.
    pub(super) fn pick_provided(
        &mut self,
        base_ty: &ITy,
        m: &ast::Ident,
    ) -> Option<(ProvidedMethod, bool)> {
        let cands = self.env.decls.provided(&m.name)?.clone();
        let resolving: Vec<&ProvidedMethod> = (cands.iter())
            .filter(|p| self.trait_resolves(&p.trait_, base_ty, m.span))
            .collect();
        let resolving = self.prefer_named(m.span.file, resolving, |p: &ProvidedMethod| {
            p.trait_.as_str()
        });
        match resolving[..] {
            [] => cands.first().map(|p| (p.clone(), false)),
            [p] => Some((p.clone(), true)),
            [a, b, ..] => {
                let name = |p: &ProvidedMethod| {
                    (self.env.decls.trait_sig(&p.trait_).expect("declared"))
                        .surface_name
                        .clone()
                };
                let msg = format!(
                    "method `{}` is ambiguous: `{}` and `{}` both provide it for `{}`",
                    m.name,
                    name(a),
                    name(b),
                    self.infer.zonk_lossy(base_ty)
                );
                self.err(SRule::Name, m.span, msg);
                Some((a.clone(), true))
            }
        }
    }

    /// A call of provided method `p` (surface.md §10) at `Self = self_ty`: `x.m(a)` with its
    /// receiver adapted (`recv`), or `T::m(a)`; the function `Tr__m` at `Self_ = self_ty`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_provided_call(
        &mut self,
        p: &ProvidedMethod,
        self_ty: &ITy,
        recv: Option<Expr>,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let tr = (self.env.decls.trait_sig(&p.trait_).expect("declared")).clone();
        if tr.file != span.file && !tr.public {
            let msg = format!("`{}` is private", tr.surface_name);
            self.env.err(SRule::Name, method.span, msg);
        }
        self.env
            .nav
            .record_use(method.span, Target::Item(p.core_fn.clone()));
        if p.recv.is_some() != recv.is_some() {
            let mname = &method.name;
            let msg = match recv {
                Some(_) => {
                    format!("`{mname}` takes no receiver: call it on its type, `T::{mname}(…)`")
                }
                None => format!("`{mname}` takes a receiver: call it as `x.{mname}(…)`"),
            };
            self.err(SRule::Type, method.span, msg);
            return self.error_node(span);
        }
        let fsig = (self.env.decls.fn_sig(&p.core_fn).expect("declared")).clone();
        let sig = CallSig {
            tparams: &fsig.tparams,
            caps: &fsig.caps,
            params: &fsig.params,
            ret: &fsig.ret,
        };
        // A literal receiver is `Int`, as `lower_trait_call` has it for a required method of the
        // same trait: the trait was picked at that type (`pick_provided`).
        let self_ty = self.infer.default_literal(self_ty);
        let mut core_targs = vec![(self_ty.clone(), span)];
        core_targs.extend(self.fresh_targs(p.trait_tparams - 1, span));
        // The trait's arguments besides `Self` are its associated types, which `Self`'s impl
        // determines: settle them from it now, so a closure argument's parameters have types
        // where its body reads them (`r.f.m()`, `match r.f { … }`), as Rust deduces a
        // closure's signature from the obligations pending at the call.
        if tr.assoc.len() + 1 == p.trait_tparams {
            let want: Vec<ITy> = core_targs.iter().map(|(t, _)| t.clone()).collect();
            let want = self.env.decls.effect_iargs(&p.trait_, want);
            self.match_canonical_impl(&p.trait_, &want, span);
        }
        match targs {
            Some(ts) => core_targs.extend(self.written_targs(ts, sig.tparams, span)),
            None => {
                let n = p.method_tparams + hidden_count(sig.tparams);
                core_targs.extend(self.fresh_targs(n, span));
            }
        }
        let inst = self.instantiate(sig.tparams, core_targs);
        self.lower_sig_call(&p.core_fn, &sig, inst, recv, args, None, span, expected)
    }

    /// A call of trait method `method` at `Self = self_ty` (surface.md §10): `x.m(a)`, its
    /// receiver lowered (`recv`), or `T::m(a)`, `targs` the trait's other arguments. A perform
    /// through the capability §7 resolves, else the canonical installation; `None` when the
    /// trait among `candidates` has no such method. The use is recorded.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_trait_call(
        &mut self,
        candidates: &[String],
        self_ty: &ITy,
        recv: Option<(&ast::Expr, LoweredRecv)>,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let call = (candidates, self_ty, recv, method, targs);
        self.lower_trait_call_bound(call, None, args, span, expected)
    }

    /// `lower_trait_call`, where `bound` is the closure-trait bound `Fn(A…) -> R` of a type
    /// parameter `Self` the call goes through, as written: its `A…` and `R` are the trait's other
    /// arguments, each argument is lowered expecting its `A` and weakened to it as a `fn` item's
    /// argument is to its parameter (surface.md §8). With no bound, a closure trait's other
    /// arguments at a named `Self` (a closure literal's struct) are its impl's.
    #[allow(clippy::type_complexity)]
    pub(super) fn lower_trait_call_bound(
        &mut self,
        (candidates, self_ty, recv, method, targs): (
            &[String],
            &ITy,
            Option<(&ast::Expr, LoweredRecv)>,
            &ast::Ident,
            Option<&[ast::Ty]>,
        ),
        bound: Option<&[Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let mname = &method.name;
        let tr_core = self.pick_trait(candidates, self_ty, method)?;
        let tr_sig = self.env.decls.trait_sig(&tr_core)?.clone();
        if tr_sig.file != span.file && !tr_sig.public {
            self.env.err(
                SRule::Name,
                method.span,
                format!("`{}` is private", tr_sig.surface_name),
            );
        }
        let msig = tr_sig.methods.iter().find(|m| m.name == *mname)?.clone();
        self.env
            .nav
            .record_use(method.span, Target::Op(tr_core.clone(), mname.clone()));
        if msig.recv.is_some() != recv.is_some() {
            let msg = match recv {
                Some(_) => {
                    format!("`{mname}` takes no receiver: call it on its type, `T::{mname}(…)`")
                }
                None => format!("`{mname}` takes a receiver: call it as `x.{mname}(…)`"),
            };
            self.err(SRule::Type, method.span, msg);
            return Some(self.error_node(span));
        }
        // A method the author wrote: one elaboration made (`for`'s `next`) spans its whole call.
        let written = recv.as_ref().filter(|_| method.span != span);
        let recv_at = written.map(|(x, lowered)| (*x, lowered.derefs_above + lowered.ref_depth));
        let recv =
            recv.map(|(x, lowered)| self.adapt_method_receiver(x, lowered, msig.recv, x.span));
        // Build trait type arguments `[self_ty, τ̄]`
        let mut tr_args = vec![self_ty.clone()];
        let extra_tps = tr_sig
            .tparams
            .iter()
            .skip(1)
            .filter(|tp| tp.bound.sort == ParamSort::Type)
            .count();
        match targs {
            Some(ts) => {
                for t in ts {
                    tr_args.push(self.lower_ity(t));
                }
                // The associated types are never written: `Self` determines them.
                for _ in tr_args.len() - 1..extra_tps {
                    tr_args.push(self.infer.fresh_var(span, true));
                }
            }
            None => {
                for _ in 0..extra_tps {
                    tr_args.push(self.infer.fresh_var(span, true));
                }
            }
        }
        match bound {
            Some(b) => {
                for (w, a) in tr_args[1..].iter().zip(b) {
                    self.infer.unify_up_to_regions(w, &ITy::from_ty(a));
                }
            }
            None if targs.is_none() && FN_TRAITS.contains(&tr_core.as_str()) => {
                let want = self.env.decls.effect_iargs(&tr_core, tr_args.clone());
                self.match_canonical_impl(&tr_core, &want, span);
            }
            None => {}
        }
        // The item's type parameters, which a bound's written argument types name.
        let item_tparams = bound.map(|_| self.tparam_decls.clone());

        let sub = subst_for(&tr_sig.tparams, &tr_args);
        let op_ret = subst_ty_to_ity(&msig.ret, &sub);
        self.unify_expected(expected, &op_ret);

        let offset = usize::from(recv.is_some());
        let mut core_args: Vec<Expr> = recv.into_iter().collect();
        // Unsuffixed integer literal arguments, whose type a trait's arguments may leave open.
        let mut lits: Vec<(Span, u64, ITy)> = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let param = msig.params.get(i + offset);
            let p_exp = param.map(|p| self.infer.resolve(&subst_ty_to_ity(&p.ty, &sub)));
            let (declared, tps) = match (bound.and_then(|b| b.get(i)), param) {
                (Some(written), _) => {
                    let tps = item_tparams.as_deref().unwrap_or_default();
                    (Some(ITy::from_ty(written)), tps)
                }
                (None, p) => (p.map(|p| ITy::from_ty(&p.ty)), &tr_sig.tparams[..]),
            };
            let (ae, at) = self.lower_arg(a, declared.as_ref(), tps, p_exp.as_ref());
            if let Some(pe) = &p_exp {
                self.infer.unify(pe, &at);
            }
            if let ast::ExprKind::Int(n, None) = a.kind {
                lits.push((a.span, n, at.clone()));
            }
            core_args.push(ae);
        }

        // Resolve capability for `Tr<self_ty, ...>` via §7 or canonical impl (§10)
        let resolved_tr_args: Vec<ITy> = tr_args.iter().map(|t| self.infer.resolve(t)).collect();
        let want_args = self.env.decls.effect_iargs(&tr_core, resolved_tr_args);
        let mut installed = Vec::new();
        let infer = &mut self.infer;
        let cap_name = match resolve_cap_param(
            &self.caps,
            &tr_core,
            &want_args,
            None,
            &[],
            span,
            &mut |want, got| infer.trial_unify_up_to_regions(want, got),
        ) {
            Ok(c) => perform_target(c),
            Err(mut err) => {
                let infer = &self.infer;
                let untyped =
                    (lits.iter().filter(|(_, _, t)| infer.is_literal(t))).find_map(|(at, n, t)| {
                        let same = |w: &ITy| infer.shallow_resolve(w) == infer.shallow_resolve(t);
                        Some((*at, *n, want_args.iter().position(same)?))
                    });
                // A canonical impl names a concrete type: a literal receiver is `Int` (surface.md §8).
                let want_args: Vec<ITy> = (want_args.iter())
                    .map(|t| self.infer.default_literal(t))
                    .collect();
                match self.resolve_canonical_trait_impl(&tr_core, &want_args, span, &mut installed)
                {
                    Some(c) => perform_target(c),
                    None => {
                        // A receiver already reported (`{error}`) needs no second diagnostic.
                        if !matches!(want_args.first(), Some(ITy::Error)) {
                            let plain = err.msg.clone();
                            if let Some((x, derefs)) = recv_at {
                                let tr = (tr_core.as_str(), tr_sig.surface_name.as_str());
                                let call = (x, method, args.len());
                                self.unimplemented_method(&mut err, tr, (self_ty, derefs), call);
                            }
                            if let Some(lit) = untyped {
                                self.untyped_literal(&mut err, &tr_core, &want_args[0], lit);
                            }
                            // One remedy answers each use in the unit, unless what the helpers
                            // said is about this use (`Lack`).
                            if err.msg == plain && err.fix.is_none() {
                                let by = Some(method.name.as_str());
                                err.lack = self.lack(&tr_core, by, &want_args, None, false);
                            }
                            self.errors.push(err);
                        }
                        MISSING_CAP.to_string()
                    }
                }
            }
        };

        let final_ret = self.infer.resolve(&subst_ty_to_ity(&msig.ret, &sub));
        self.unify_expected(expected, &final_ret);
        let resolved_ret = self.infer.resolve(&final_ret);
        let perform_expr = self.mk(
            ExprKind::Perform {
                cap: cap_name,
                op: msig.name.clone(),
                args: core_args,
            },
            span,
            resolved_ret.clone(),
        );
        Some((
            self.wrap_installed_impls(perform_expr, &resolved_ret, installed, span),
            resolved_ret,
        ))
    }

    /// Records the closure-trait bounds `caps` of a callee instantiated at `inst` whose `Self`
    /// is still a type variable: a closure literal expected at that variable elaborates by value.
    pub(super) fn note_fn_bounds(&mut self, caps: &[CapParam], tparams: &[TypeParam], inst: &Inst) {
        let mut found: Vec<(ITy, FnBound)> = Vec::new();
        for c in caps
            .iter()
            .filter(|c| FN_TRAITS.contains(&c.effect.as_str()))
        {
            let mut args = c.effect_args.iter().map(|(t, _)| inst.ty(t));
            let Some(f) = args.next() else { continue };
            let bound = FnBound {
                trait_core: c.effect.clone(),
                args: args.collect(),
            };
            found.push((f, bound));
        }
        // A rowful bound is `canon` (surface.md §10), a closure trait's included.
        for tp in tparams {
            for b in (tp.bound.canon.iter()).filter(|b| FN_TRAITS.contains(&b.effect.as_str())) {
                let f = inst.ty(&Ty::Param(tp.name.clone()));
                let bound = FnBound {
                    trait_core: b.effect.clone(),
                    args: b.args.iter().map(|(t, _)| inst.ty(t)).collect(),
                };
                found.push((f, bound));
            }
        }
        for (f, bound) in found {
            if let ITy::Var(_) = self.infer.shallow_resolve(&f) {
                self.fn_bounds.push((f, bound));
            }
        }
    }

    /// The closure-trait bound on `expected`, a type variable a call constrains.
    pub(super) fn fn_bound(&self, expected: Option<&ITy>) -> Option<FnBound> {
        let exp = self.infer.shallow_resolve(expected?);
        if !matches!(exp, ITy::Var(_)) {
            return None;
        }
        (self.fn_bounds.iter().rev())
            .find(|(f, _)| self.infer.shallow_resolve(f) == exp)
            .map(|(_, b)| b.clone())
    }

    /// `S-Cap` at `x.m(a…)` naming only trait `tr` (Core W name, surface name)'s `m`, where
    /// `self_ty` is concrete and no canonical impl of `tr` has its head (one that does fails for
    /// its arguments, an untyped literal's or another argument's type): the message says the type
    /// does not implement it, and the fix names what does reach an `m`: `derefs` dereferences of
    /// `x` to a view's built-in (`(*row).len()` on a `&&[u8]`, `(**b)` through a `Box`; with none,
    /// `method_on` took the built-in already), else an inherent method of `self_ty` taking the
    /// call's arguments with `m` among the words of its name (`byte_len` on a `String`).
    fn unimplemented_method(
        &mut self,
        err: &mut SurfaceError,
        (tr_core, tr): (&str, &str),
        (self_ty, derefs): (&ITy, usize),
        (recv, method, args): (&ast::Expr, &ast::Ident, usize),
    ) {
        let ty = self.infer.resolve(self_ty);
        let mut base = &ty;
        while let ITy::Borrow(_, inner, _) = base {
            base = inner;
        }
        if matches!(base, ITy::Var(_) | ITy::Param(_) | ITy::Error)
            || !self.impl_candidates(tr_core, &ty).is_empty()
        {
            return;
        }
        let m = method.name.as_str();
        let shown = fmt_ity(&ty);
        err.msg = format!(
            "{}: `{m}` here is trait `{tr}`'s method, which `{shown}` does not implement",
            err.msg
        );
        let fix = if let Some(applicable) = self.iter_bridge(&ty, tr_core, method.span) {
            iter_fix(method, args, applicable)
        } else if self.builtin_method(&ty, m).is_some() {
            let stars = "*".repeat(derefs);
            let title = match written(recv) {
                Some(x) => format!("write `({stars}{x}).{m}(…)`: the view's built-in `{m}`"),
                None => {
                    format!("write `({stars}…)` around the receiver: the view's built-in `{m}`")
                }
            };
            EditFix {
                title,
                applicable: false,
                edits: vec![
                    (
                        Span {
                            hi: recv.span.lo,
                            ..recv.span
                        },
                        format!("({stars}"),
                    ),
                    (
                        Span {
                            lo: recv.span.hi,
                            ..recv.span
                        },
                        ")".to_string(),
                    ),
                ],
            }
        } else {
            let Some(head) = ty_head(base) else { return };
            let decls = &self.env.decls;
            let takes = |im: &InherentMethod| {
                let sig = decls.fn_sig(&im.core_fn);
                sig.is_some_and(|s| s.params.len() == args + 1)
            };
            let taken = (decls.inherent_methods(head).into_iter().flatten())
                .filter(|(_, im)| im.recv.is_some() && (im.public || im.file == method.span.file))
                .filter(|(_, im)| takes(im))
                .map(|(n, _)| n);
            let left_out = (decls.left_out_public(head).iter())
                .filter(|l| l.args == args)
                .map(|l| &l.name);
            let near = (taken.chain(left_out))
                .filter(|n| n.split('_').any(|w| w == m))
                .min();
            let Some(near) = near else { return };
            let title = format!("write `{near}`, the type's own method whose name holds `{m}`");
            EditFix::one(title, false, method.span, near.clone())
        };
        err.fix = Some(Box::new(fix));
    }

    /// Whether `self_ty`, a type with no impl of trait `tr` (a Core W name) by its head, has an
    /// inherent `iter()` visible at `at`, taking only its receiver, whose result's type is an
    /// iterator with an impl of `tr`, as a range (`std::iter::Range`'s `iter`) or a `Buf` has:
    /// `x.m(…)` of `tr`'s method `m` is then `x.iter().m(…)`. `Some(true)` when the capabilities
    /// that `iter` itself takes resolve at `self_ty` too, so the fix applies as it is (not
    /// `('a'..'e').step_by(2)`, whose `iter` needs `Step<char>`).
    pub(super) fn iter_bridge(&mut self, self_ty: &ITy, tr: &str, at: Span) -> Option<bool> {
        let ty = self.infer.resolve(self_ty);
        let mut base = &ty;
        while let ITy::Borrow(_, inner, _) = base {
            base = inner;
        }
        let decls = &self.env.decls;
        let im = (decls.inherent_methods(ty_head(base)?)?.get("iter"))
            .filter(|im| im.recv.is_some() && (im.public || im.file == at.file))?;
        let sig = decls.fn_sig(&im.core_fn)?.clone();
        let made = Head::of_target(&sig.ret, &sig.tparams)?;
        let has = |tr: &str, h: Option<&Head>| {
            (decls.impls_of(tr)).is_some_and(|i| !i.candidates(h).is_empty())
        };
        let bridges = sig.params.len() == 1
            && has(ITERATOR, Some(&made))
            && has(tr, Some(&made))
            && !has(tr, Head::of(base).as_ref());
        if !bridges {
            return None;
        }
        let base = base.clone();
        let snap = self.infer.snapshot();
        let targs = self.fresh_targs(TypeParam::types(&sig.tparams).count(), at);
        let inst = self.instantiate(&sig.tparams, targs);
        let mut recv = inst.ty(&sig.params[0].ty);
        while let ITy::Borrow(_, inner, _) = recv {
            recv = *inner;
        }
        let resolve = self.infer.unify_up_to_regions(&recv, &base)
            && sig.caps.iter().all(|cp| {
                let cp = ICapParam::from_cap_param(cp);
                let raw = (cp.effect_args.iter())
                    .map(|(t, _)| self.infer.resolve(&inst.ity(t)))
                    .collect();
                let want = self.env.decls.effect_iargs(&cp.effect, raw);
                self.cap_resolves(&cp.effect, &want, at, CANON_BOUND_DEPTH)
            });
        self.infer.rollback_to(snap);
        Some(resolve)
    }

    /// The canonical impls of trait `tr` whose target may be `self_ty` by its head.
    fn impl_candidates(&self, tr: &str, self_ty: &ITy) -> Vec<&TraitImplInfo> {
        let head = Head::of(self.infer.shallow_resolve(self_ty));
        (self.env.decls.impls_of(tr).into_iter())
            .flat_map(|i| i.candidates(head.as_ref()))
            .collect()
    }

    /// `S-Cap` for trait `tr` at `Self = self_ty` whose argument `j` is integer literal `n` at
    /// `at`, unsuffixed and fixed by nothing (`Duration::from(1000)`): where `self_ty`'s impls of
    /// `tr` take one integer type at `j` and `n` fits it, the fix says the literal has no type
    /// there and suffixes it with that one.
    fn untyped_literal(
        &self,
        err: &mut SurfaceError,
        tr: &str,
        self_ty: &ITy,
        (at, n, j): (Span, u64, usize),
    ) {
        let taken: Vec<IntTy> = (self.impl_candidates(tr, self_ty).into_iter())
            .filter_map(
                |i| match ITy::from_ty(i.trait_args.get(j.checked_sub(1)?)?) {
                    ITy::Fixed(it) => Some(it),
                    _ => None,
                },
            )
            .collect();
        if let [it] = taken[..]
            && i128::from(n) <= it.max_val()
        {
            let title = format!(
                "the literal `{n}` has no type here: suffix it, `{n}{}`",
                it.name()
            );
            let fix = EditFix::one(title, false, Span { lo: at.hi, ..at }, it.name().into());
            err.fix = Some(Box::new(fix));
        }
    }
}
