//! Calls (surface.md §7, §10): functions, callbacks, effect operations, methods (inherent,
//! trait, and built-in by receiver), `with` and closures.

use std::collections::HashMap;

use super::apply::LoweredRecv;
use super::resolve::CANON_BOUND_DEPTH;
use super::simd::vector_method;
use super::types::{Inst, Shape};
use super::{BodyLowerer, PlaceUse, RecvProbe, Seen, indexed_place};
use crate::surface::lower::Made;
use crate::surface::lower::caps::{CapEffect, CapEntry, resolve_bare_op, resolve_cap_param};
use crate::surface::lower::closure::FN_TRAITS;
use crate::surface::lower::env::{
    Env, HandlerAnswer, Head, InherentMethod, TraitImplInfo, is_expr_form, subst_for, ty_head,
};
use crate::surface::lower::ity::{ICapParam, IRegion, ISubst, ITy, fmt_ity, subst_ty_to_ity};
use crate::surface::lower::ty::TpNames;
use crate::surface::nav::Target;
use crate::surface::{EditFix, SRule, SurfaceError, ast};
use crate::syntax::RootEffect;
use crate::syntax::{
    AtomicOp, Builtin, BytesOp, CapArg, CapArgKind, ConvertOp, Expr, ExprKind, FloatOp, FloatTy,
    GenOp, IntTy, Kind, Mutability, ParamSort, RawOp, SimdOp, Span, SurfaceTy, Ty, TyClass,
    TypeParam, WordOp,
};

const LOCK: &str = RootEffect::Lock.name();

/// What a built-in method call `x.m(…)` lowers to, `x` first (surface.md §10).
enum MethodBuiltin {
    Call(Builtin),
    /// `std::buf`'s method `m` on a `Buf`, or the field `len` of a `Buf` or `Slice`.
    Buf,
    /// `l.with_lock(&m, f)` on a `Mutex`.
    WithLock,
}

/// How a built-in method takes its receiver `x`: as it is (`None`), read through every `&`
/// (`Value`), or borrowed unless it is a borrow already (`Shared`, `Mut`).
type RecvPass = Option<ast::RecvKind>;

/// What an index receiver `base[index]` is to its method, by `base`'s type.
#[derive(Clone, Copy)]
pub(super) enum IndexRecv {
    /// A byte of a byte view, or an index of a base no index form takes: read as any receiver.
    Byte,
    /// `len` of an element that is a `Buf` or a slice: the element's field `len`, read through
    /// the element borrow.
    Len,
    /// An element of a `Buf`, a slice or an array: borrowed as its method takes it
    /// (`recv_use`).
    Elem,
    /// A range of one, a view: borrowed whatever its method, `&mut` where it takes `&mut self`,
    /// as Rust's auto-ref borrows `w[1..]` for `w[1..].len()`.
    Range,
}

/// What `recv`, `base[index]`, is to method `m` as its receiver (`IndexRecv`), kept once `base`'s
/// type is known (`seen`), with the view `base` is.
fn index_recv(
    bl: &mut BodyLowerer<'_>,
    recv: &ast::Expr,
    base: &ast::Expr,
    index: &ast::IndexArg,
    m: &str,
) -> IndexRecv {
    if let Some(r) = bl.seen(recv, |s| match s {
        Seen::IndexRecv(r) => Some(*r),
        _ => None,
    }) {
        return r;
    }
    let (r, view, known) = bl.peek(base, |s, t| {
        let r = match (s.view_elem(t), index) {
            (None, _) => IndexRecv::Byte,
            (Some(_), ast::IndexArg::Range { .. }) => IndexRecv::Range,
            (Some(e), ast::IndexArg::Elem(_)) => match s.builtin_method(&e, m) {
                Some((MethodBuiltin::Buf, None)) => IndexRecv::Len,
                _ => IndexRecv::Elem,
            },
        };
        (r, s.view_of_ty(t), !s.infer.has_unsolved(t))
    });
    if known {
        bl.see(recv, Seen::IndexRecv(r));
        bl.see(base, Seen::View(view));
    }
    r
}

/// A receiver as its author wrote it, where it is a name or a field path of one (`r.row`).
fn written(e: &ast::Expr) -> Option<String> {
    match &e.kind {
        ast::ExprKind::Name(id) => Some(id.name.clone()),
        ast::ExprKind::Field(base, f) => Some(format!("{}.{}", written(base)?, f.name)),
        _ => None,
    }
}

/// A closure trait a type parameter's bound names (`closure_traits`): its Core W name,
/// `Fn0`–`Fn3`, and the arguments and result the bound writes.
type FnBoundAt = (&'static str, Vec<Ty>);

/// One or more `T`s, the first apart, so a reader never meets an empty list.
struct NonEmpty<T> {
    head: T,
    tail: Vec<T>,
}

impl<T> NonEmpty<T> {
    fn iter(&self) -> impl Iterator<Item = &T> {
        std::iter::once(&self.head).chain(&self.tail)
    }

    fn map<U>(&self, mut f: impl FnMut(&T) -> U) -> NonEmpty<U> {
        NonEmpty {
            head: f(&self.head),
            tail: self.tail.iter().map(f).collect(),
        }
    }
}

impl NonEmpty<usize> {
    /// The distinct numbers, least first.
    fn sorted_distinct(&self) -> NonEmpty<usize> {
        let head = (self.tail.iter()).fold(self.head, |m, &n| m.min(n));
        let rest: std::collections::BTreeSet<usize> = self.iter().copied().collect();
        NonEmpty {
            head,
            tail: rest.into_iter().filter(|&n| n != head).collect(),
        }
    }
}

/// A callee whose type has closure traits (`closure_traits`), at least one.
enum Callable {
    /// A type parameter's closure-trait bounds, as written.
    Bounds {
        param: String,
        bounds: NonEmpty<FnBoundAt>,
    },
    /// A named type's closure-trait impls: a closure literal's struct.
    Impls {
        ty: ITy,
        traits: NonEmpty<&'static str>,
    },
}

impl Callable {
    /// The type the traits are at.
    fn self_ty(&self) -> ITy {
        match self {
            Callable::Bounds { param, .. } => ITy::Param(param.clone()),
            Callable::Impls { ty, .. } => ty.clone(),
        }
    }

    /// The numbers of arguments the traits take, distinct, least first.
    fn arities(&self) -> NonEmpty<usize> {
        match self {
            Callable::Bounds { bounds, .. } => bounds.map(|(tr, _)| fn_arity(tr)),
            Callable::Impls { traits, .. } => traits.map(|tr| fn_arity(tr)),
        }
        .sorted_distinct()
    }
}

/// The number of arguments closure trait `tr`'s `call` takes.
fn fn_arity(tr: &str) -> usize {
    (FN_TRAITS.iter().position(|t| *t == tr)).expect("a closure trait")
}

/// A closure-trait bound as its author writes it, `Fn(u8, u8) -> u8`, from the trait's
/// arguments after `Self`: the call's arguments, then its result.
fn fn_bound_text(args: &[Ty]) -> String {
    let (ret, params) = args.split_last().expect("a closure trait's result");
    let params: Vec<String> = params.iter().map(|t| SurfaceTy(t).to_string()).collect();
    match ret {
        Ty::Unit => format!("Fn({})", params.join(", ")),
        ret => format!("Fn({}) -> {}", params.join(", "), SurfaceTy(ret)),
    }
}

/// `items` as prose, the last after `last`: `a`, `a or b`, `a, b or c`.
fn listed(items: &NonEmpty<String>, last: &str) -> String {
    match items.tail.split_last() {
        None => items.head.clone(),
        Some((end, mid)) => {
            let before: Vec<&str> = (items.iter().take(1 + mid.len()))
                .map(String::as_str)
                .collect();
            format!("{} {last} {end}", before.join(", "))
        }
    }
}

/// A type parameter as its author writes it: a trait's `Self`, which Core W names `Self_`.
fn tparam_text(p: &str) -> &str {
    match p {
        "Self_" => "Self",
        p => p,
    }
}

/// `std::iter::Iterator`'s Core W name, the trait an `iter()` result answers (`iter_bridge`).
pub(super) const ITERATOR: &str = "Iterator__std__iter";

/// The fix writing `iter().` before method `m` of a call with `args` arguments: the method of
/// the receiver's iterator (`iter_bridge`), whatever parentheses the receiver is written in;
/// machine-applicable when `applicable`, as where `iter` takes no capability out of scope.
fn iter_fix(m: &ast::Ident, args: usize, applicable: bool) -> EditFix {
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

/// The built-ins a method call `x.m(…)` spells with `x` itself first (surface.md §10), by
/// method name: what `receiver_builtin` dispatches on and `builtin_methods` lists.
const RECEIVER_BUILTINS: [(&str, Builtin); 9] = [
    ("unwrap", Builtin::Unwrap),
    ("expect", Builtin::Expect),
    ("wrap", Builtin::Convert(ConvertOp::Wrap)),
    ("sat", Builtin::Convert(ConvertOp::Sat)),
    ("nearest", Builtin::Convert(ConvertOp::Nearest)),
    ("alloc_ref", Builtin::AllocRef),
    ("leak_ref", Builtin::LeakRef),
    ("gen_new", Builtin::Gen(GenOp::New)),
    ("free_node", Builtin::Gen(GenOp::Free)),
];

/// The built-in of `RECEIVER_BUILTINS` a method call `x.m(…)` spells, when the type of `x`
/// through every `&`, `base`, is one the built-in takes or is still open: an `Option` for
/// `unwrap` and `expect`, a number or a `char` for the conversions (which Core W judges: a
/// `char` takes none of them, R-Convert), an owner for the region built-ins.
/// On any other type `m` is that type's own method.
fn receiver_builtin(method: &str, base: &ITy) -> Option<Builtin> {
    let &(_, b) = RECEIVER_BUILTINS.iter().find(|(m, _)| *m == method)?;
    let takes = match b {
        Builtin::Unwrap | Builtin::Expect => matches!(base, ITy::Named(n, ..) if n == "Option"),
        Builtin::Convert(_) => {
            matches!(
                base,
                ITy::Int | ITy::Fixed(_) | ITy::Float(_) | ITy::Char | ITy::Simd(..)
            )
        }
        _ => matches!(base, ITy::Owner(..)),
    };
    (takes || matches!(base, ITy::Var(_) | ITy::Error | ITy::Never)).then_some(b)
}

/// The integer built-in a method call `x.m(…)` spells with its receiver first (surface.md §10),
/// by the built-in's own name: one typed over the fixed-width integers or the unsigned ones
/// (`Sig::t`), or a `checked_*` or `saturating_*` one, typed over `Int` too (decision 4305).
fn int_method(method: &str) -> Option<Builtin> {
    Builtin::from_name(method).filter(|&b| is_int_method(b))
}

/// Whether `b` is an integer method built-in (`int_method`).
fn is_int_method(b: Builtin) -> bool {
    b.spec()
        .sig
        .is_some_and(|s| matches!(s.t, TyClass::Fixed | TyClass::Unsigned))
        || int_receiver_method(b)
}

/// Whether integer method built-in `b` also takes an `Int` receiver: `checked_*` and
/// `saturating_*` (decision 4305).
fn int_receiver_method(b: Builtin) -> bool {
    matches!(
        b,
        Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem
            | Builtin::SaturatingAdd
            | Builtin::SaturatingSub
            | Builtin::SaturatingMul
    )
}

/// The float built-ins a method call on an `f32` or `f64` spells, with the receiver first
/// (systems.md §1.7).
const FLOAT_METHODS: [(&str, FloatOp); 11] = [
    ("abs", FloatOp::Abs),
    ("sqrt", FloatOp::Sqrt),
    ("floor", FloatOp::Floor),
    ("ceil", FloatOp::Ceil),
    ("trunc", FloatOp::Trunc),
    ("round", FloatOp::Round),
    ("mul_add", FloatOp::MulAdd),
    ("min", FloatOp::Min),
    ("max", FloatOp::Max),
    ("is_nan", FloatOp::IsNan),
    ("to_bits", FloatOp::ToBits),
];

fn float_method(method: &str) -> Option<FloatOp> {
    (FLOAT_METHODS.iter())
        .find(|(m, _)| *m == method)
        .map(|&(_, op)| op)
}

/// The byte built-ins a method of a `Str` (`true`) or a byte view (`false`) spells, with the
/// receiver first.
const VIEW_METHODS: [(&str, bool, BytesOp); 10] = [
    ("len", true, BytesOp::StrLen),
    ("byte", true, BytesOp::StrByte),
    ("as_bytes", true, BytesOp::StrBytes),
    ("len", false, BytesOp::Len),
    ("get", false, BytesOp::Get),
    ("set", false, BytesOp::Put),
    ("put_str", false, BytesOp::PutStr),
    ("put_bytes", false, BytesOp::PutBytes),
    ("copy_from_slice", false, BytesOp::Copy),
    ("align_offset", false, BytesOp::AlignOffset),
];

/// The method of an `Atomic` (or a borrow of one) for atomic op `op`, with `&x` first
/// (`into_inner` takes `x` itself): the op's name without its `atomic_` prefix; `atomic(v)`
/// makes one and is no method.
fn atomic_method_name(op: AtomicOp) -> Option<&'static str> {
    (op != AtomicOp::New).then(|| op.name().strip_prefix("atomic_").unwrap_or(op.name()))
}

fn atomic_method(method: &str) -> Option<Builtin> {
    (AtomicOp::ALL.iter().copied())
        .find(|&op| atomic_method_name(op) == Some(method))
        .map(Builtin::Atomic)
}

/// The built-in methods the surface finds on a receiver of the type named `head` (`Int`,
/// `u8`…`isize`, `f32`, `f64`, `char`, `Simd`, `Mask`, `Option`, `Arena`, `Tracked`, `Pool`,
/// `Str`, `Bytes`, `Atomic`, `Mutex`), from the tables `builtin_method` dispatches on: what a
/// `#[builtin]` method of an `impl` of `head` may declare (surface.md §3 "Built-in
/// declarations"). A name is listed where the surface finds it; Core W may still refuse the
/// receiver (`carryless_mul` on a signed integer, `gen_new` on an arena).
pub fn builtin_methods(head: &str) -> Vec<&'static str> {
    let receiver = |pick: fn(Builtin) -> bool| {
        (RECEIVER_BUILTINS.iter())
            .filter(move |&&(_, b)| pick(b))
            .map(|&(m, _)| m)
    };
    let convert = || receiver(|b| matches!(b, Builtin::Convert(_)));
    let ints = |all: bool| {
        (Builtin::all())
            .filter(move |&b| is_int_method(b) && (all || int_receiver_method(b)))
            .map(Builtin::name)
    };
    let floats = || FLOAT_METHODS.iter().map(|&(m, _)| m);
    let view = |on_str: bool| {
        (VIEW_METHODS.iter())
            .filter(move |&&(_, s, _)| s == on_str)
            .map(|&(m, _, _)| m)
    };
    let vector = |mask: bool| {
        (super::simd::VECTOR_METHODS.iter())
            .filter(move |&&(k, _, _)| k == mask)
            .map(|&(_, m, _)| m)
    };
    match head {
        "Int" => ints(false).chain(convert()).collect(),
        "f32" | "f64" => floats().chain(convert()).collect(),
        "Simd" => (vector(false)
            .chain(ints(true))
            .chain(floats())
            .chain(convert()))
        .collect(),
        "Mask" => vector(true).collect(),
        "Option" => receiver(|b| matches!(b, Builtin::Unwrap | Builtin::Expect)).collect(),
        "Arena" | "Tracked" | "Pool" => {
            receiver(|b| matches!(b, Builtin::AllocRef | Builtin::LeakRef | Builtin::Gen(_)))
                .collect()
        }
        "Str" => view(true).collect(),
        "Bytes" => view(false).collect(),
        "Atomic" => AtomicOp::ALL
            .iter()
            .filter_map(|&op| atomic_method_name(op))
            .collect(),
        "Mutex" => vec!["with_lock"],
        _ if IntTy::from_name(head).is_some() => ints(true).chain(convert()).collect(),
        _ => Vec::new(),
    }
}

impl BodyLowerer<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_with(
        &mut self,
        binder: Option<&ast::Ident>,
        target: &[ast::Ident],
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: Option<&[ast::Expr]>,
        body: &ast::Block,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // Check if this is `with s { b }` (activation of a region owner):
        // no binder, no targs, no caps, no args, single-segment target that names a region owner local
        // (or is not a handler in the item tables).
        if binder.is_none()
            && targs.is_none()
            && caps.is_none()
            && args.is_none()
            && let [single] = target
        {
            let is_local_owner = self.caps.is_owner(&single.name)
                || self
                    .lookup_local(&single.name)
                    .is_some_and(|t| matches!(self.infer.shallow_resolve(&t), ITy::Owner(..)));
            let is_handler = self.env.decls.has_handler(&single.name);
            if is_local_owner || (!is_handler && self.lookup_local(&single.name).is_some()) {
                self.read_local(&single.name);
                self.caps.push_activation(self.env, &single.name);
                self.locals.push(HashMap::new());
                let (b, b_ty) = self.lower_block_in_current_scope(body, expected);
                self.locals.pop();
                self.caps.pop_activation();
                self.unify_expected(expected, &b_ty);
                return self.typed(
                    ExprKind::Activate {
                        region: single.name.clone(),
                        body: b,
                    },
                    span,
                    b_ty,
                );
            }
        }

        let Some(h_ident) = self.env.resolve_item_path(target) else {
            return self.error_node(span);
        };
        let mut h_name = h_ident.name.clone();
        let h_span = h_ident.span;
        // `with H::<X>` of an effect-generic `H` installs its instance for `X` (surface.md §3).
        let mut targs = targs;
        if self.env.decls.has_template(&h_name) {
            let hi = (targs.and_then(|ts| ts.last())).map_or(h_span.hi, |t| t.span.hi);
            let at = Span {
                lo: target.first().map_or(h_span.lo, |t| t.span.lo),
                hi,
                ..h_span
            };
            let tparams = self.tparams.clone();
            match self.instance(&h_name, targs, &tparams, at) {
                Some(inst) => (h_name, targs) = (inst, None),
                None => return self.error_node(span),
            }
        }
        let Some(hsig) = self.env.decls.handler(&h_name).cloned() else {
            self.err(SRule::Name, h_span, format!("unknown handler `{h_name}`"));
            return self.error_node(span);
        };

        // A binder that names the region its `Alloc` or `Free` serves is that region's name too,
        // which the surface shadows as Core W does, so it keeps its written name.
        let names_region = Env::is_region_effect(&hsig.effect) && hsig.attrs.region_from.is_none();
        let (surface_name, cap_name) = match binder {
            Some(b) if names_region => (b.name.clone(), b.name.clone()),
            Some(b) => (b.name.clone(), self.unshadowed_cap(&b.name)),
            None => {
                let h = self.fresh_h(&h_name);
                (h.clone(), h)
            }
        };

        let targs = match targs {
            Some(ts) => self.written_targs(ts, &hsig.tparams, span),
            None => {
                let arity = TypeParam::types(&hsig.tparams).count();
                self.fresh_targs(arity, span)
            }
        };
        let inst = self.instantiate(&hsig.tparams, targs);

        let declared_answer = matches!(hsig.answer, HandlerAnswer::Declared(..));
        let handler_answer = hsig.answer.ty().map(|at| inst.ty(at));
        if let (Some(exp), Some(ans)) = (expected, &handler_answer) {
            self.infer.unify(exp, ans);
        }

        // Lower constructor arguments first so their types can constrain `sub` and `rmap`.
        let mut core_args = Vec::new();
        if let Some(arg_exprs) = args {
            for (i, a) in arg_exprs.iter().enumerate() {
                let p_exp = (hsig.fields.get(i)).map(|p| self.infer.resolve(&inst.ty(&p.ty)));
                let (ae, at) = self.lower_expr(a, p_exp.as_ref());
                if let Some(pe) = &p_exp {
                    self.infer.unify(pe, &at);
                }
                core_args.push(ae);
            }
        }

        let mut installed = Vec::new();
        let hsig_icaps: Vec<ICapParam> = hsig.caps.iter().map(ICapParam::from_cap_param).collect();
        let core_caps = self.resolve_callee_caps(&hsig_icaps, &inst, caps, span, &mut installed);

        // Determine the region the new capability serves (if `Alloc`/`Free`).
        let cap_region = if Env::is_region_effect(&hsig.effect) {
            match &hsig.attrs.region_from {
                Some(from_cap) => (hsig.caps.iter())
                    .zip(&core_caps)
                    .find(|(cp, _)| cp.name == *from_cap)
                    .and_then(|(_, ca)| self.cap_arg_region(ca).map(str::to_string)),
                None => Some(cap_name.clone()),
            }
        } else {
            None
        };

        let inst_effect_args: Vec<ITy> = (hsig.effect_args.iter())
            .map(|(t, _)| self.infer.resolve(&inst.ty(t)))
            .collect();
        let full_effect_args = self.env.decls.effect_iargs(&hsig.effect, inst_effect_args);

        let handler_answer = handler_answer.map(|at| self.infer.resolve(&at));
        let body_exp = handler_answer.as_ref().or(expected);

        self.push_scope();
        self.caps.bind(
            self.env,
            CapEntry {
                arg_kind: CapArgKind::Name(cap_name.clone()),
                name: Some(surface_name),
                effect: CapEffect::of(&hsig.effect),
                args: full_effect_args,
                region: cap_region,
                owner_local: None,
                binder: binder.map(|b| b.span),
            },
        );
        let (core_body, body_ty) = self.lower_block_in_current_scope(body, body_exp);
        self.pop_scope();

        let with_ty = match (&body_ty, &handler_answer) {
            (ITy::Never, Some(ans)) => ans.clone(),
            (bt, Some(ans)) => {
                if !self.infer.unify(ans, bt) && declared_answer {
                    let msg = format!(
                        "this `with` body is `{}`; `{h_name}` declares `-> {}`",
                        self.infer.resolve(bt),
                        self.infer.resolve(ans)
                    );
                    self.err(SRule::Type, body.span, msg);
                }
                self.infer.resolve(ans)
            }
            (bt, None) => bt.clone(),
        };
        self.unify_expected(expected, &with_ty);
        let resolved_with_ty = self.infer.resolve(&with_ty);
        let resolved_targs: Vec<(ITy, Span)> = (inst.targs.iter())
            .map(|(t, s)| (self.infer.resolve(t), *s))
            .collect();
        let with_expr = self.mk(
            ExprKind::With {
                cap: cap_name,
                handler: h_name,
                handler_span: h_span,
                targs: Vec::new(),
                caps: core_caps,
                args: core_args,
                body: core_body,
            },
            span,
            resolved_with_ty.clone(),
        );
        self.per.targs_itys.insert(with_expr.id, resolved_targs);
        (
            self.wrap_installed_impls(with_expr, &resolved_with_ty, installed, span),
            resolved_with_ty,
        )
    }

    /// The handler `with H::<X>` at `at` installs, `H` effect-generic (surface.md §3): the
    /// program's instance, or a new one when each trait bound its generic clause puts on an op's
    /// argument or result type resolves here (`cap_resolves`, as a method's would); `None` after
    /// an `S-EffectGeneric` error.
    fn instance(
        &mut self,
        h: &str,
        targs: Option<&[ast::Ty]>,
        tparams: &TpNames,
        at: Span,
    ) -> Option<String> {
        use super::super::generic::{Plan, plan, register};
        let new = match plan(self.env, h, targs, tparams, at)? {
            Plan::Known(name) => return Some(name),
            Plan::New(new) => new,
        };
        let mut ok = true;
        for b in &new.bounds {
            let want = self.env.decls.effect_args(&b.trait_, b.want.clone());
            let want: Vec<ITy> = want.iter().map(ITy::from_ty).collect();
            let snap = self.infer.snapshot();
            let holds = self.cap_resolves(&b.trait_, &want, at, CANON_BOUND_DEPTH);
            self.infer.rollback_to(snap);
            if !holds {
                new.unmet(self.env, b);
                ok = false;
            }
        }
        register(self.env, new, ok, &mut self.instances)
    }

    pub(super) fn lower_call(
        &mut self,
        callee: &ast::Expr,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // Built-in conversions `D::from(x)` and `D::try_from(x)`, `D` fixed-width, `Int`, a
        // float type or `char` (surface.md §10)
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, method_id] = path.as_slice()
            && let Some(conv @ Builtin::Convert(op @ (ConvertOp::From | ConvertOp::TryFrom))) =
                Builtin::from_name(&method_id.name)
            && let Some(dst_kind) = match ty_id.name.as_str() {
                "Int" => Some(ast::TyKind::Int),
                "char" => Some(ast::TyKind::Char),
                s => (IntTy::from_name(s).map(ast::TyKind::Fixed))
                    .or_else(|| FloatTy::from_name(s).map(ast::TyKind::Float)),
            }
        {
            let ty = |kind| ast::Ty {
                kind,
                span: ty_id.span,
            };
            // `char::from(b'a')`: a `u8` is the one integer `from` makes a `char` of, so an
            // unsuffixed literal is one.
            let byte_lit = op == ConvertOp::From
                && dst_kind == ast::TyKind::Char
                && matches!(args, [a] if matches!(a.kind, ast::ExprKind::Int(_, None)));
            let conv_targs = match byte_lit {
                true => vec![ty(ast::TyKind::Fixed(IntTy::U8)), ty(dst_kind)],
                false => vec![ty(dst_kind)],
            };
            return self.lower_builtin_call(conv, Some(&conv_targs), caps, args, span, expected);
        }
        // `char::from_u32(u)`: `try_from<u32, char>(u)`; `char::from_u32_unchecked(u)`, under
        // `unsafe`: `char_from_u32_unchecked(u)` (systems.md §23.2).
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, f] = path.as_slice()
            && ty_id.name == "char"
            && matches!(f.name.as_str(), "from_u32" | "from_u32_unchecked")
        {
            let ty = |kind| ast::Ty {
                kind,
                span: ty_id.span,
            };
            if f.name == "from_u32" {
                let b = Builtin::Convert(ConvertOp::TryFrom);
                let ts = [ty(ast::TyKind::Fixed(IntTy::U32)), ty(ast::TyKind::Char)];
                return self.lower_builtin_call(b, Some(&ts), caps, args, span, expected);
            }
            let b = Builtin::Raw(RawOp::CharFromU32Unchecked);
            return self.lower_builtin_call(b, None, caps, args, span, expected);
        }
        // `f64::from_bits(u)`: `ffrom_bits<f64>(u)`.
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, method_id] = path.as_slice()
            && method_id.name == "from_bits"
            && let Some(ft) = FloatTy::from_name(&ty_id.name)
        {
            let ty = ast::Ty {
                kind: ast::TyKind::Float(ft),
                span: ty_id.span,
            };
            let b = Builtin::Float(FloatOp::FromBits);
            return self.lower_builtin_call(b, Some(&[ty]), caps, args, span, expected);
        }
        // `Simd::<T, N>::op(a)`: a vector built-in (surface.md §10).
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, op_id] = path.as_slice()
            && matches!(ty_id.name.as_str(), "Simd" | "Mask")
        {
            return self.lower_vector_path_call(ty_id, op_id, targs, caps, args, span, expected);
        }
        // `Box::into_inner(b)`: `unbox[c](b)`, the payload moved out of the owned box `b`, its
        // block freed through `c` or the `Free` a drop of `b` would take (surface.md §5).
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, fn_id] = path.as_slice()
            && ty_id.name == "Box"
            && fn_id.name == "into_inner"
        {
            if args.len() != 1 || targs.is_some() {
                let msg = "`Box::into_inner` takes one argument, the box, and no type arguments";
                self.err(SRule::Type, span, msg);
                return self.error_node(span);
            }
            return self.lower_builtin_call(Builtin::Unbox, None, caps, args, span, expected);
        }
        // `Box::new(e)`: `new[c] (e)`, `c` the `Alloc` `new` would take (surface.md §5, §7).
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, new_id] = path.as_slice()
            && ty_id.name == "Box"
            && new_id.name == "new"
        {
            let cap = match caps {
                None => None,
                Some([c]) => Some(c),
                Some(_) => {
                    let msg = "`Box::new` takes at most one capability, its `Alloc`";
                    self.err(SRule::Type, span, msg);
                    return self.error_node(span);
                }
            };
            let [arg] = args else {
                let msg = format!("`Box::new` takes one argument, given {}", args.len());
                self.err(SRule::Type, span, msg);
                return self.error_node(span);
            };
            if targs.is_some() {
                let msg = "`Box::new` takes no type arguments: annotate where the box flows (`let b: Box<T> = Box::new(e)`)";
                self.err(SRule::Type, span, msg);
                return self.error_node(span);
            }
            // `Box::new(|…| …)` where a `Box<dyn Fn…>` is expected is the boxed closure, as the
            // bare literal there is (surface.md §5), not a box of the closure's own type.
            if cap.is_none()
                && matches!(arg.kind, ast::ExprKind::Closure { .. })
                && matches!(
                    expected.map(|t| self.infer.shallow_resolve(t)),
                    Some(ITy::Dyn(..))
                )
            {
                return self.lower_dyn(None, arg, span, expected);
            }
            return self.lower_box_new(cap, arg, span, expected);
        }

        // `type_name::<T>()` (reflection), unless an item or local takes the name; `variants` and
        // `fields` are only a `comptime for` domain.
        if let ast::ExprKind::Name(id) = &callee.kind
            && matches!(id.name.as_str(), "type_name" | "variants" | "fields")
            && self.local(&id.name).is_none()
            && !self.env.scope.names_own_item(id.span.file, &id.name)
        {
            if id.name == "type_name" {
                return self.lower_type_name(targs, args, span, expected);
            }
            let msg = format!(
                "`{}::<T>()` is only the domain of a `comptime for`: `comptime for x in {0}::<T>() {{ … }}`",
                id.name
            );
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        // `T::m(a)`: a trait method without receiver at `Self = T` (surface.md §10).
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [prefix @ .., method_id] = path.as_slice()
            && let Some(cands) = self.env.decls.traits_declaring(&method_id.name).cloned()
            && let Some(self_ty) = self.prefix_self_ty(prefix)
            && !(ty_head(&self_ty).and_then(|h| self.env.decls.inherent_methods(h)))
                .is_some_and(|ms| ms.contains_key(&method_id.name))
            && let Some(r) = self.lower_trait_call(
                &cands, &self_ty, None, method_id, targs, args, span, expected,
            )
        {
            return r;
        }
        // `T::m(a)`: a provided method without receiver at `Self = T`.
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [prefix @ .., method_id] = path.as_slice()
            && self.env.decls.has_provided(&method_id.name)
            && let Some(self_ty) = self.prefix_self_ty(prefix)
            && !(ty_head(&self_ty).and_then(|h| self.env.decls.inherent_methods(h)))
                .is_some_and(|ms| ms.contains_key(&method_id.name))
            && let Some((p, _)) = self.pick_provided(&self_ty, method_id)
        {
            return self
                .lower_provided_call(&p, &self_ty, None, method_id, targs, args, span, expected);
        }
        // `T::m(a)` through a bound, `m` a trait method with type parameters: no op performs it.
        if let ast::ExprKind::Path(path) = &callee.kind
            && let [ty_id, method_id] = path.as_slice()
            && self.tparams.contains(&ty_id.name)
            && let Some(trs) = self
                .env
                .decls
                .traits_declaring_static(&method_id.name)
                .cloned()
        {
            let tr =
                (self.env.decls.trait_sig(&trs[0])).map_or(trs[0].as_str(), |t| &t.surface_name);
            let msg = format!(
                "`{}` is a method of `{tr}` with type parameters, a function of each implementing type and no op of the trait (Core W ops take no type parameters): call it on a type, `Stack::{0}(…)`, not through a bound on `{}`",
                method_id.name, ty_id.name
            );
            self.err(SRule::Type, method_id.span, msg);
            return self.error_node(span);
        }
        // Extract callee name / path; `unseen` a root-module item's name written in another
        // module that does not resolve it, which no item lookup below may take; `resolved` a
        // name an item lookup gave, a `#[builtin]` declaration's included.
        let (callee_name, is_path_variant, unseen, resolved) = match &callee.kind {
            ast::ExprKind::Name(id) => {
                if self.use_local(id).is_some() || is_expr_form(&id.name) {
                    (id.name.clone(), false, false, false)
                } else if let Some(core) = self.env.lookup_in_file(id.span.file, id) {
                    (core, false, false, true)
                } else if self.env.report.ambiguous_at(id.span) {
                    return self.error_node(span);
                } else {
                    let unseen = self.env.scope.root_item_unseen(id.span.file, &id.name);
                    (id.name.clone(), false, unseen, false)
                }
            }
            ast::ExprKind::Path(path) => {
                if let Some((_, vname)) = self.resolve_variant_path(path) {
                    (vname, true, false, false)
                } else if let Some(last) = self.resolve_item_path(path) {
                    (last.name, false, false, true)
                } else {
                    return self.error_node(span);
                }
            }
            _ => return self.lower_value_call(callee, targs, caps, args, span, expected),
        };

        // `Ok(x)` where an enum with its own `Ok` is expected (surface.md §11 "Variant names").
        if let ast::ExprKind::Name(id) = &callee.kind
            && callee_name == id.name
            && self.local(&id.name).is_none()
            && let Some(exp) = expected.map(|t| self.infer.resolve(t))
            && let Some(e) = self.env.shadowed_variant(id, &exp)
        {
            self.errors.push(e);
            return self.error_node(span);
        }
        if is_path_variant {
            return self.lower_variant_construct(
                &callee_name,
                targs,
                caps,
                args,
                false,
                None,
                span,
                expected,
            );
        }

        // Lookup order per surface.md §7:
        // 1. Local value (callback or let-bound closure); one whose type has a closure-trait
        // bound or impl is called through it, as `f.call(a)`, and one whose type has a trait
        // its file names `Fn1` (a bound `Fn(…)` names it there) by that trait's `call`.
        if let Some(local) = self.local(&callee_name).cloned() {
            let callable = self.closure_traits(&local.ty, span);
            let file_fn = match &callable {
                Ok(_) => None,
                Err(base) => self.file_fn_trait(base, span),
            };
            if (callable.is_ok() || file_fn.is_some()) && (targs.is_some() || caps.is_some()) {
                let msg = format!(
                    "`{callee_name}` takes no type arguments or capabilities: it is called through its type's `Fn` bound"
                );
                self.err(SRule::Type, span, msg);
            }
            match (callable, file_fn) {
                (Ok(callable), _) => {
                    return self.lower_closure_trait_call(
                        callee, None, callable, None, args, span, expected,
                    );
                }
                (Err(_), Some(tr)) => {
                    return self.lower_file_fn_call(callee, None, &tr, args, span, expected);
                }
                (Err(_), None) => {}
            }
            self.read_local(&callee_name);
            return self.lower_local_call(&local.core, local.ty, targs, caps, args, span, expected);
        }
        // Core W forms parsed as calls: `event(e)`, `abort(v)` (no item takes either name).
        // `event` takes a `Str` or bytes (decision 4509): an f-string, or a local `String` or
        // `Buf<u8>`, is traced as its `as_bytes()`.
        if callee_name == "event" && targs.is_none() && caps.is_none() && args.len() == 1 {
            let viewed = self.event_bytes_arg(&args[0]);
            let arg = viewed.as_ref().unwrap_or(&args[0]);
            let (arg_e, arg_t) = self.lower_expr(arg, viewed.is_none().then_some(&ITy::Str));
            let bytes = matches!(self.infer.shallow_resolve(&arg_t), ITy::Borrow(_, b, _)
                if matches!(self.infer.shallow_resolve(b), ITy::Bytes(_)));
            if !bytes {
                self.infer.unify(&ITy::Str, &arg_t);
            }
            self.unify_expected(expected, &ITy::Unit);
            return self.typed(ExprKind::Event(Box::new(arg_e)), span, ITy::Unit);
        }
        if callee_name == "abort" && targs.is_none() && caps.is_none() && args.len() == 1 {
            let ans_exp = self.clause_ctx.as_ref().map(|c| c.answer_ty.clone());
            let (arg_e, arg_t) = self.lower_expr(&args[0], ans_exp.as_ref());
            if let Some(ae) = &ans_exp
                && !self.infer.unify(ae, &arg_t)
                && self.clause_ctx.as_ref().is_some_and(|c| c.answer_declared)
            {
                let msg = format!(
                    "`abort` gives `{}`; the handler declares `-> {}`",
                    self.infer.resolve(&arg_t),
                    self.infer.resolve(ae)
                );
                self.err(SRule::Type, args[0].span, msg);
            }
            return self.typed(ExprKind::Abort(Box::new(arg_e)), span, ITy::Never);
        }
        // 2. Item (function, extern, variant)
        if !unseen
            && (self.env.decls.has_fn(&callee_name) || self.env.decls.has_extern(&callee_name))
        {
            return self.lower_fn_call(&callee_name, targs, caps, args, span, expected);
        }
        if !unseen && self.env.decls.is_variant(&callee_name) {
            return self.lower_variant_construct(
                &callee_name,
                targs,
                caps,
                args,
                false,
                None,
                span,
                expected,
            );
        }
        // 3. Built-in: the one a `#[builtin]` declaration the name resolved to declares, or by
        // its bare name one `std::prelude` declares (surface.md §3 "Built-in declarations").
        let builtin = match resolved {
            true => self.env.decls.builtin_fn(&callee_name),
            false => Builtin::from_name(&callee_name).filter(|_| {
                crate::stdlib::builtin_home(&callee_name) == Some(crate::stdlib::PRELUDE)
            }),
        };
        if let Some(b) = builtin {
            // A bare prelude built-in's use, for hover, when `std::prelude` is loaded.
            if let ast::ExprKind::Name(id) = &callee.kind
                && !resolved
                && let Some(f) =
                    (self.env.scope).file_of_module(&[crate::stdlib::NAME, crate::stdlib::PRELUDE])
            {
                let core = self.env.scope.mangle(f, &callee_name);
                self.env.nav.record_use(id.span, Target::Item(core));
            }
            // `replace(&mut v[i], x)` on a view element is the view's own replace.
            if b == Builtin::Replace
                && targs.is_none()
                && caps.is_none()
                && let Some(out) = self.lower_element_replace(args, span, expected)
            {
                return out;
            }
            return self.lower_builtin_call(b, targs, caps, args, span, expected);
        }
        // 4. Bare op
        match resolve_bare_op(self.env, &self.caps, &callee_name, span, &|t| {
            self.infer.resolve(t)
        }) {
            Ok(Some(cap_entry)) => {
                if let Some(ts) = targs
                    && !ts.is_empty()
                {
                    self.err(
                        SRule::Type,
                        span,
                        "effect operations take no type arguments",
                    );
                }
                if let Some(cs) = caps
                    && !cs.is_empty()
                {
                    self.err(
                        SRule::Cap,
                        span,
                        "effect operations take no capability list",
                    );
                }
                let cap_str = cap_entry
                    .name
                    .clone()
                    .unwrap_or_else(|| cap_entry.arg_kind.to_string());
                if let ast::ExprKind::Name(id) = &callee.kind {
                    self.env.nav.record_use(
                        id.span,
                        Target::Op(cap_entry.effect.name().to_string(), id.name.clone()),
                    );
                }
                return self.lower_perform(
                    &cap_str,
                    &cap_entry,
                    &callee_name,
                    args,
                    span,
                    expected,
                );
            }
            Err(e) => {
                match e.provider {
                    Some(effect) => {
                        let args = self.env.decls.effect_iargs(&effect, Vec::new());
                        let from = self.errors.len();
                        self.push_missing(*e.err, &effect, Some(&callee_name), &args, None);
                        // A generic effect's instance is the one the op's arguments select,
                        // not lowered yet: its defaults would name, and fold it under, another
                        // capability (`Throw<Str>` for `throw(Bad::No)`), so each use is
                        // reported alone (`Lack`).
                        let generic = (self.env.decls.effect(&effect))
                            .is_some_and(|d| TypeParam::types(&d.tparams).next().is_some());
                        if generic {
                            self.errors[from..].iter_mut().for_each(|e| e.lack = None);
                        }
                    }
                    None => self.errors.push(*e.err),
                }
                for a in args {
                    let _ = self.lower_expr(a, None);
                }
                return self.error_node(span);
            }
            Ok(None) => {}
        }

        let msg = format!("unknown function `{callee_name}`");
        // A std function's name: reported once per file, naming its `use` when nothing of that
        // name is in scope (`Env::unresolved`): the name as written, which a callee resolved to an
        // item of another kind (an enum called as its variant) holds.
        let hidden = match &callee.kind {
            ast::ExprKind::Name(id) => self.env.hidden_variant(id, &callee_name, &msg),
            _ => None,
        };
        match (&callee.kind, hidden) {
            (_, Some(e)) => self.errors.push(e),
            (ast::ExprKind::Name(id), None) if crate::stdlib::module_of(&id.name).is_some() => {
                self.env.unresolved(id, msg)
            }
            (_, None) => self.err(SRule::Name, callee.span, msg),
        }
        for a in args {
            let _ = self.lower_expr(a, None);
        }
        self.error_node(span)
    }

    /// `event`'s argument as `arg.as_bytes()` when it is text held in memory: an f-string, or
    /// a local (or a borrow of one) holding a `String` or a `Buf<u8>` (decision 4509).
    fn event_bytes_arg(&self, arg: &ast::Expr) -> Option<ast::Expr> {
        let held = |me: &Self, name: &str| {
            let ty = &me.local(name)?.ty;
            let ty = match me.infer.shallow_resolve(ty) {
                ITy::Borrow(_, t, _) => me.infer.shallow_resolve(t),
                t => t,
            };
            match ty {
                ITy::Named(n, _, a) => Some(
                    n == "String__std__string"
                        || (n == "Buf__std__buf"
                            && matches!(
                                a.first().map(|t| me.infer.shallow_resolve(t)),
                                Some(ITy::Fixed(IntTy::U8))
                            )),
                ),
                _ => None,
            }
        };
        let text = match &arg.kind {
            // Without `std::string` the literal reports that alone.
            ast::ExprKind::Interp(_) => self.env.decls.has_fn("String__std__string__as_bytes"),
            ast::ExprKind::Name(id) => held(self, &id.name).unwrap_or(false),
            ast::ExprKind::Borrow(false, e) => match &e.kind {
                ast::ExprKind::Name(id) => held(self, &id.name).unwrap_or(false),
                _ => false,
            },
            _ => false,
        };
        text.then(|| ast::Expr {
            kind: ast::ExprKind::MethodCall {
                recv: Box::new(arg.clone()),
                method: ast::Ident {
                    name: "as_bytes".into(),
                    span: arg.span,
                },
                targs: None,
                args: Vec::new(),
            },
            span: arg.span,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_local_call(
        &mut self,
        callee_name: &str,
        local_ty: ITy,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // A callback, or a `dyn` box or a borrow of one: its capabilities are supplied as a
        // callback's are.
        let mut callee_ty = self.infer.shallow_resolve(&local_ty);
        if let ITy::Borrow(_, inner, _) = callee_ty
            && let ITy::Dyn(..) = self.infer.shallow_resolve(inner)
        {
            callee_ty = self.infer.shallow_resolve(inner);
        }
        if let ITy::Dyn(_, _, _, f) = callee_ty {
            callee_ty = self.infer.shallow_resolve(f);
        }
        let (rps, cb_caps, pts, ret) = match callee_ty {
            ITy::Fn(rps, caps, pts, ret, _, _) => {
                (rps.clone(), caps.clone(), pts.clone(), (**ret).clone())
            }
            _ => (Vec::new(), Vec::new(), Vec::new(), ITy::Error),
        };
        let core_targs: Vec<(ITy, Span)> = targs
            .unwrap_or(&[])
            .iter()
            .map(|t| (self.lower_ity(t), t.span))
            .collect();
        // The callback's region parameters stand for fresh region variables.
        let rmap = (rps.iter())
            .map(|rp| (rp.clone(), self.infer.fresh_reg(self.caps.ambient_region())))
            .collect();
        let inst = Inst {
            targs: Vec::new(),
            sub: ISubst::default(),
            rmap,
            rparams: rps,
        };

        let mut core_args = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let p_exp = pts.get(i).map(|pt| self.infer.resolve(&inst.ity(pt)));
            let before = self.before();
            let (ae, at) = self.lower_expr(a, p_exp.as_ref());
            let (ae, at) = match pts.get(i) {
                Some(pt) => self.weaken_arg(pt, &[], before, ae, at),
                None => (ae, at),
            };
            if let Some(pe) = &p_exp {
                self.infer.unify(pe, &at);
            }
            core_args.push(ae);
        }

        let mut installed = Vec::new();
        let core_caps = self.resolve_callee_caps(&cb_caps, &inst, caps, span, &mut installed);
        let ret_inst = self.infer.resolve(&inst.ity(&ret));
        self.unify_expected(expected, &ret_inst);
        let final_ret = self.infer.resolve(&ret_inst);
        let call_expr = self.mk(
            ExprKind::Call {
                callee: callee_name.to_string(),
                targs: Vec::new(),
                caps: core_caps,
                args: core_args,
            },
            span,
            final_ret.clone(),
        );
        self.per.targs_itys.insert(call_expr.id, core_targs);
        (
            self.wrap_installed_impls(call_expr, &final_ret, installed, span),
            final_ret,
        )
    }

    /// The closure traits `Fn0`–`Fn3` a value of type `ty` is called through, at `ty` through
    /// every `&`: a type parameter's closure-trait bounds, each with the arguments and result it
    /// writes; for a named type, each whose capability resolves (a closure literal's struct, by
    /// its canonical impl). `Err` with that type when there is none.
    fn closure_traits(&mut self, ty: &ITy, span: Span) -> Result<Callable, ITy> {
        let mut base = self.infer.shallow_resolve(ty);
        while let ITy::Borrow(_, inner, _) = base {
            base = self.infer.shallow_resolve(inner);
        }
        let base = base.clone();
        match &base {
            ITy::Param(p) => {
                let mut bounds = (self.tparam_decls.iter())
                    .filter(|tp| tp.name == *p)
                    .flat_map(|tp| tp.bound.canon.iter())
                    .filter_map(|b| {
                        let tr = FN_TRAITS.iter().find(|t| **t == b.effect)?;
                        Some((*tr, b.args.iter().map(|(t, _)| t.clone()).collect()))
                    });
                match bounds.next() {
                    Some(head) => Ok(Callable::Bounds {
                        param: p.clone(),
                        bounds: NonEmpty {
                            head,
                            tail: bounds.collect(),
                        },
                    }),
                    None => Err(base),
                }
            }
            ITy::Named(..) => {
                // Only the closure traits the program loaded (std is materialised on demand).
                let declaring =
                    (self.env.decls.traits_declaring("call").cloned()).unwrap_or_default();
                let loaded: crate::fxhash::FxSet<&str> =
                    declaring.iter().map(String::as_str).collect();
                let resolving: Vec<&'static str> = (FN_TRAITS.iter().copied())
                    .filter(|tr| loaded.contains(tr))
                    .filter(|tr| self.trait_resolves(tr, &base, span))
                    .collect();
                let mut traits = resolving.into_iter();
                match traits.next() {
                    Some(head) => Ok(Callable::Impls {
                        ty: base.clone(),
                        traits: NonEmpty {
                            head,
                            tail: traits.collect(),
                        },
                    }),
                    None => Err(base),
                }
            }
            _ => Err(base),
        }
    }

    /// Whether a trait other than the closure traits has a method `call`, required or
    /// provided, whose capability resolves at `ty`: a user trait's `call` (a blanket impl's, a
    /// provided one on a type parameter or `Self`), which a method call `x.call()` names.
    fn other_call_resolves(&mut self, ty: &ITy, span: Span) -> bool {
        let required = (self.env.decls.traits_declaring("call").cloned()).unwrap_or_default();
        let provided = (self.env.decls.provided("call").cloned()).unwrap_or_default();
        let traits: Vec<&String> = (required.iter())
            .chain(provided.iter().map(|p| &p.trait_))
            .filter(|tr| !FN_TRAITS.contains(&tr.as_str()))
            .collect();
        traits
            .into_iter()
            .any(|tr| self.trait_resolves(tr, ty, span))
    }

    /// Whether `ty` has a trait its file names `Fn0`–`Fn3`, not `std::fun`'s, whose `call`
    /// resolves at it: a bound written `Fn(…)` names such a trait where the file declares one
    /// (surface.md §10), so a call `f(x)` names its method.
    fn file_fn_trait(&mut self, ty: &ITy, span: Span) -> Option<String> {
        let declaring = (self.env.decls.traits_declaring("call").cloned()).unwrap_or_default();
        let named: Vec<&String> = (declaring.iter())
            .filter(|tr| !FN_TRAITS.contains(&tr.as_str()))
            .filter(|tr| {
                (self.env.decls.trait_sig(tr)).is_some_and(|t| {
                    ["Fn0", "Fn1", "Fn2", "Fn3"].contains(&t.surface_name.as_str())
                })
            })
            .collect();
        (named.into_iter())
            .find(|tr| self.trait_resolves(tr, ty, span))
            .cloned()
    }

    /// `f(a…)` where `f`'s type, `ty` through every `&`, has a trait of its file named
    /// `Fn0`–`Fn3` (`file_fn_trait`): the method call `f.call(a…)`, `f` lowered here unless
    /// `recv` holds it already.
    #[allow(clippy::too_many_arguments)]
    fn lower_file_fn_call(
        &mut self,
        callee: &ast::Expr,
        recv: Option<LoweredRecv>,
        tr: &str,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let lowered = recv.unwrap_or_else(|| self.lower_receiver(callee));
        // Another number of arguments than the trait's `call` takes is the callee's, as under
        // `std::fun`'s traits, not a method's the author did not write.
        let takes = (self.env.decls.trait_sig(tr))
            .and_then(|t| t.methods.iter().find(|m| m.name == "call"))
            .map(|m| m.params.len() - usize::from(m.recv.is_some()));
        if let Some(n) = takes.filter(|&n| n != args.len()) {
            let what = written(callee).map_or("the callee".to_string(), |w| format!("`{w}`"));
            let noun = if n == 1 { "argument" } else { "arguments" };
            let msg = format!("{what} takes {n} {noun}, {} given", args.len());
            self.err(SRule::Type, span, msg);
            for a in args {
                let _ = self.lower_expr(a, None);
            }
            return self.error_node(span);
        }
        let method = Self::call_ident(callee);
        self.made.push(Made::Callee {
            call: span,
            callee: callee.span,
        });
        self.method_on(callee, lowered, None, &method, None, args, span, expected)
    }

    /// The method `call` a call `f(a…)` names, at the empty span after `f`, which navigation
    /// leaves to `f`.
    fn call_ident(callee: &ast::Expr) -> ast::Ident {
        ast::Ident {
            name: "call".into(),
            span: Span {
                lo: callee.span.hi,
                ..callee.span
            },
        }
    }

    /// `e` lowered as a method's receiver, a place where it is one.
    fn lower_receiver(&mut self, e: &ast::Expr) -> LoweredRecv {
        let before = self.before();
        let (expr, ty) = self.lower_place_or_expr(e);
        LoweredRecv {
            ref_depth: self.ref_depth(&ty),
            expr,
            ty,
            before,
            derefs_above: 0,
        }
    }

    /// `f(a…)`, or `f.call(a…)` with `method` its written `call`, on a value whose type has the
    /// closure traits `callable` (`closure_traits`): a call of method `call` of the one taking
    /// as many arguments as `a…`, through a type parameter's bound as written (its argument
    /// types typing and weakening the arguments), `f` lowered here unless `recv` holds it
    /// already and taken as that method takes it, `&mut` (surface.md §5). A call no trait's
    /// arity fits is `S-Type`, naming the arities and bounds; so is one whose arguments fit no
    /// one of several bounds of its arity.
    #[allow(clippy::too_many_arguments)]
    fn lower_closure_trait_call(
        &mut self,
        callee: &ast::Expr,
        recv: Option<LoweredRecv>,
        callable: Callable,
        method: Option<&ast::Ident>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let lowered = recv.unwrap_or_else(|| self.lower_receiver(callee));
        let what = written(callee).map_or("the callee".to_string(), |w| format!("`{w}`"));
        let n = args.len();
        // `Err(None)`: an argument's own error, reported where it is lowered again below.
        let chosen: Result<(&'static str, Option<Vec<Ty>>), Option<String>> = match &callable {
            // An associated type's stand-in, `I__Item` for `I::Item`: no row names its bound's.
            Callable::Bounds { param, .. } if param.contains("__") => Err(Some(format!(
                "{what} is not callable here: its type `{}` is an associated type, and no row can name what its `Fn` bound performs; take the callback as a type parameter of its own, `F: Fn(…)`, with `F::E` in the row",
                param.replacen("__", "::", 1)
            ))),
            Callable::Bounds { param, bounds } => {
                let fits: Vec<&FnBoundAt> =
                    bounds.iter().filter(|(tr, _)| fn_arity(tr) == n).collect();
                match fits[..] {
                    [] => Err(Some(self.arity_message(&what, &callable, n))),
                    [(tr, b)] => Ok((tr, Some(b.clone()))),
                    [first, ref rest @ ..] => {
                        let several = NonEmpty {
                            head: first.clone(),
                            tail: rest.iter().map(|t| (*t).clone()).collect(),
                        };
                        (self.fitting_bound(&what, param, several, args))
                            .map(|(tr, b)| (tr, Some(b)))
                    }
                }
            }
            // A named type has each closure trait once: one arity, one trait.
            Callable::Impls { traits, .. } => match traits.iter().find(|tr| fn_arity(tr) == n) {
                Some(tr) => Ok((tr, None)),
                None => Err(Some(self.arity_message(&what, &callable, n))),
            },
        };
        let (tr, bound) = match chosen {
            Ok(chosen) => chosen,
            Err(msg) => {
                if let Some(msg) = msg {
                    self.err(SRule::Type, span, msg);
                }
                for a in args {
                    let _ = self.lower_expr(a, None);
                }
                return self.error_node(span);
            }
        };
        let synth = Self::call_ident(callee);
        if method.is_none() {
            self.made.push(Made::Callee {
                call: span,
                callee: callee.span,
            });
        }
        let method = method.unwrap_or(&synth);
        let tr = [tr.to_string()];
        let self_ty = callable.self_ty();
        let call = (&tr[..], &self_ty, Some((callee, lowered)), method, None);
        let out = self.lower_trait_call_bound(call, bound.as_deref(), args, span, expected);
        self.made.push(Made::Method { call: span });
        out.expect("a closure trait declares `call`")
    }

    /// S-Type's message at a call of `what` with `given` arguments, which no arity of the
    /// closure traits `callable` takes: the arities, and a type parameter's bounds as written.
    fn arity_message(&self, what: &str, callable: &Callable, given: usize) -> String {
        let takes = callable.arities();
        let noun = match (takes.head, takes.tail.is_empty()) {
            (1, true) => "argument",
            _ => "arguments",
        };
        let takes = takes.map(usize::to_string);
        let why = match callable {
            Callable::Bounds { param, bounds } => {
                let p = tparam_text(param);
                let texts = bounds.map(|(_, b)| format!("`{}`", fn_bound_text(b)));
                match texts.tail.is_empty() {
                    true => format!(": its type `{p}` has the bound {}", texts.head),
                    false => format!(": its type `{p}` has the bounds {}", listed(&texts, "and")),
                }
            }
            Callable::Impls { .. } => String::new(),
        };
        format!(
            "{what} takes {} {noun}, {given} given{why}",
            listed(&takes, "or")
        )
    }

    /// Of `several` bounds of type parameter `param` taking as many arguments as `args`, the one
    /// the arguments' types fit, each as it is or weakened as a `fn` item's argument is (§8),
    /// the arguments lowered only to read their types; a message naming the bounds where none or
    /// more than one fits, none where an argument's own lowering failed (its error is its own).
    fn fitting_bound(
        &mut self,
        what: &str,
        param: &str,
        several: NonEmpty<FnBoundAt>,
        args: &[ast::Expr],
    ) -> Result<FnBoundAt, Option<String>> {
        let m = self.mark();
        self.push_stmt();
        let tys: Vec<ITy> = args.iter().map(|a| self.lower_expr(a, None).1).collect();
        if (tys.iter()).any(|t| matches!(self.infer.shallow_resolve(t), ITy::Error)) {
            self.temps.pop();
            self.rollback(m);
            return Err(None);
        }
        let mut fitting = Vec::new();
        for (tr, written) in several.iter() {
            let snap = self.infer.snapshot();
            let fits =
                (tys.iter().zip(written)).all(|(at, w)| self.fits_weakened(at, &ITy::from_ty(w)));
            self.infer.rollback_to(snap);
            if fits {
                fitting.push((*tr, written.clone()));
            }
        }
        self.temps.pop();
        self.rollback(m);
        if let [_] = &fitting[..] {
            return Ok(fitting.remove(0));
        }
        let bounds = listed(
            &several.map(|(_, b)| format!("`{}`", fn_bound_text(b))),
            "and",
        );
        let p = tparam_text(param);
        let n = args.len();
        let noun = if n == 1 { "argument" } else { "arguments" };
        Err(Some(match fitting.is_empty() {
            true => format!(
                "the arguments of {what} fit none of its type `{p}`'s bounds of {n} {noun}, {bounds}"
            ),
            false => format!(
                "the arguments of {what} fit more than one of its type `{p}`'s bounds of {n} {noun}, {bounds}: write their types, as `1u8` for a literal"
            ),
        }))
    }

    /// Whether an argument of type `at` fits a parameter written `w`: as it is, or weakened as
    /// a `fn` item's argument is (`weaken_arg`), an `&mut T` where `&T` is written and an `&`
    /// of `Box`es of `T` where `&T` is. What fits stays unified; a failed attempt is undone.
    fn fits_weakened(&mut self, at: &ITy, w: &ITy) -> bool {
        let attempt = |s: &mut Self, a: &ITy, b: &ITy| {
            let snap = s.infer.snapshot();
            let ok = s.infer.unify_up_to_regions(a, b);
            match ok {
                true => s.infer.commit(snap),
                false => s.infer.rollback_to(snap),
            }
            ok
        };
        if attempt(self, at, w) {
            return true;
        }
        let at = self.infer.resolve(at);
        let (ITy::Borrow(am, a0, _), ITy::Borrow(pm, w0, _)) = (&at, w) else {
            return false;
        };
        if *pm == Mutability::Mut && *am != Mutability::Mut {
            return false;
        }
        let mut t = (**a0).clone();
        loop {
            if attempt(self, &t, w0) {
                return true;
            }
            match self.infer.resolve(&t) {
                ITy::Boxed(_, inner) => t = *inner,
                _ => return false,
            }
        }
    }

    /// `(e)(args)`: with `e` a place holding a `dyn` box, or a borrow of one (`(self.f)(x)`),
    /// `{ let __bcN = &e; __bcN(args) }`, `&mut e` for a `dyn mut` box; with `e` of a type that
    /// has a closure-trait bound or impl, `e.call(args)` (surface.md §5).
    #[allow(clippy::too_many_arguments)]
    fn lower_value_call(
        &mut self,
        callee: &ast::Expr,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // `Some(Some(m))` a `dyn` box, `Some(None)` a borrow of one, `None` neither.
        let held = self.peek(callee, |s, t| match s.infer.shallow_resolve(t) {
            ITy::Dyn(_, m, _, _) => Some(Some(*m)),
            ITy::Borrow(_, inner, _) if matches!(s.infer.shallow_resolve(inner), ITy::Dyn(..)) => {
                Some(None)
            }
            _ => None,
        });
        // Any other callee is lowered as a receiver and called through its type's closure-trait
        // bound or impl, or a trait its file names `Fn1`. The grammar writes no type arguments
        // or capabilities after a parenthesised callee.
        let Some(borrow) = held else {
            let lowered = self.lower_receiver(callee);
            return match self.closure_traits(&lowered.ty, span) {
                Ok(callable) => {
                    let recv = Some(lowered);
                    self.lower_closure_trait_call(
                        callee, recv, callable, None, args, span, expected,
                    )
                }
                Err(base) => match self.file_fn_trait(&base, span) {
                    Some(tr) => {
                        let recv = Some(lowered);
                        self.lower_file_fn_call(callee, recv, &tr, args, span, expected)
                    }
                    None => {
                        self.err(
                            SRule::Name,
                            callee.span,
                            "callee must be a name, a path, a place holding a `dyn` box or a value whose type has an `Fn` bound",
                        );
                        self.error_node(span)
                    }
                },
            };
        };
        self.next_b += 1;
        let name = format!("__bc{}", self.next_b);
        let cspan = callee.span;
        let init = match borrow {
            Some(m) => ast::Expr {
                kind: ast::ExprKind::Borrow(m.is_mut(), Box::new(callee.clone())),
                span: cspan,
            },
            None => callee.clone(),
        };
        let bind = ast::Stmt::Let {
            name: ast::Ident {
                name: name.clone(),
                span: cspan,
            },
            ty: None,
            init,
            span: cspan,
        };
        let call = ast::Expr {
            kind: ast::ExprKind::Call {
                callee: Box::new(Self::name_ast(&name, cspan)),
                targs: targs.map(<[_]>::to_vec),
                caps: caps.map(<[_]>::to_vec),
                args: args.to_vec(),
            },
            span,
        };
        let block = ast::Block {
            stmts: vec![bind],
            tail: Some(Box::new(call)),
            span,
            end: span,
        };
        let e = ast::Expr {
            kind: ast::ExprKind::Block(block),
            span,
        };
        self.lower_expr(&e, expected)
    }

    /// The polymorphic `lock.with_lock(&m, |x: &mut T| -> U { … })`; `m.with_lock(|x| …)` on a
    /// `Mutex` `m` is it with `l` the `Lock` capability §7 resolves.
    fn lower_lock_perform(
        &mut self,
        lock: &str,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let mut core_args = Vec::new();
        let elem_var = self.infer.fresh_var(span, false);
        let ret_var = match expected {
            Some(e) => e.clone(),
            None => self.infer.fresh_var(span, true),
        };
        if let Some(a0) = args.first() {
            let m_exp = ITy::Borrow(
                Mutability::Shared,
                Box::new(ITy::Mutex(Box::new(elem_var.clone()))),
                None,
            );
            let (e0, t0) = self.lower_expr(a0, Some(&m_exp));
            self.infer.unify(&m_exp, &t0);
            core_args.push(e0);
        }
        if let Some(a1) = args.get(1) {
            let resolved_elem = self.infer.resolve(&elem_var);
            // A payload holding its home's owner is homed in the mutex's own region, which the
            // callback binds: `for<r: region> fn(&mut T[r]) -> U` (core.md R-Home clause 15).
            let (rparams, param) = match resolved_elem {
                ITy::Named(n, _, targs) if self.env.decls.owns_home(&n) => {
                    let r = Some(IRegion::Named("r".to_string()));
                    (vec!["r".to_string()], ITy::Named(n, r, targs))
                }
                t => (Vec::new(), t),
            };
            let cb_exp = ITy::Fn(
                rparams,
                Vec::new(),
                vec![ITy::Borrow(Mutability::Mut, Box::new(param), None)],
                Box::new(ret_var.clone()),
                None,
                false,
            );
            let (e1, t1) = self.lower_expr(a1, Some(&cb_exp));
            self.infer.unify(&cb_exp, &t1);
            core_args.push(e1);
        }
        for extra in args.iter().skip(2) {
            let (ee, _) = self.lower_expr(extra, None);
            core_args.push(ee);
        }
        let resolved_ret = self.infer.resolve(&ret_var);
        self.unify_expected(expected, &resolved_ret);
        let perform = ExprKind::Perform {
            cap: lock.to_string(),
            op: "with_lock".to_string(),
            args: core_args,
        };
        self.typed(perform, span, resolved_ret)
    }

    fn lower_perform(
        &mut self,
        cap_name: &str,
        cap_entry: &CapEntry,
        op_name: &str,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if cap_entry.effect == CapEffect::Root(RootEffect::Lock) && op_name == "with_lock" {
            return self.lower_lock_perform(cap_name, args, span, expected);
        }

        let op_info = self
            .env
            .decls
            .effect(cap_entry.effect.name())
            .and_then(|ed| {
                let sub = subst_for(&ed.tparams, &cap_entry.args);
                let op_decl = self.env.decls.op_decl(cap_entry.effect.name(), op_name)?;
                let pts: Vec<ITy> = op_decl
                    .params
                    .iter()
                    .map(|p| subst_ty_to_ity(&p.ty, &sub))
                    .collect();
                let declared: Vec<ITy> = (op_decl.params.iter())
                    .map(|p| ITy::from_ty(&p.ty))
                    .collect();
                let ret = match op_decl.kind {
                    Kind::Raise | Kind::Terminal => ITy::Never,
                    _ => subst_ty_to_ity(&op_decl.ret, &sub),
                };
                Some((pts, declared, ed.tparams.clone(), ret))
            });

        let (pts, declared, tparams, op_ret) = match op_info {
            Some(info) => info,
            None => (Vec::new(), Vec::new(), Vec::new(), ITy::Error),
        };

        self.unify_expected(expected, &op_ret);

        let mut core_args = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let p_exp = pts.get(i).map(|t| self.infer.resolve(t));
            let before = self.before();
            let (ae, at) = self.lower_expr(a, p_exp.as_ref());
            let (ae, at) = match declared.get(i) {
                Some(p) => self.weaken_arg(p, &tparams, before, ae, at),
                None => (ae, at),
            };
            if let Some(pe) = &p_exp {
                self.infer.unify(pe, &at);
            }
            core_args.push(ae);
        }

        let resolved_ret = self.infer.resolve(&op_ret);
        self.unify_expected(expected, &resolved_ret);
        self.typed(
            ExprKind::Perform {
                cap: cap_name.to_string(),
                op: op_name.to_string(),
                args: core_args,
            },
            span,
            resolved_ret,
        )
    }

    pub(super) fn lower_method_call(
        &mut self,
        recv: &ast::Expr,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        // Per surface.md §5: `x.m(a)` is a perform when `x` is a capability; else a method call (§10).
        if let ast::ExprKind::Name(cap_id) = &recv.kind {
            self.use_cap(&cap_id.name, cap_id.span);
        }
        if let ast::ExprKind::Name(cap_id) = &recv.kind
            && let Some((cap_name, cap_entry)) = self.perform_target(cap_id, method, span)
        {
            if let Some(ts) = targs
                && !ts.is_empty()
            {
                self.err(
                    SRule::Type,
                    span,
                    "effect operations take no type arguments",
                );
            }
            return self.lower_perform(&cap_name, &cap_entry, &method.name, args, span, expected);
        }
        // A stored closure's row is supplied by effect where it is pulled: a capability the
        // enclosing function names is not in its scope (design decision 74).
        if let ast::ExprKind::Name(id) = &recv.kind
            && self.closure_hidden.contains(&id.name)
            && self.local(&id.name).is_none()
        {
            let msg = format!(
                "`{}` names a capability of the enclosing function; perform the effect by its op, `{}(…)`",
                id.name, method.name
            );
            self.err(SRule::Cap, id.span, msg);
            for a in args {
                let _ = self.lower_expr(a, None);
            }
            return self.error_node(span);
        }
        self.lower_receiver_method_call(recv, method, targs, args, span, expected)
    }

    /// The capability `x.op(…)` performs on, `x` a name: the capability the program named `x`
    /// (a `with x = …`, a row's `x: E`, `finally[x]`), else the one §7 supplies for effect `x`.
    /// A row atom `with E` is named after its effect, so `E.op()` takes a capability providing
    /// `E` bound inside the atom's row (an inner `with`) over the atom itself.
    fn perform_target(
        &mut self,
        id: &ast::Ident,
        method: &ast::Ident,
        span: Span,
    ) -> Option<(String, CapEntry)> {
        let named = self.caps.lookup_by_name(&id.name).cloned();
        let by_effect = match (&named, self.local(&id.name)) {
            (Some(e), _) if e.binder.is_some() => None,
            (_, None) => self.effect_named_cap(id, method, span),
            (_, Some(_)) => None,
        };
        match (named, by_effect) {
            (Some(e), Some((n, _))) if self.caps.frame_of(&n) <= self.caps.frame_of(&id.name) => {
                Some((id.name.clone(), e))
            }
            (Some(e), None) => {
                let op = Target::Op(e.effect.name().to_string(), method.name.clone());
                self.env.nav.record_use(method.span, op);
                Some((id.name.clone(), e))
            }
            (_, by_effect) => by_effect,
        }
    }

    /// `E.op(…)` with `E` an effect (not a trait) declaring `op` and no capability the program
    /// named `E`: the capability §7 supplies for a parameter of effect `E`, the innermost
    /// providing it, through inclusion too (surface.md §5). `None`, with inference untouched,
    /// when there is none: `E` is then looked up as a value.
    fn effect_named_cap(
        &mut self,
        eff_id: &ast::Ident,
        method: &ast::Ident,
        span: Span,
    ) -> Option<(String, CapEntry)> {
        let file = eff_id.span.file;
        if !self.env.peek_effect_in(file, &eff_id.name) {
            return None;
        }
        let q = ast::QualName::bare(eff_id.clone());
        let core = self.env.resolve_effect_atom_in(file, &q)?;
        let decl = self.env.decls.effect(&core)?;
        if self.env.decls.is_trait(&core) || !decl.ops.iter().any(|o| o.name == method.name) {
            return None;
        }
        let arity = (decl.tparams.iter())
            .filter(|tp| tp.bound.sort == ParamSort::Type)
            .count();
        let snap = self.infer.snapshot();
        let fresh = (0..arity)
            .map(|_| self.infer.fresh_var(span, false))
            .collect();
        let want = self.env.decls.effect_iargs(&core, fresh);
        let infer = &mut self.infer;
        let found = resolve_cap_param(&self.caps, &core, &want, None, &[], span, &mut |w, g| {
            infer.trial_unify_up_to_regions(w, g)
        });
        let entry = match found.map(|c| c.kind) {
            Ok(CapArgKind::Name(n)) => self.caps.lookup_by_name(&n).cloned().map(|e| (n, e)),
            _ => None,
        };
        if entry.is_none() {
            self.infer.rollback_to(snap);
            return None;
        }
        (self.env.nav).record_use(method.span, Target::Op(core, method.name.clone()));
        entry
    }

    fn lower_receiver_method_call(
        &mut self,
        recv: &ast::Expr,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let mname = method.name.as_str();
        if let Some(out) = self.lower_array_method(recv, mname, targs, args, span, expected) {
            return out;
        }
        let indexed = match &recv.kind {
            ast::ExprKind::Index { base, index } => {
                match index_recv(self, recv, base, index, mname) {
                    IndexRecv::Len => {
                        let mut full = vec![recv.clone()];
                        full.extend_from_slice(args);
                        return self.lower_buf_method(&full, mname, targs, span, expected);
                    }
                    IndexRecv::Byte => None,
                    IndexRecv::Elem => Some(false),
                    IndexRecv::Range => Some(true),
                }
            }
            _ => indexed_place(recv).then_some(false),
        };
        // A receiver whose place has an index step is lowered for the use its method makes of it
        // (`recv_use`): one the method borrows is the borrow `&v[i].f` (`&mut v[i].f`), each index
        // step of which takes its container as the borrow does (`lower_place`), so no element is
        // copied and a `&mut self` method changes it in place. A range, a view, is borrowed
        // whatever its method.
        if let Some(ranged) = indexed {
            let m = match self.recv_use(recv, method, targs, args, span, expected) {
                PlaceUse::Borrow(m) => Some(m),
                _ if ranged => Some(Mutability::Shared),
                _ => None,
            };
            if let Some(m) = m {
                let borrowed = ast::Expr {
                    kind: ast::ExprKind::Borrow(m.is_mut(), Box::new(recv.clone())),
                    span: recv.span,
                };
                let r = &borrowed;
                return self.lower_receiver_method_call(r, method, targs, args, span, expected);
            }
        }
        // `e.expect(…)` (`e.unwrap()`) where a type in a region is expected: `e` is lowered
        // expecting its payload to be that type and bound first, as `e?`'s operand is.
        if matches!(mname, "expect" | "unwrap")
            && let Some(hint) = self.try_operand_hint(recv, span, expected)
        {
            let before = self.before();
            let (expr, ty, held) = self.hold_operand(recv, &hint);
            let lowered = LoweredRecv {
                ref_depth: 0,
                expr,
                ty,
                before,
                derefs_above: 0,
            };
            let out = self.method_on(recv, lowered, None, method, targs, args, span, expected);
            return self.held_by(held, out, span);
        }
        // The receiver is lowered once, as a place, and its type, through every `&`, picks the
        // method: a built-in, else an inherent method, else a trait's (`method_on`).
        let before = self.before();
        let (expr, ty) = self.lower_place_or_expr(recv);
        let lowered = LoweredRecv {
            ref_depth: self.ref_depth(&ty),
            expr,
            ty,
            before,
            derefs_above: 0,
        };
        self.method_on(recv, lowered, None, method, targs, args, span, expected)
    }

    /// The use method `method` makes of receiver `recv`, a place with an index step on its path:
    /// `Borrow(m)` where it borrows the receiver (`&self`, `&mut self`, or a built-in's borrowed
    /// receiver), else `Read`. The call is lowered once with the receiver borrowed in place, so
    /// its type is found whatever its elements are, and `method_on` picks the method by that type
    /// as it picks any; then it is undone, and the use kept once the receiver's type is known
    /// (`seen`), so each look at the call that writes `recv` runs one trial between them. A
    /// receiver lowered meanwhile is read without looking.
    #[allow(clippy::too_many_arguments)]
    fn recv_use(
        &mut self,
        recv: &ast::Expr,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> PlaceUse {
        if self.recv_probe.is_some() {
            return PlaceUse::Read;
        }
        if let Some(u) = self.seen(recv, |s| match s {
            Seen::Use(u) => Some(*u),
            _ => None,
        }) {
            return u;
        }
        #[cfg(test)]
        super::TRIALS.with(|n| n.set(n.get() + 1));
        let mark = self.mark();
        self.push_stmt();
        self.recv_probe = Some(RecvProbe {
            recv: std::ptr::from_ref(recv),
            found: PlaceUse::Read,
        });
        let before = self.before();
        let (expr, ty) = self.lower_place(recv, PlaceUse::Borrow(Mutability::Shared), None);
        let known = !self.infer.has_unsolved(&ty);
        let lowered = LoweredRecv {
            ref_depth: self.ref_depth(&ty),
            expr,
            ty,
            before,
            derefs_above: 0,
        };
        self.method_on(recv, lowered, None, method, targs, args, span, expected);
        let found = self.recv_probe.take().map_or(PlaceUse::Read, |p| p.found);
        // Not `pop_stmt`: the reads are undone with the rest.
        self.temps.pop();
        self.rollback(mark);
        if known {
            self.see(recv, Seen::Use(found));
        }
        found
    }

    /// The `&` layers above `ty`'s own type.
    fn ref_depth(&self, ty: &ITy) -> usize {
        let mut base_ty = self.infer.shallow_resolve(ty);
        let mut depth = 0;
        while let ITy::Borrow(_, inner, _) = base_ty {
            base_ty = self.infer.shallow_resolve(inner);
            depth += 1;
        }
        depth
    }

    /// `x.m(a)` on the lowered receiver `x`: a built-in, an inherent method or a trait's of its
    /// type through every `&`; failing those, on a `Box<T>`, `Rc<T>` or `Arc<T>`, the method of
    /// `T` on `*x`, as Rust's auto-deref finds it (surface.md §10). `outer` is the pointer type
    /// an auto-deref came from, which an unknown method is reported on.
    #[allow(clippy::too_many_arguments)]
    fn method_on(
        &mut self,
        recv: &ast::Expr,
        lowered: LoweredRecv,
        outer: Option<ITy>,
        method: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let mname = method.name.as_str();
        let ref_depth = lowered.ref_depth;
        let mut base_ty = self.infer.shallow_resolve(&lowered.ty);
        while let ITy::Borrow(_, inner, _) = base_ty {
            base_ty = self.infer.shallow_resolve(inner);
        }
        let base_ty = base_ty.clone();
        let pointee = match &base_ty {
            ITy::Boxed(_, inner) | ITy::Rc(_, _, inner) => Some(self.infer.resolve(inner)),
            _ => None,
        };
        if let Some((target, mut pass)) = self.builtin_method(&lowered.ty, mname) {
            self.check_reduce_name(&base_ty, mname, method.span);
            // `len` reads the field `len` of its receiver: one that is no place (`mk().len()`,
            // `f(&v).len()`, the `&w[1..]` of `w[1..].len()`) is bound first, from where the
            // receiver began, as `lower_field_base` binds a reference.
            let mut lowered = lowered;
            if matches!((&target, pass), (MethodBuiltin::Buf, None)) {
                let LoweredRecv { before, ty, .. } = &lowered;
                let (before, ty) = (*before, ty.clone());
                lowered.expr = self.hoist_borrowed_temp(before, lowered.expr, &ty, recv.span);
            }
            // A built-in that borrows its receiver takes a borrowed one as it is.
            if ref_depth > 0 && pass != Some(ast::RecvKind::Value) {
                pass = None;
            }
            let recv_expr = self.adapt_method_receiver(recv, lowered, pass, recv.span);
            let mut full = vec![self.lowered_ast(recv_expr)];
            full.extend_from_slice(args);
            return match target {
                // A byte built-in takes no type arguments.
                MethodBuiltin::Call(b @ Builtin::Bytes(_)) => {
                    self.lower_builtin_call(b, None, None, &full, span, expected)
                }
                MethodBuiltin::Call(b) => {
                    self.lower_builtin_call(b, targs, None, &full, span, expected)
                }
                MethodBuiltin::Buf => self.lower_buf_method(&full, mname, targs, span, expected),
                MethodBuiltin::WithLock => {
                    let lock = self.perform_cap(LOCK, &[], span);
                    self.lower_lock_perform(&lock, &full, span, expected)
                }
            };
        }

        // An unsuffixed literal receiver settles to its default type (`Int`, `u8` for a byte
        // literal, `f64`), as it does for a built-in method (`5.checked_add(1)`), when that type
        // has an inherent method `m`: `7.checked_neg()` is `std::num`'s, `2.0.sin()`
        // `std::math`'s (decision 10490), `b'a'.reverse_bits()` `u8`'s.
        let settles = (self.infer.literal_default(&base_ty).as_ref())
            .and_then(ty_head)
            .and_then(|h| self.env.decls.inherent_methods(h))
            .is_some_and(|ms| ms.contains_key(mname));
        let base_ty = if settles {
            self.infer.default_literal(&base_ty)
        } else {
            base_ty
        };
        // An inherent method of `base_ty`.
        if let Some(head) = ty_head(&base_ty)
            && let Some(im) = self
                .env
                .decls
                .inherent_methods(head)
                .and_then(|ms| ms.get(mname))
                .cloned()
        {
            let from_file = span.file;
            if im.file != from_file && !im.public {
                self.env
                    .err(SRule::Name, method.span, format!("`{mname}` is private"));
            }
            let recv_expr = self.adapt_method_receiver(recv, lowered, im.recv, recv.span);
            self.env
                .nav
                .record_use(method.span, Target::Item(im.core_fn.clone()));
            self.made.push(Made::Method { call: span });
            return self.lower_inherent_method_call(
                &im.core_fn,
                im.type_tparams,
                im.method_tparams,
                recv_expr,
                targs,
                args,
                span,
                expected,
            );
        }
        // `f.call(a)` where no other trait's `call` resolves at the receiver's type: the closure
        // trait taking as many arguments as the call passes, as `f(a)` takes it. Where one does,
        // the ordinary lookup below decides, as it does between any traits (the file's own is
        // kept). A `fn` value or a `dyn` box, or a type parameter with no `Fn` bound, has no
        // `call` then.
        if mname == "call" && targs.is_none() {
            let closure = self.closure_traits(&lowered.ty, span);
            let other = match &closure {
                Ok(callable) => self.other_call_resolves(&callable.self_ty(), span),
                Err(ty) => self.other_call_resolves(ty, span),
            };
            match closure {
                _ if other => {}
                Ok(callable) => {
                    let (recv_, m) = (Some(lowered), Some(method));
                    return self
                        .lower_closure_trait_call(recv, recv_, callable, m, args, span, expected);
                }
                Err(base) => {
                    let what = written(recv);
                    let missing = match &base {
                        // A `fn` value or a `dyn` box is called as it is, `f(a)`.
                        ITy::Fn(..) | ITy::Dyn(..) => what.as_ref().map(|w| {
                            let call = match &recv.kind {
                                ast::ExprKind::Name(_) => format!("{w}(…)"),
                                _ => format!("({w})(…)"),
                            };
                            format!(
                                "`{w}` is a closure value, called as `{call}`: `call` is the method of a type with an `Fn` bound"
                            )
                        }),
                        ITy::Param(p) => {
                            let what =
                                what.map_or("the receiver".to_string(), |w| format!("`{w}`"));
                            let p = tparam_text(p);
                            Some(format!(
                                "{what} is not callable: type parameter `{p}` has no `Fn` bound"
                            ))
                        }
                        _ => None,
                    };
                    if let Some(msg) = missing {
                        self.err(SRule::Cap, span, msg);
                        for a in args {
                            let _ = self.lower_expr(a, None);
                        }
                        return self.error_node(span);
                    }
                }
            }
        }

        // A trait's method: a required one whose capability resolves, else a provided one whose
        // capability resolves, else the first required one, else the first provided one. An
        // unsized view (`[u8]`, `Slice<T>`) is no trait's `Self`: its impls are for the shared
        // borrow, so the receiver's innermost `&` stays on the type the trait is looked up at
        // (`v.cmp(&w)` on `v: &[u8]` finds `Ord for &[u8]`).
        let (self_ty, lowered) = match self.innermost_shared_unsized(&lowered.ty) {
            Some(view) => (
                view,
                LoweredRecv {
                    ref_depth: lowered.ref_depth - 1,
                    ..lowered
                },
            ),
            None => (base_ty.clone(), lowered),
        };
        let required = self.env.decls.traits_declaring(mname).cloned();
        let required_resolves = (required.as_deref().into_iter().flatten())
            .any(|tr| self.trait_resolves(tr, &self_ty, method.span));
        if let Some((p, resolves)) = self.pick_provided(&self_ty, method) {
            // A provided method of a trait that neither the receiver's type nor a bound gives it,
            // where its own `iter()` makes an iterator that has it: a range is a value, not an
            // iterator (surface.md §5), so `(a..b).step_by(k)` is `(a..b).iter().step_by(k)`.
            let bridge = match !resolves && !required_resolves {
                true => self.iter_bridge(&self_ty, &p.trait_, span),
                false => None,
            };
            if let Some(applicable) = bridge {
                // An argument that is itself no iterator but bridges to one (`zip(0..3)`) would
                // stay wrong after the fix: it is then a suggestion, not applied as it is.
                let mut applicable = applicable;
                for a in args {
                    let (_, ty) = self.lower_expr(a, None);
                    applicable &= self.iter_bridge(&ty, ITERATOR, a.span).is_none();
                }
                let tr = self.env.decls.trait_sig(&p.trait_).expect("declared");
                let msg = format!(
                    "no `{}` capability for `{}`: `{mname}` here is trait `{}`'s method, which it does not implement",
                    tr.surface_name,
                    fmt_ity(&self.infer.resolve(&self_ty)),
                    tr.surface_name,
                );
                let fix = iter_fix(method, args.len(), applicable);
                self.err_fix(SRule::Cap, method.span, msg, fix);
                return self.error_node(span);
            }
            let unresolved_ok = required.is_none() && pointee.is_none();
            if (resolves || unresolved_ok) && !required_resolves {
                let recv_expr = self.adapt_method_receiver(recv, lowered, p.recv, recv.span);
                let r = Some(recv_expr);
                self.made.push(Made::Method { call: span });
                return self
                    .lower_provided_call(&p, &self_ty, r, method, targs, args, span, expected);
            }
        }
        // A pointer's own trait method only where its capability resolves at the pointer;
        // otherwise the method is the pointee's.
        let lowered = match required {
            Some(trait_candidates) if pointee.is_none() || required_resolves => {
                let recv = Some((recv, lowered));
                if let Some(res) = self.lower_trait_call(
                    &trait_candidates,
                    &self_ty,
                    recv,
                    method,
                    targs,
                    args,
                    span,
                    expected,
                ) {
                    self.made.push(Made::Method { call: span });
                    return res;
                }
                None
            }
            _ => Some(lowered),
        };
        // A method of no type nor trait on an `Iterator`: `std::iter`'s function over `&mut I`
        // (`unzip`, `rposition`, `try_collect`), the receiver passed as an `&mut self` one is.
        let routed = match (&lowered, &pointee) {
            (Some(_), None) => self.iter_fn_method(mname, targs, &base_ty, method.span),
            _ => None,
        };
        let lowered = match (routed, lowered) {
            (Some(f), Some(lowered)) => {
                let pass = Some(ast::RecvKind::Mut);
                let recv_expr = self.adapt_method_receiver(recv, lowered, pass, recv.span);
                let mut full = vec![self.lowered_ast(recv_expr)];
                full.extend_from_slice(args);
                return self.lower_std_call(&f, &full, span, expected);
            }
            (_, lowered) => lowered,
        };
        if let (Some(inner), Some(lowered)) = (pointee, lowered) {
            let LoweredRecv {
                expr,
                ty,
                before,
                derefs_above,
                ..
            } = lowered;
            let expr = self.hoist_borrowed_temp(before, expr, &ty, recv.span);
            let (expr, _) = self.deref_layers(before, expr, &ty, ref_depth, recv.span);
            let deref = ExprKind::Deref(Box::new(expr), Vec::new());
            let expr = self.mk(deref, recv.span, inner.clone());
            let lowered = LoweredRecv {
                expr,
                ref_depth: self.ref_depth(&inner),
                ty: inner,
                before,
                derefs_above: derefs_above + ref_depth + 1,
            };
            let outer = outer.unwrap_or(base_ty);
            let outer = Some(outer);
            return self.method_on(recv, lowered, outer, method, targs, args, span, expected);
        }
        // A receiver whose type is an error already reported names no method of its own.
        // A `[u8; N]` is a byte array, not an array of `u8` elements, and a byte view takes no
        // `std::slice` function: name the bridge. A `Str` prints through `std::string`'s
        // `print`/`println`, which take any `Display`.
        let slice_fn = |m: &str| {
            let f = self.env.decls.fn_sig(&format!("{m}__std__slice"));
            f.is_some_and(|s| s.public)
        };
        let hint = match (mname, self.infer.shallow_resolve(&base_ty)) {
            ("iter", ITy::Bytes(_)) => format!("; {}", super::route::BYTES_NOT_ITERATED),
            ("as_slice" | "as_mut_slice", ITy::Bytes(_)) => {
                format!("; {}", crate::check::BYTES_NOT_SLICE)
            }
            (m, ITy::Bytes(_)) if slice_fn(m) => format!("; {}", crate::check::BYTES_NOT_SLICE),
            ("print" | "println", ITy::Str) => format!(
                "; a `Str` prints as `{mname}(&s)` (`use std::string::{{{mname}}};`), or \
                 `Stdout.write(s)` writes it as it is"
            ),
            _ => String::new(),
        };
        let shown = outer.unwrap_or(base_ty);
        if !matches!(shown, ITy::Error) {
            // An integer or float literal's type is not fixed yet: name the literal, not the
            // placeholder its unsolved variable prints as.
            let on = if self.infer.is_literal(&shown) {
                "an integer literal".to_string()
            } else if self.infer.is_float_literal(&shown) {
                "a float literal".to_string()
            } else {
                format!("`{}`", self.infer.zonk_lossy(&shown))
            };
            self.err(
                SRule::Name,
                method.span,
                format!("unknown method `{mname}` on {on}{hint}"),
            );
        }

        for a in args {
            let _ = self.lower_expr(a, None);
        }
        self.error_node(span)
    }

    /// `S-Cap` at `x.m(a…)` naming only trait `tr` (Core W name, surface name)'s `m`, where
    /// `self_ty` is concrete and no canonical impl of `tr` has its head (one that does fails for
    /// its arguments, an untyped literal's or another argument's type): the message says the type
    /// does not implement it, and the fix names what does reach an `m`: `derefs` dereferences of
    /// `x` to a view's built-in (`(*row).len()` on a `&&[u8]`, `(**b)` through a `Box`; with none,
    /// `method_on` took the built-in already), else an inherent method of `self_ty` taking the
    /// call's arguments with `m` among the words of its name (`byte_len` on a `String`).
    pub(super) fn unimplemented_method(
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
    fn iter_bridge(&mut self, self_ty: &ITy, tr: &str, at: Span) -> Option<bool> {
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
    pub(super) fn untyped_literal(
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

    /// The innermost borrow of `ty` when it is a shared borrow of an unsized view (`&[u8]`,
    /// `&Slice<T>`): the type a trait method on such a receiver is looked up at (decision 4033).
    pub(super) fn innermost_shared_unsized(&self, ty: &ITy) -> Option<ITy> {
        let mut cur = self.infer.shallow_resolve(ty).clone();
        loop {
            let ITy::Borrow(m, inner, _) = &cur else {
                return None;
            };
            let inner_ty = self.infer.shallow_resolve(inner).clone();
            match inner_ty {
                ITy::Bytes(None) | ITy::Slice(..) if *m == Mutability::Shared => return Some(cur),
                ITy::Borrow(..) => cur = inner_ty,
                _ => return None,
            }
        }
    }

    /// The built-in a method call `x.m(…)` names on a receiver of type `ty` (surface.md §10), and
    /// how `x` is passed to it; `None` leaves `m` to the methods of `x`'s type. The integer,
    /// vector and float methods are chosen through every `&`, the byte, buffer, lock and atomic
    /// ones through at most one.
    fn builtin_method(&self, ty: &ITy, m: &str) -> Option<(MethodBuiltin, RecvPass)> {
        let mut base = self.infer.shallow_resolve(ty);
        while let ITy::Borrow(_, inner, _) = base {
            base = self.infer.shallow_resolve(inner);
        }
        let read = |b| Some((MethodBuiltin::Call(b), Some(ast::RecvKind::Value)));
        if let Some(b) = receiver_builtin(m, base) {
            return Some((MethodBuiltin::Call(b), None));
        }
        if let Some(b) = int_method(m)
            && (self.is_int_lanes(base) || int_receiver_method(b) && matches!(base, ITy::Int))
        {
            return read(b);
        }
        if let ITy::Simd(..) | ITy::Mask(..) = base
            && let Some(op) = vector_method(m, matches!(base, ITy::Mask(..)))
        {
            return read(Builtin::Simd(op));
        }
        if let Some(op) = float_method(m)
            && self.is_float_lanes(base)
        {
            return read(Builtin::Float(op));
        }
        // A byte built-in takes a `Str` itself, and a view borrowed as its first parameter is;
        // a `Str` (`copy`) behind `&` is read through them (`w.len()` on `w: &Str`).
        let bytes = |op: BytesOp| {
            let pass = match op.signature().0.first() {
                Some(Ty::Borrow(Mutability::Mut, ..)) => Some(ast::RecvKind::Mut),
                Some(Ty::Borrow(..)) => Some(ast::RecvKind::Shared),
                _ => Some(ast::RecvKind::Value),
            };
            Some((MethodBuiltin::Call(Builtin::Bytes(op)), pass))
        };
        let (shared, mutable) = (Some(ast::RecvKind::Shared), Some(ast::RecvKind::Mut));
        match (m, self.view_of_ty(ty).shape) {
            ("len", Shape::Buf { .. } | Shape::Slice) => Some((MethodBuiltin::Buf, None)),
            ("swap" | "insert" | "remove" | "swap_remove", Shape::Buf { .. }) => {
                Some((MethodBuiltin::Buf, mutable))
            }
            (_, shape @ (Shape::Str | Shape::Bytes(_))) => {
                let on_str = shape == Shape::Str;
                (VIEW_METHODS.iter())
                    .find(|&&(name, s, _)| name == m && s == on_str)
                    .and_then(|&(_, _, op)| bytes(op))
            }
            ("with_lock", Shape::Mutex) => Some((MethodBuiltin::WithLock, shared)),
            (_, Shape::Atomic) => atomic_method(m).map(|b| match b {
                Builtin::Atomic(AtomicOp::IntoInner) => (MethodBuiltin::Call(b), None),
                _ => (MethodBuiltin::Call(b), shared),
            }),
            _ => None,
        }
    }

    /// `X::N`, associated const `N` read at `Self = X` (surface.md §10): its op performed on
    /// the capability §7 resolves, else the canonical one; `None` when `X` names no type or `N`
    /// no trait's const.
    pub(super) fn lower_assoc_const(
        &mut self,
        ty_id: &ast::Ident,
        name: &ast::Ident,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let cands: Vec<String> = (self.env.decls.traits_declaring(&name.name)?.iter())
            .filter(|tr| {
                (self.env.decls.trait_sig(tr))
                    .is_some_and(|t| t.methods.iter().any(|m| m.konst && m.name == name.name))
            })
            .cloned()
            .collect();
        if cands.is_empty() {
            return None;
        }
        let self_ty = self.path_self_ty(ty_id)?;
        self.lower_trait_call(&cands, &self_ty, None, name, None, &[], span, expected)
    }

    /// The type `prefix` names as the `T` of `T::m(…)`: `path_self_ty`'s, or an associated type
    /// `X::A` of a type parameter or `Self` (`Self::Item::zero()`).
    fn prefix_self_ty(&mut self, prefix: &[ast::Ident]) -> Option<ITy> {
        match prefix {
            [id] => self.path_self_ty(id),
            [owner, name] if owner.name == "Self" || self.tparams.contains(&owner.name) => {
                let ty = self.env.project(owner, name);
                Some(ITy::from_ty(&ty))
            }
            _ => None,
        }
    }

    /// The type `id` names as the `T` of `T::m(…)`: a type parameter or field-loop binder,
    /// `Self`, a built-in scalar, or a struct or enum at fresh type arguments and a fresh home
    /// region that the call's arguments and expected type infer, as at a literal
    /// (`Buf::from(l)`; `Bag::size(&b)` for a `b` an arena holds). A struct or enum declaring a
    /// region parameter, which Core W refuses (`W-Type`), is none.
    fn path_self_ty(&mut self, id: &ast::Ident) -> Option<ITy> {
        if self.tparams.contains(&id.name) {
            if let Some(at) = self.env.scope.tparam_binder(&id.name, id.span) {
                self.env.nav.record_use(id.span, Target::TypeParam(at));
            }
            return Some(ITy::Param(id.name.clone()));
        }
        let scalar = match id.name.as_str() {
            "Self" => return self.self_ty.as_ref().map(ITy::from_ty),
            "Int" => Some(ITy::Int),
            "Bool" => Some(ITy::Bool),
            "char" => Some(ITy::Char),
            "Str" => Some(ITy::Str),
            "Unit" => Some(ITy::Unit),
            w => (IntTy::from_name(w).map(ITy::Fixed))
                .or_else(|| FloatTy::from_name(w).map(ITy::Float)),
        };
        if scalar.is_some() {
            return scalar;
        }
        let core = self.env.lookup_in_file(id.span.file, id)?;
        let (tparams, arity) = match (
            self.env.decls.struct_decl(&core),
            self.env.decls.enum_decl(&core),
        ) {
            (Some(s), _) => (s.tparams.len(), TypeParam::types(&s.tparams).count()),
            (_, Some(e)) => (e.tparams.len(), TypeParam::types(&e.tparams).count()),
            _ => return None,
        };
        if tparams > arity {
            return None;
        }
        self.env.nav.record_use(id.span, Target::Item(core.clone()));
        let targs = (self.fresh_targs(arity, id.span).into_iter())
            .map(|(t, _)| t)
            .collect();
        let home = (self.env.decls.is_homed(&core))
            .then(|| self.infer.fresh_reg(self.caps.ambient_region()));
        Some(ITy::Named(core, home, targs))
    }

    /// `Simd::<T, N>::op(a)` (the type argument optional): `splat`, `load` and `store`, whose
    /// view operand is reborrowed as indexing reborrows it, and the lane-wise `from` and
    /// `try_from` (R-Convert), with `Simd<T, N>` as their type argument.
    #[allow(clippy::too_many_arguments)]
    fn lower_vector_path_call(
        &mut self,
        ty_id: &ast::Ident,
        op_id: &ast::Ident,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let b = match (ty_id.name.as_str(), op_id.name.as_str()) {
            ("Simd", "splat") => Builtin::Simd(SimdOp::Splat),
            ("Simd", "load") => Builtin::Simd(SimdOp::Load),
            ("Simd", "store") => Builtin::Simd(SimdOp::Store),
            ("Simd", "from_array") => Builtin::Simd(SimdOp::FromArray),
            ("Simd", "from") => Builtin::Convert(ConvertOp::From),
            ("Simd", "try_from") => Builtin::Convert(ConvertOp::TryFrom),
            (t, op) => {
                let msg = format!(
                    "`{t}::{op}` is no vector built-in: `Simd::splat`, `Simd::load`, `Simd::store`, `Simd::from_array`, `Simd::from` and `Simd::try_from` are; the others are methods"
                );
                self.err(SRule::Name, op_id.span, msg);
                return self.error_node(span);
            }
        };
        let mut args = args.to_vec();
        if let (Builtin::Simd(op @ (SimdOp::Load | SimdOp::Store)), Some(a0)) = (b, args.first()) {
            let view = self.view_of(a0);
            if view.shape == Shape::Slice && view.borrow.is_some() {
                args[0] = Self::buf_view(a0, view, op == SimdOp::Store);
            } else if matches!(view.shape, Shape::Bytes(_)) && view.borrow.is_some() {
                return self.lower_vector_byte_window(op, targs, caps, &args, span, expected);
            }
        }
        self.lower_builtin_call(b, targs, caps, &args, span, expected)
    }

    /// `Simd::load(b, at)` and `Simd::store(b, at, v)` over a byte view `b` (`&[u8]`, `&mut
    /// [u8]`, a `&[u8; N]`): the `_le` byte windows at the vector type when its lane is one byte
    /// wide, which has no byte order (R-Bytes); a wider lane is `S-Type`, its order to be written
    /// as `load_le`/`load_be` (systems.md §18.7).
    #[allow(clippy::too_many_arguments)]
    fn lower_vector_byte_window(
        &mut self,
        op: SimdOp,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (word, name, operands) = match op {
            SimdOp::Store => (WordOp::StoreLe, "store", "b, at, v"),
            _ => (WordOp::LoadLe, "load", "b, at"),
        };
        let (e, t) =
            self.lower_builtin_call(Builtin::Word(word), targs, caps, args, span, expected);
        // A store's vector type is its written type argument, else its lowered operand's: the
        // window's own type argument, which the lowering above fixed from one or the other.
        let vty = if op == SimdOp::Store {
            match self.per.targs_itys.get(&e.id).and_then(|ts| ts.first()) {
                Some((v, _)) => {
                    let v = v.clone();
                    self.infer.resolve(&v)
                }
                None => ITy::Error,
            }
        } else {
            self.infer.resolve(&t)
        };
        if let ITy::Simd(n, lane) = &vty
            && lane.bytes() > 1
        {
            let lane = lane.name();
            let msg = format!(
                "a byte view's `{lane}` lanes have a byte order: write `{name}_le::<Simd<{lane}, {n}>>({operands})` or `{name}_be::<Simd<{lane}, {n}>>({operands})`"
            );
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        // Unresolved here, the lane width that decides between the window and `S-Type` is
        // unknown: the vector type must be written.
        if !matches!(vty, ITy::Simd(..) | ITy::Error) {
            let msg = format!(
                "`Simd::{name}` over a byte view needs its vector type here: write `Simd::<u8, N>::{name}`, or `{name}_le::<Simd<T, N>>({operands})`/`{name}_be` for a wider lane"
            );
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        (e, t)
    }
}
