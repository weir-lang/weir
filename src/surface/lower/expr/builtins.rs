//! Calls of Core W built-ins: each one's operands typed and its capabilities resolved.

use super::BodyLowerer;
use crate::surface::SRule;
use crate::surface::lower::ity::{IRegion, ITy};
use crate::surface::read::ast;
use crate::syntax::{
    AtomicOp, Builtin, CapArg, ConvertOp, Expr, ExprKind, FloatOp, FloatTy, GenOp, IntTy, Kind,
    Mutability, RegionClass, SigTy, SlotOp, Span,
};
use crate::syntax::{HOME, RootEffect};

/// The prelude's `Ordering`, an atomic operation's memory order.
fn ordering_ty() -> ITy {
    ITy::Named("Ordering".into(), None, Vec::new())
}

/// The root capabilities the completion-path device built-ins take (core.md R-Device clause 1):
/// the process's device, or the simulated network.
const DEVICE_ROOTS: &[RootEffect] = &[RootEffect::Reactor, RootEffect::Loopback];

impl BodyLowerer<'_> {
    /// `*g = v` on `g: Gen<T> in p` (surface.md §10): `gen_set[pa](g, v)`.
    pub(super) fn lower_gen_set(
        &mut self,
        g_expr: Expr,
        elem_ty: ITy,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let (val_expr, val_ty) = self.lower_expr(value, Some(&elem_ty));
        self.infer.unify(&elem_ty, &val_ty);
        let cap = self.resolve_panic_cap(span);
        let out_ty = self.infer.resolve(&elem_ty);
        let call = ExprKind::Call {
            callee: Builtin::Gen(GenOp::Set).name().to_string(),
            targs: Vec::new(),
            caps: cap.into_iter().collect(),
            args: vec![g_expr, val_expr],
        };
        // The old value is discarded as a statement's is: an assignment is `()`.
        let call = self.typed(call, span, out_ty).0;
        let old = self.lowered_ast(call);
        let whole = ast::Block {
            stmts: vec![ast::Stmt::Expr(old)],
            tail: None,
            span,
            end: span,
        };
        let whole = ast::Expr {
            kind: ast::ExprKind::Block(whole),
            span,
        };
        self.lower_expr(&whole, expected)
    }

    /// The region the owner operand `e` names (core.md R-Home clause 15): an owner local's or a
    /// parameter borrowing one (`p`, `*p`) is its name, a field's (`c.nodes`) its holder's
    /// home, a handler's state field's (`self.nodes`) the instance's `_`.
    fn owner_operand_region(&self, e: &Expr) -> IRegion {
        let ambient = || IRegion::Named(self.caps.ambient_region().to_string());
        match &e.kind {
            ExprKind::Var(x) => IRegion::Named(x.clone()),
            ExprKind::Deref(b, _) => match &b.kind {
                ExprKind::Var(x) => IRegion::Named(x.clone()),
                _ => ambient(),
            },
            ExprKind::Field(b, _) => {
                let mut bt = self.infer.shallow_resolve(self.ity(b.id)).clone();
                while let ITy::Borrow(_, inner, _) = bt {
                    bt = self.infer.shallow_resolve(&inner).clone();
                }
                match bt {
                    ITy::Named(_, Some(r), _) => r,
                    _ => ambient(),
                }
            }
            _ => ambient(),
        }
    }

    /// `arena()`, `tracked_arena()`, `pool()`: an owner of class `cls`, backed by the `Alloc` §7
    /// resolves when `resolve` (no capability is written).
    fn lower_owner_builtin(
        &mut self,
        cls: RegionClass,
        resolve: bool,
        args: &[ast::Expr],
        span: Span,
        core_caps: &mut Vec<CapArg>,
        core_args: &mut Vec<Expr>,
    ) -> ITy {
        if resolve && let Some(ca) = self.resolve_backing_alloc(span) {
            core_caps.push(ca);
        }
        for a in args {
            core_args.push(self.lower_expr(a, None).0);
        }
        ITy::Owner(cls, Vec::new())
    }

    /// A slot built-in's `Slots` operand, lowered into `core_args`: the type of its continuations.
    fn lower_slots_operand(&mut self, args: &[ast::Expr], core_args: &mut Vec<Expr>) -> ITy {
        let Some(a0) = args.first() else {
            return ITy::Error;
        };
        let (e0, t0) = self.lower_place_or_expr(a0);
        core_args.push(e0);
        match self.infer.shallow_resolve(&t0) {
            ITy::Slots(t, k) => ITy::Cont(t.clone(), *k),
            _ => ITy::Error,
        }
    }

    /// `T` of a `Gen<T> in p` operand's type, else `Error`.
    fn gen_elem(&self, t: &ITy) -> ITy {
        match self.infer.shallow_resolve(t) {
            ITy::Gen(_, inner) => (**inner).clone(),
            _ => ITy::Error,
        }
    }

    /// The operands of built-in `b`, typed by its signature (`Spec::sig`), lowered into
    /// `core_args`: its `Bool` ones as `Bool`, its `T` ones as `l op r` types them
    /// (`lower_shared_operands`). Returns its result type.
    fn lower_by_sig(
        &mut self,
        b: Builtin,
        args: &[ast::Expr],
        expected: Option<&ITy>,
        core_args: &mut Vec<Expr>,
    ) -> ITy {
        let sig = b.spec().sig.expect("a built-in typed by its signature");
        if args.len() != sig.params.len() {
            for a in args {
                core_args.push(self.lower_expr(a, None).0);
            }
            return ITy::Error;
        }
        let exp = match (sig.ret, expected.map(|t| self.infer.shallow_resolve(t))) {
            (SigTy::T, _) => expected.cloned(),
            (SigTy::OptionT, Some(ITy::Named(n, _, ts))) if n == "Option" => ts.first().cloned(),
            _ => None,
        };
        let lead = sig.params.iter().take_while(|p| **p == SigTy::Bool).count();
        for a in &args[..lead] {
            let (e, t) = self.lower_expr(a, Some(&ITy::Bool));
            self.infer.unify(&ITy::Bool, &t);
            core_args.push(e);
        }
        // A shift amount, last, is `T` beside a scalar `T`, else `shift_amount` types it.
        let ts: Vec<&ast::Expr> = args[lead..].iter().collect();
        let t = match (ts.split_last(), sig.params.last()) {
            (Some((k, vs)), Some(&p)) if p.amount() => {
                let t = self.lower_shared_operands(vs, exp.as_ref(), core_args);
                let (k, _) = self.shift_amount(k, &t, p == SigTy::Amount);
                core_args.push(k);
                t
            }
            _ => self.lower_shared_operands(&ts, exp.as_ref(), core_args),
        };
        // A result not `T` itself reads `T` now, an unsettled literal's at its default.
        let t = match sig.ret {
            SigTy::T | SigTy::Lane | SigTy::Amount => return t,
            SigTy::OptionT => return ITy::option(t),
            SigTy::Bool | SigTy::Bits => self.infer.default_literal(&t),
        };
        match (sig.ret, self.infer.shallow_resolve(&t)) {
            // Lane by lane: a vector's lanes are a `Mask` (systems.md §18.2).
            (SigTy::Bool, ITy::Simd(n, lane)) => ITy::Mask(n.clone(), *lane),
            (SigTy::Bool, _) => ITy::Bool,
            (_, ITy::Float(ft)) => ITy::Fixed(ft.bits_ty()),
            _ => ITy::Error,
        }
    }

    /// `ffrom_bits<F>(u)`, lowered into `core_args`, `F` in `core_targs`: its type argument,
    /// else the expected float type, else `f64`; `u` takes `F`'s bits.
    fn lower_from_bits(
        &mut self,
        explicit_targs: Option<&[(ITy, Span)]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
        core_targs: &mut Vec<(ITy, Span)>,
        core_args: &mut Vec<Expr>,
    ) -> ITy {
        let ft = match (
            explicit_targs,
            expected.map(|t| self.infer.shallow_resolve(t)),
        ) {
            (Some([(t, _)]), _) => match self.infer.shallow_resolve(t) {
                ITy::Float(ft) => Some(*ft),
                _ => None,
            },
            (Some(_), _) => None,
            (None, Some(ITy::Float(ft))) => Some(*ft),
            (None, _) => Some(FloatTy::F64),
        };
        let bits = ft.map(|ft| ITy::Fixed(ft.bits_ty()));
        for (i, a) in args.iter().enumerate() {
            let exp = if i == 0 { bits.as_ref() } else { None };
            core_args.push(self.lower_expr(a, exp).0);
        }
        if explicit_targs.is_none() {
            *core_targs = ft.map(|ft| (ITy::Float(ft), span)).into_iter().collect();
        }
        ft.map_or(ITy::Error, ITy::Float)
    }

    /// A `push`/`pop` built-in's queue operand (`Queue` or a borrow of one), lowered into
    /// `core_args`: the type of its continuations.
    fn lower_queue_operand(
        &mut self,
        args: &[ast::Expr],
        core_args: &mut Vec<Expr>,
    ) -> Option<ITy> {
        let (e0, t0) = self.lower_place_or_expr(args.first()?);
        core_args.push(e0);
        let queue = match self.infer.shallow_resolve(&t0) {
            ITy::Borrow(_, inner, _) => self.infer.shallow_resolve(inner),
            other => other,
        };
        match queue {
            ITy::Queue(t, k) => Some(ITy::Cont(t.clone(), *k)),
            _ => None,
        }
    }

    /// An atomic operation's `&Atomic<T>` operand, lowered into `core_args`: `T`.
    fn lower_atomic_operand(
        &mut self,
        explicit_targs: Option<&[(ITy, Span)]>,
        args: &[ast::Expr],
        span: Span,
        core_args: &mut Vec<Expr>,
    ) -> ITy {
        let elem_var = match explicit_targs.and_then(|ts| ts.first()) {
            Some((t, _)) => t.clone(),
            None => self.infer.fresh_var(span, false),
        };
        if let Some(a0) = args.first() {
            let want_a0 = ITy::Borrow(
                Mutability::Shared,
                Box::new(ITy::Atomic(Box::new(elem_var.clone()))),
                None,
            );
            let (e0, t0) = self.lower_expr(a0, Some(&want_a0));
            self.infer.unify(&want_a0, &t0);
            core_args.push(e0);
        }
        self.infer.resolve(&elem_var)
    }

    pub(super) fn lower_builtin_call(
        &mut self,
        b: Builtin,
        targs: Option<&[ast::Ty]>,
        caps: Option<&[CapArg]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let explicit_targs: Option<Vec<(ITy, Span)>> =
            targs.map(|ts| ts.iter().map(|t| (self.lower_ity(t), t.span)).collect());
        let explicit_caps: Option<Vec<CapArg>> = caps.map(<[CapArg]>::to_vec);

        let mut core_targs = explicit_targs.clone().unwrap_or_default();
        let mut core_caps = explicit_caps.clone().unwrap_or_default();
        let mut core_args = Vec::new();

        let ret_ty = match b {
            Builtin::Arena => self.lower_owner_builtin(
                RegionClass::Arena,
                explicit_caps.is_none(),
                args,
                span,
                &mut core_caps,
                &mut core_args,
            ),
            Builtin::TrackedArena => self.lower_owner_builtin(
                RegionClass::Tracked,
                explicit_caps.is_none(),
                args,
                span,
                &mut core_caps,
                &mut core_args,
            ),
            Builtin::Pool => self.lower_owner_builtin(
                RegionClass::Pool,
                explicit_caps.is_none(),
                args,
                span,
                &mut core_caps,
                &mut core_args,
            ),
            Builtin::AllocRef | Builtin::LeakRef | Builtin::Gen(GenOp::New) => {
                let owner_reg = if let Some(a0) = args.first() {
                    let (e0, _) = self.lower_place_or_expr(a0);
                    let r = self.owner_operand_region(&e0);
                    core_args.push(e0);
                    r
                } else {
                    IRegion::Named(self.caps.ambient_region().to_string())
                };
                let exp_elem = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::RRef(_, inner)) | Some(ITy::Gen(_, inner)) => Some((**inner).clone()),
                    _ => None,
                };
                let elem_ty = if let Some(a1) = args.get(1) {
                    // If `a1` is a struct literal placed in `owner_reg`, pass `owner_reg` as its placed region
                    let (e1, t1) = match &a1.kind {
                        ast::ExprKind::StructLit {
                            path,
                            targs: st,
                            init,
                        } => self.lower_struct_lit(
                            path,
                            st.as_deref(),
                            init,
                            Some(owner_reg.clone()),
                            a1.span,
                            exp_elem.as_ref(),
                        ),
                        _ => self.lower_expr(a1, exp_elem.as_ref()),
                    };
                    if let Some(ee) = &exp_elem {
                        self.infer.unify(ee, &t1);
                    }
                    core_args.push(e1);
                    self.infer.resolve(&t1)
                } else {
                    ITy::Error
                };
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                if b == Builtin::Gen(GenOp::New) {
                    ITy::Gen(owner_reg, Box::new(elem_ty))
                } else {
                    ITy::RRef(owner_reg, Box::new(elem_ty))
                }
            }
            Builtin::Gen(GenOp::Get) => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                let mut elem_ty = ITy::Error;
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, None);
                    core_args.push(e0);
                    elem_ty = self.gen_elem(&t0);
                }
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                elem_ty
            }
            Builtin::Gen(GenOp::Set) => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                let mut elem_ty = ITy::Error;
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, None);
                    core_args.push(e0);
                    elem_ty = self.gen_elem(&t0);
                }
                if let Some(a1) = args.get(1) {
                    let exp_v = (!matches!(elem_ty, ITy::Error)).then_some(&elem_ty);
                    let (e1, t1) = self.lower_expr(a1, exp_v);
                    if let Some(ev) = exp_v {
                        self.infer.unify(ev, &t1);
                    }
                    core_args.push(e1);
                }
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                self.infer.resolve(&elem_ty)
            }
            Builtin::Gen(GenOp::Free | GenOp::Live) => {
                if b == Builtin::Gen(GenOp::Free)
                    && explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                if let Some(a0) = args.first() {
                    core_args.push(self.lower_place_or_expr(a0).0);
                }
                let mut elem_ty = ITy::Error;
                if let Some(a1) = args.get(1) {
                    let (e1, t1) = self.lower_expr(a1, None);
                    core_args.push(e1);
                    elem_ty = self.gen_elem(&t1);
                }
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                if b == Builtin::Gen(GenOp::Free) {
                    elem_ty
                } else {
                    ITy::Bool
                }
            }
            Builtin::Rc(count) => {
                // `rc(v)` -> `rc[c](v)` (`arc` alike): the cell's region is `c`'s, as `new`
                // takes its Box region.
                let (exp_inner, exp_reg) = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Rc(c, r, inner)) if *c == count => (
                        Some((**inner).clone()),
                        match r {
                            IRegion::Named(r) => Some(r.clone()),
                            IRegion::Var(_) => None,
                        },
                    ),
                    _ => (None, None),
                };
                let cap_region = match &explicit_caps {
                    Some(cs) => cs.first().map(|c| self.alloc_cap_region(c)),
                    None => self
                        .resolve_alloc_cap(exp_reg.as_deref(), span)
                        .map(|(ca, reg)| {
                            core_caps.push(ca);
                            reg
                        }),
                };
                let region = cap_region.unwrap_or_else(|| self.caps.ambient_region().to_string());
                let mut elem_ty = ITy::Error;
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, exp_inner.as_ref());
                    if let Some(ee) = &exp_inner {
                        self.infer.unify(ee, &t0);
                    }
                    elem_ty = self.infer.resolve(&t0);
                    core_args.push(e0);
                }
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                ITy::Rc(count, IRegion::Named(region), Box::new(elem_ty))
            }
            Builtin::RcClone(count) => {
                let mut ty = ITy::Error;
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, None);
                    if let ITy::Borrow(_, inner, _) = self.infer.shallow_resolve(&t0)
                        && let rc @ ITy::Rc(c, ..) = self.infer.shallow_resolve(inner)
                        && *c == count
                    {
                        ty = rc.clone();
                    }
                    core_args.push(e0);
                }
                ty
            }
            Builtin::Queue => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(q @ ITy::Queue(..)) => q.clone(),
                    _ => ITy::NewQueue,
                }
            }
            Builtin::Slots => {
                if explicit_caps.is_none()
                    && let Some(ca) = self.resolve_backing_alloc(span)
                {
                    core_caps.push(ca);
                }
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(s @ ITy::Slots(..)) => s.clone(),
                    _ => ITy::NewSlots,
                }
            }
            Builtin::Replace => {
                // `replace(p, v)` stores `v` into `*p` and yields the old `*p`, so `T` is the
                // pointee of `p` and `v` is checked against it.
                let mut old = ITy::Error;
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_place_or_expr(a0);
                    core_args.push(e0);
                    if let ITy::Borrow(_, inner, _) = self.infer.shallow_resolve(&t0) {
                        old = (**inner).clone();
                    }
                }
                if let Some(a1) = args.get(1) {
                    let (e1, t1) = self.lower_expr(a1, Some(&old));
                    if !matches!(old, ITy::Error) {
                        self.infer.unify(&old, &t1);
                    }
                    core_args.push(e1);
                }
                old
            }
            // `swap(a, b)` exchanges `*a` and `*b`: both are `&mut T` of the first's `T`. Each
            // operand is a place `replace`'s first takes: an element's borrow `&mut v[i]`, a
            // call, is bound to a temporary before the statement, in order, as `replace(&mut
            // v[i].f, x)`'s is (`lower_elem_in_place`), so Core W reads an `&mut` local there.
            Builtin::Swap => {
                let mut first = None;
                for a in args.iter().take(2) {
                    let (mut e, t) = self.lower_place_or_expr(a);
                    if let ast::ExprKind::Borrow(true, elem) = &a.kind
                        && let ast::ExprKind::Index {
                            index: ast::IndexArg::Elem(_),
                            ..
                        } = &elem.kind
                    {
                        e = self.hoist_borrowed_temp(e, &t, a.span);
                    }
                    match &first {
                        None => first = Some(t),
                        Some(f) => {
                            self.infer.unify(f, &t);
                        }
                    }
                    core_args.push(e);
                }
                ITy::Unit
            }
            // `unbox(b)`, `Box::into_inner(b)`: the payload of the owned box `b`.
            Builtin::Unbox => {
                let mut payload = ITy::Error;
                for a in args {
                    let (e, t) = self.lower_expr(a, None);
                    if let ITy::Boxed(_, inner) = self.infer.shallow_resolve(&t) {
                        payload = self.infer.resolve(inner);
                    }
                    core_args.push(e);
                }
                payload
            }
            Builtin::Push => {
                let cont_exp = self.lower_queue_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    let (e1, t1) = self.lower_expr(a1, cont_exp.as_ref());
                    if let Some(ce) = &cont_exp {
                        self.infer.unify(ce, &t1);
                    }
                    core_args.push(e1);
                }
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                ITy::Unit
            }
            Builtin::Pop => {
                let cont_ty = self.lower_queue_operand(args, &mut core_args);
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                cont_ty.unwrap_or(ITy::Error)
            }
            Builtin::DropEmpty => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Unit
            }
            Builtin::Migrate => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Unit
            }
            Builtin::Coin => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Bool
            }
            Builtin::Choice => {
                for a in args {
                    core_args.push(self.lower_expr(a, Some(&ITy::Int)).0);
                }
                ITy::Int
            }
            Builtin::DiskUnsynced | Builtin::DiskSettle | Builtin::DiskLose => {
                if explicit_caps.is_none()
                    && let Some(ca) = self.resolve_root(&[RootEffect::Loopback], b, span)
                {
                    core_caps.push(ca);
                }
                for (i, a) in args.iter().enumerate() {
                    let want = if b == Builtin::DiskLose && i == 0 {
                        ITy::Borrow(Mutability::Shared, Box::new(ITy::Fd), None)
                    } else {
                        ITy::Int
                    };
                    core_args.push(self.lower_expr(a, Some(&want)).0);
                }
                ITy::Int
            }
            Builtin::Slot(SlotOp::Park) => {
                let cont_ty = self.lower_slots_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&ITy::Waker)).0);
                }
                if let Some(a2) = args.get(2) {
                    core_args.push(self.lower_expr(a2, Some(&cont_ty)).0);
                }
                ITy::Unit
            }
            Builtin::Slot(SlotOp::Wake) => {
                self.lower_slots_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&ITy::Waker)).0);
                }
                ITy::Bool
            }
            Builtin::Slot(SlotOp::PushReady) => {
                let cont_ty = self.lower_slots_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&cont_ty)).0);
                }
                ITy::Unit
            }
            Builtin::Slot(SlotOp::New) => {
                self.lower_slots_operand(args, &mut core_args);
                ITy::Waker
            }
            Builtin::Slot(SlotOp::Next | SlotOp::Parked) => {
                self.lower_slots_operand(args, &mut core_args);
                ITy::Bool
            }
            Builtin::Slot(SlotOp::Take | SlotOp::TakeParked) => {
                self.lower_slots_operand(args, &mut core_args)
            }
            Builtin::Slot(SlotOp::Done | SlotOp::Drop) => {
                self.lower_slots_operand(args, &mut core_args);
                ITy::Unit
            }
            Builtin::Slot(SlotOp::Label) => {
                self.lower_slots_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&ITy::Int)).0);
                }
                ITy::Int
            }
            Builtin::Slot(SlotOp::Killed | SlotOp::GroupCancelled | SlotOp::JoinedParked) => {
                self.lower_slots_operand(args, &mut core_args);
                ITy::Bool
            }
            Builtin::Slot(SlotOp::TakeJoinedParked) => {
                self.lower_slots_operand(args, &mut core_args)
            }
            // `slot_group(self.s)`, `slot_group_join(self.s, &g, k)`,
            // `slot_group_close(self.s, g)`, `slot_group_cancel(self.s, &g)` (R-Device clause
            // 15): the Core checker types the group and continuation operands, which W-Type keeps
            // to a clause's parameters and a handler's fields, so no hint here changes a verdict.
            Builtin::Slot(
                SlotOp::Group | SlotOp::GroupJoin | SlotOp::GroupClose | SlotOp::GroupCancel,
            ) => {
                self.lower_slots_operand(args, &mut core_args);
                for a in args.iter().skip(1) {
                    core_args.push(self.lower_expr(a, None).0);
                }
                match b {
                    Builtin::Slot(SlotOp::Group) => ITy::Group,
                    _ => ITy::Unit,
                }
            }
            Builtin::Task | Builtin::TaskIn => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Cont(Box::new(ITy::Unit), Kind::Once)
            }
            Builtin::SlotSubmit => {
                if explicit_caps.is_none()
                    && let Some(ca) = self.resolve_root(DEVICE_ROOTS, b, span)
                {
                    core_caps.push(ca);
                }
                self.lower_slots_operand(args, &mut core_args);
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&ITy::Waker)).0);
                }
                // The clause's own continuation: its type is the clause op's result, not the table's.
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                ITy::Unit
            }
            Builtin::Slot(
                SlotOp::Reap
                | SlotOp::Cancel
                | SlotOp::CancelAll
                | SlotOp::Kill
                | SlotOp::Inflight
                | SlotOp::Enabled
                | SlotOp::ReapAt
                | SlotOp::FailAt
                | SlotOp::ShortAt
                | SlotOp::BytesAt
                | SlotOp::Timed
                | SlotOp::UntilAt
                | SlotOp::EndAt
                | SlotOp::LabelAt,
            ) => {
                let roots: &[RootEffect] = match b {
                    Builtin::Slot(SlotOp::Inflight) => &[],
                    Builtin::Slot(
                        SlotOp::Enabled
                        | SlotOp::ReapAt
                        | SlotOp::FailAt
                        | SlotOp::ShortAt
                        | SlotOp::BytesAt
                        | SlotOp::Timed
                        | SlotOp::UntilAt
                        | SlotOp::EndAt
                        | SlotOp::LabelAt,
                    ) => &[RootEffect::Loopback],
                    // A cancel request also reaches the table's blocking calls, so a handler
                    // with no completion device makes it with its `Sys` (R-Sys clause 7).
                    Builtin::Slot(SlotOp::CancelAll) if !self.root_in_scope(DEVICE_ROOTS) => {
                        &[RootEffect::Sys]
                    }
                    _ => DEVICE_ROOTS,
                };
                if !roots.is_empty()
                    && explicit_caps.is_none()
                    && let Some(ca) = self.resolve_root(roots, b, span)
                {
                    core_caps.push(ca);
                }
                self.lower_slots_operand(args, &mut core_args);
                if b == Builtin::Slot(SlotOp::Cancel)
                    && let Some(a1) = args.get(1)
                {
                    core_args.push(self.lower_expr(a1, Some(&ITy::Waker)).0);
                }
                if let Builtin::Slot(
                    SlotOp::ReapAt
                    | SlotOp::FailAt
                    | SlotOp::ShortAt
                    | SlotOp::BytesAt
                    | SlotOp::UntilAt
                    | SlotOp::EndAt
                    | SlotOp::Kill,
                ) = b
                {
                    for a in args.iter().skip(1) {
                        core_args.push(self.lower_expr(a, Some(&ITy::Int)).0);
                    }
                }
                if b == Builtin::Slot(SlotOp::LabelAt) {
                    let wants = [ITy::Int, ITy::Bool];
                    for (a, want) in args.iter().skip(1).zip(&wants) {
                        core_args.push(self.lower_expr(a, Some(want)).0);
                    }
                }
                match b {
                    Builtin::Slot(SlotOp::Cancel | SlotOp::CancelAll | SlotOp::Kill) => ITy::Unit,
                    _ => ITy::Int,
                }
            }
            Builtin::Device(op) => {
                for (a, p) in args.iter().zip(op.params()) {
                    let want = ITy::from_ty(&p.ty());
                    let (e, t) = self.lower_expr(a, Some(&want));
                    let (e, t) = self.weaken_arg(&want, &[], e, t);
                    self.infer.unify(&want, &t);
                    core_args.push(e);
                }
                ITy::from_ty(&op.result())
            }
            Builtin::SysRun | Builtin::SysTry => {
                if explicit_caps.is_none()
                    && let Some(ca) = self.resolve_root(&[RootEffect::Sys], b, span)
                {
                    core_caps.push(ca);
                }
                let t = match args.first() {
                    Some(a0) => {
                        // The op's own type: `sys_try`'s `Option` wraps it.
                        let want = if b == Builtin::SysRun { expected } else { None };
                        let (e0, t0) = self.lower_expr(a0, want);
                        core_args.push(e0);
                        t0
                    }
                    None => self.infer.fresh_var(span, false),
                };
                if b == Builtin::SysTry {
                    ITy::option(t)
                } else {
                    t
                }
            }
            Builtin::SysRunIn => {
                if explicit_caps.is_none()
                    && let Some(ca) = self.resolve_root(&[RootEffect::Sys], b, span)
                {
                    core_caps.push(ca);
                }
                self.lower_slots_operand(args, &mut core_args);
                let t = match args.get(1) {
                    Some(a1) => {
                        let (e1, t1) = self.lower_expr(a1, None);
                        core_args.push(e1);
                        t1
                    }
                    None => self.infer.fresh_var(span, false),
                };
                for extra in args.iter().skip(2) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                ITy::option(t)
            }
            Builtin::Atomic(AtomicOp::New) | Builtin::Mutex => {
                let atomic = b == Builtin::Atomic(AtomicOp::New);
                let elem_var = match explicit_targs.as_ref().and_then(|ts| ts.first()) {
                    Some((t, _)) => t.clone(),
                    None => match expected.map(|t| self.infer.shallow_resolve(t)) {
                        Some(ITy::Atomic(inner)) if atomic => (**inner).clone(),
                        Some(ITy::Mutex(inner)) if !atomic => (**inner).clone(),
                        _ => self.infer.fresh_var(span, false),
                    },
                };
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, Some(&elem_var));
                    self.infer.unify(&elem_var, &t0);
                    core_args.push(e0);
                }
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                let mut resolved_elem = Box::new(self.infer.resolve(&elem_var));
                if explicit_targs.is_none() {
                    core_targs = vec![((*resolved_elem).clone(), span)];
                }
                // An owned payload is homed in the mutex's own region, which only a `Mutex` type
                // names (R-Home clause 15).
                if let ITy::Named(n, home @ Some(_), _) = &mut *resolved_elem
                    && !atomic
                    && self.env.decls.owns_home(n)
                {
                    *home = Some(IRegion::Named(HOME.to_string()));
                    core_targs.clear();
                }
                if atomic {
                    ITy::Atomic(resolved_elem)
                } else {
                    ITy::Mutex(resolved_elem)
                }
            }
            Builtin::Atomic(AtomicOp::Load) => {
                let elem = self.lower_atomic_operand(
                    explicit_targs.as_deref(),
                    args,
                    span,
                    &mut core_args,
                );
                if let Some(a1) = args.get(1) {
                    core_args.push(self.lower_expr(a1, Some(&ordering_ty())).0);
                }
                elem
            }
            Builtin::Atomic(
                AtomicOp::Store
                | AtomicOp::Swap
                | AtomicOp::FetchAdd
                | AtomicOp::FetchSub
                | AtomicOp::FetchAnd
                | AtomicOp::FetchOr
                | AtomicOp::FetchXor
                | AtomicOp::FetchMax
                | AtomicOp::FetchMin,
            ) => {
                let elem = self.lower_atomic_operand(
                    explicit_targs.as_deref(),
                    args,
                    span,
                    &mut core_args,
                );
                if let Some(a1) = args.get(1) {
                    let (e1, t1) = self.lower_expr(a1, Some(&elem));
                    self.infer.unify(&elem, &t1);
                    core_args.push(e1);
                }
                if let Some(a2) = args.get(2) {
                    core_args.push(self.lower_expr(a2, Some(&ordering_ty())).0);
                }
                if b == Builtin::Atomic(AtomicOp::Store) {
                    ITy::Unit
                } else {
                    elem
                }
            }
            Builtin::Atomic(AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak) => {
                let elem = self.lower_atomic_operand(
                    explicit_targs.as_deref(),
                    args,
                    span,
                    &mut core_args,
                );
                for idx in [1, 2] {
                    if let Some(ai) = args.get(idx) {
                        let (ei, ti) = self.lower_expr(ai, Some(&elem));
                        self.infer.unify(&elem, &ti);
                        core_args.push(ei);
                    }
                }
                for idx in [3, 4] {
                    if let Some(ai) = args.get(idx) {
                        core_args.push(self.lower_expr(ai, Some(&ordering_ty())).0);
                    }
                }
                ITy::Named("Result".into(), None, vec![elem.clone(), elem])
            }
            Builtin::Atomic(AtomicOp::IntoInner) => {
                let elem = match explicit_targs.as_ref().and_then(|ts| ts.first()) {
                    Some((t, _)) => t.clone(),
                    None => self.infer.fresh_var(span, false),
                };
                if let Some(a0) = args.first() {
                    let want = ITy::Atomic(Box::new(elem.clone()));
                    let (e0, t0) = self.lower_expr(a0, Some(&want));
                    self.infer.unify(&want, &t0);
                    core_args.push(e0);
                }
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                self.infer.resolve(&elem)
            }
            Builtin::Fence | Builtin::CompilerFence => {
                for a in args {
                    core_args.push(self.lower_expr(a, Some(&ordering_ty())).0);
                }
                ITy::Unit
            }
            Builtin::Proved(_)
            | Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitNot
            | Builtin::SaturatingAdd
            | Builtin::SaturatingSub
            | Builtin::SaturatingMul
            | Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem
            | Builtin::Bits(_)
            | Builtin::SelectUnpredictable => self.lower_by_sig(b, args, expected, &mut core_args),
            Builtin::Add
            | Builtin::Sub
            | Builtin::Mul
            | Builtin::Div
            | Builtin::Rem
            | Builtin::Shl
            | Builtin::Shr => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                self.lower_by_sig(b, args, expected, &mut core_args)
            }
            Builtin::SpinLoop => ITy::Unit,
            Builtin::Prefetch | Builtin::PrefetchWrite => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Unit
            }
            Builtin::Unwrap | Builtin::Expect => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                let elem_var = match explicit_targs.as_ref().and_then(|ts| ts.first()) {
                    Some((t, _)) => t.clone(),
                    None => {
                        let v = self.infer.fresh_var(span, true);
                        if let Some(exp) = expected {
                            self.infer.unify(&v, exp);
                        }
                        v
                    }
                };
                let opt_ty = ITy::Named("Option".into(), None, vec![elem_var.clone()]);
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, Some(&opt_ty));
                    self.infer.unify(&opt_ty, &t0);
                    core_args.push(e0);
                }
                if b == Builtin::Expect
                    && let Some(a1) = args.get(1)
                {
                    let (e1, t1) = self.lower_expr(a1, Some(&ITy::Str));
                    self.infer.unify(&ITy::Str, &t1);
                    core_args.push(e1);
                }
                let resolved_elem = self.infer.resolve(&elem_var);
                if explicit_targs.is_none() {
                    core_targs = vec![(resolved_elem.clone(), span)];
                }
                resolved_elem
            }
            Builtin::PanicBounds => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                let usize_ty = ITy::Fixed(IntTy::Usize);
                for a in args {
                    let (e, t) = self.lower_expr(a, Some(&usize_ty));
                    self.infer.unify(&usize_ty, &t);
                    core_args.push(e);
                }
                ITy::Never
            }
            Builtin::PanicDetail => {
                if explicit_caps.is_none()
                    && let Some(c) = self.resolve_panic_cap(span)
                {
                    core_caps.push(c);
                }
                // No expected types: the message is a `Str` literal, which needs no inference,
                // and a byte array is viewed as the Core call takes it (`byte_view_arg`).
                let view = ITy::byte_view(Mutability::Shared);
                for a in args {
                    let (e, t) = self.lower_expr(a, None);
                    core_args.push(self.weaken_arg(&view, &[], e, t).0);
                }
                ITy::Never
            }
            Builtin::Bytes(op) => {
                // A view argument is lowered without an expected type, then viewed as the
                // built-in takes it (`byte_view_arg`): no array unsizes in Core W.
                let (params, ret) = op.signature();
                for (i, a) in args.iter().enumerate() {
                    let exp = params.get(i).map(ITy::from_ty);
                    let e = match &exp {
                        Some(t @ ITy::Borrow(m, _, _)) if t.is_byte_view(*m) => {
                            self.byte_view_arg(a, *m)
                        }
                        _ => self.lower_expr(a, exp.as_ref()).0,
                    };
                    core_args.push(e);
                }
                // A panic site traps through the `Panic` in scope; with none, an op with a
                // proved form elaborates to it (R-EntryFact), as `v[i]` on a `Buf` does.
                if explicit_caps.is_none() && op.panics() {
                    match self.resolve_panic_cap_quiet(span) {
                        Ok(c) => core_caps.push(c),
                        Err(_) if op.proved().is_some() => {}
                        Err(err) => self.push_missing(err, "Panic", None, &[], None),
                    }
                }
                ITy::from_ty(&ret)
            }
            // The array built-ins are the elaboration of the index, repeat and view forms
            // (surface.md §5), not names a program calls.
            Builtin::Array(_) => {
                let msg = format!(
                    "`{b}` is Core W: write `a[i]`, `&a[i]`, `&mut a[i]`, `[x; N]`, `[]` or `a.as_slice()`"
                );
                self.err(SRule::Name, span, msg);
                ITy::Error
            }
            Builtin::Word(op) => {
                // `T` is named, or a store's operand's, or a load's expected type; the view is
                // lowered as the byte built-ins' are (`byte_view_arg`).
                let t = match explicit_targs.as_ref().and_then(|ts| ts.first()) {
                    Some((t, _)) => t.clone(),
                    None => self.infer.fresh_var(span, true),
                };
                if !op.stores()
                    && let Some(exp) = expected
                {
                    self.infer.unify(&t, exp);
                }
                for (i, a) in args.iter().enumerate() {
                    if i == 0 && !op.on_str() {
                        let e = self.byte_view_arg(a, Mutability::of(op.stores()));
                        core_args.push(e);
                        continue;
                    }
                    let exp = match i {
                        0 => Some(ITy::Str),
                        1 => Some(ITy::Fixed(IntTy::Usize)),
                        2 => Some(t.clone()),
                        _ => None,
                    };
                    let (e, ti) = self.lower_expr(a, exp.as_ref());
                    if i == 2 {
                        self.infer.unify(&t, &ti);
                    }
                    core_args.push(e);
                }
                // Every word built-in has a proved form, so with no `Panic` in scope the call
                // elaborates to it (R-EntryFact), as `byte_at` does.
                if explicit_caps.is_none()
                    && let Ok(c) = self.resolve_panic_cap_quiet(span)
                {
                    core_caps.push(c);
                }
                let t = self.infer.resolve(&t);
                if explicit_targs.is_none() {
                    core_targs = vec![(t.clone(), span)];
                }
                if op.stores() { ITy::Unit } else { t }
            }
            Builtin::Simd(op) => self.lower_simd_operands(
                op,
                explicit_targs.as_deref(),
                explicit_caps.is_none(),
                args,
                span,
                expected,
                (&mut core_targs, &mut core_caps, &mut core_args),
            ),
            Builtin::Float(FloatOp::FromBits) => self.lower_from_bits(
                explicit_targs.as_deref(),
                args,
                span,
                expected,
                &mut core_targs,
                &mut core_args,
            ),
            Builtin::Float(_) => self.lower_by_sig(b, args, expected, &mut core_args),
            Builtin::Convert(op) => {
                // `from<S, D>(x)`, `try_from<S, D>(x)`, `wrap<S, D>(x)`, `sat<S, D>(x)`
                // Note: in surface syntax, `wrap::<D>(x)` might pass 1 targ `D` or 2 targs `S, D`, or 0 targs!
                let (src_var, dst_var) = match explicit_targs.as_deref() {
                    Some([(s, _), (d, _)]) => (s.clone(), d.clone()),
                    Some([(d, _)]) => (self.infer.fresh_var(span, true), d.clone()),
                    _ => (
                        self.infer.fresh_var(span, true),
                        self.infer.fresh_var(span, true),
                    ),
                };
                if op == ConvertOp::TryFrom {
                    let exp_opt = ITy::Named("Option".into(), None, vec![dst_var.clone()]);
                    if let Some(exp) = expected {
                        self.infer.unify(&exp_opt, exp);
                    }
                } else if let Some(exp) = expected {
                    self.infer.unify(&dst_var, exp);
                }
                if let Some(a0) = args.first() {
                    let (e0, t0) = self.lower_expr(a0, Some(&src_var));
                    self.infer.unify(&src_var, &t0);
                    core_args.push(e0);
                }
                for extra in args.iter().skip(1) {
                    core_args.push(self.lower_expr(extra, None).0);
                }
                let res_src = self.infer.resolve(&src_var);
                let res_dst = self.infer.resolve(&dst_var);
                core_targs = vec![(res_src, span), (res_dst.clone(), span)];
                if op == ConvertOp::TryFrom {
                    ITy::option(res_dst)
                } else {
                    res_dst
                }
            }
            Builtin::Raw(op) => self.lower_raw_call(
                op,
                args,
                span,
                expected,
                super::raw::RawCall {
                    targs: explicit_targs.as_deref(),
                    caps: explicit_caps.as_deref(),
                    core_targs: &mut core_targs,
                    core_caps: &mut core_caps,
                    core_args: &mut core_args,
                },
            ),
        };

        self.unify_expected(expected, &ret_ty);
        let resolved_ret = self.infer.resolve(&ret_ty);
        let expr = self.mk(
            ExprKind::Call {
                callee: b.name().to_string(),
                targs: Vec::new(),
                caps: core_caps,
                args: core_args,
            },
            span,
            resolved_ret.clone(),
        );
        self.per.targs_itys.insert(expr.id, core_targs);
        if matches!(b, Builtin::Atomic(_) | Builtin::Mutex) {
            self.per.optional_targs.insert(expr.id);
        }
        (expr, resolved_ret)
    }
}
