//! Built-in functions.

use super::enter_cap;
use super::places::RegionStore;
use super::*;
use crate::syntax::RootEffect;
use simd::simd_operand_hint;

/// A region owner operand (`Checker::owner_place`).
struct OwnerAt {
    /// How messages name it.
    label: String,
    region: String,
    class: RegionClass,
    /// The release list its place's type fixes (a field, a parameter); `None` for an owner
    /// local, whose type grows with what it stores (R-RegionRef clause 6).
    declared: Option<Vec<Ty>>,
    /// The owner local it is, by name.
    local: Option<String>,
    /// The local its place is rooted at: the owner, a holder of it, or a borrow of it.
    root: Option<usize>,
    /// Its place is a path of the handler's `self`, an owner the state holds: what a value read
    /// out of it depends on (`state_read_origins`), its backings' stand-in (`Ctx::self_backs`)
    /// among them.
    state: Option<BTreeSet<usize>>,
}

impl OwnerAt {
    /// What the owner depends on: its root's origins, and the state's where it is a path of
    /// `self`; its backings are among them (`Ctx::backings`).
    fn origins(&self, flow: &Flow) -> BTreeSet<usize> {
        let mut origins = self.state.clone().unwrap_or_default();
        if let Some(root) = self.root {
            origins.extend(flow.origins(root).iter().copied());
        }
        origins
    }
}

impl<'p> Checker<'p> {
    pub(super) fn check_builtin(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            name,
            targs,
            caps,
            args,
            span,
            ..
        } = s;
        let spec = name.spec();
        let n = spec.arity;
        let ok = spec.admits(args.len());
        if !ok {
            let msg = format!("`{name}` takes {} arguments", spec.arity_text());
            self.err(Rule::Arity, span, msg);
        }
        if !spec.targs.admits(targs.len()) {
            let msg = match spec.targs {
                TypeArity::AtMostOne => format!(
                    "`{name}` takes at most 1 type argument, {} given",
                    targs.len()
                ),
                TypeArity::Exact(k) => {
                    format!("`{name}` takes {k} type argument(s), {} given", targs.len())
                }
            };
            self.err(Rule::TypeArity, span, msg);
        }
        if spec.caps == CapArity::None && !caps.is_empty() {
            self.err(Rule::Arity, span, format!("`{name}` takes no capabilities"));
        }
        // The nullary ones check nothing further.
        if !ok && n != 0 {
            return ExprInfo::of(match name {
                Builtin::Push | Builtin::DropEmpty => Ty::Unit,
                _ => Ty::Error,
            });
        }
        // Its `&mut p` operands are written and handed back, so `p` may lie in storage a handle
        // reaches (W-Type clause 15); a result that may hold an `&mut` may hold one into `p`,
        // which is then judged as any other `&mut p` (`array_mut`, `array_view_mut`, `rc`). A
        // result that may hold a borrow lends each borrow operand, which is then judged as any
        // other borrow of a `shared` receiver's `mut` field (`array_ref`, R-SharedState clause 8).
        let made = ctx.mark_builtin(args);
        let info = self.dispatch_builtin(ctx, flow, s);
        let lends = self.carries_borrow(&info.ty);
        let lends_mut = self.has_mut_borrow(&info.ty);
        for a in args.iter().filter(|a| made.contains(&a.id)) {
            if let ExprKind::Borrow(m, place) = &a.kind {
                if lends {
                    self.cell_borrow(ctx, place, a.span);
                }
                if lends_mut && m.is_mut() {
                    self.handed_mut_lend(ctx, place, a.span);
                }
            }
        }
        ctx.unmark_builtin(made);
        info
    }

    /// `check_builtin`'s per-built-in judgement, on a site of the right arity.
    fn dispatch_builtin(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let &BuiltinSite {
            name,
            targs,
            caps,
            args,
            span,
            expected,
            ..
        } = s;
        match name {
            Builtin::Arena => self.check_owner_new(ctx, flow, name, RegionClass::Arena, caps, span),
            Builtin::TrackedArena => {
                self.check_owner_new(ctx, flow, name, RegionClass::Tracked, caps, span)
            }
            Builtin::Pool => self.check_owner_new(ctx, flow, name, RegionClass::Pool, caps, span),
            Builtin::Slots => self.check_slots_new(ctx, flow, caps, span),
            Builtin::Queue => ExprInfo::of(Ty::NewQueue).with_owner(Owner::Fresh),
            // The interpreter's realisation of a `strict` resume (R-Migrate clause 3): a move
            // of the clause's continuation, whose S edge made its state portable.
            Builtin::Migrate => ExprInfo::of(Ty::Unit),
            Builtin::Coin => ExprInfo::of(Ty::Bool),
            Builtin::Choice => {
                let ExprInfo { ty: t, eff, .. } = self.check_expr(ctx, flow, &args[0]);
                self.expect_ty(&Ty::Int, &t, args[0].span);
                ExprInfo::new(Ty::Int, eff)
            }
            // R-Device clause 13: the root's `Loopback` settles the simulated tree's unsynced
            // changes as a crash or a failed sync would, anywhere it is in scope. The operands are
            // checked as every built-in's (`check_operands`): `disk_lose`'s descriptor is held while
            // its `how` runs (hole 4554). `disk_lose`'s first operand is a `&Fd`, every other an
            // `Int`.
            Builtin::DiskUnsynced | Builtin::DiskSettle | Builtin::DiskLose => {
                let Some(mut eff) = self.root_cap(ctx, flow, name, caps, span) else {
                    return ExprInfo::of(Ty::Error);
                };
                let fd = |i: usize| name == Builtin::DiskLose && i == 0;
                let hint = |_: &mut Self, i, _: &[ExprInfo]| (!fd(i)).then_some(Ty::Int);
                let ops = self.check_operands(ctx, flow, (name, args), hint, span);
                for (i, (x, a)) in ops.infos.iter().zip(args).enumerate() {
                    let want = if fd(i) {
                        Ty::Borrow(Mutability::Shared, Box::new(Ty::Fd), None)
                    } else {
                        Ty::Int
                    };
                    self.expect_ty(&want, &x.ty, a.span);
                }
                eff.join(ops.eff);
                ExprInfo::new(Ty::Int, eff)
            }
            Builtin::Rc(count) => {
                let Some(got) = self.backing_cap(ctx, flow, name, caps, span) else {
                    return ExprInfo::of(Ty::Error);
                };
                let r = alloc_region(&got[0]);
                let info = self.check_expr_in(ctx, flow, &args[0], Some(&r));
                if !self.recheck_caps(ctx, flow, caps, &got) {
                    return ExprInfo::new(Ty::Error, info.eff);
                }
                let here = self.check_allocation(
                    ctx,
                    flow,
                    &got,
                    &info,
                    &format!("{name}[{}]", caps[0]),
                    span,
                );
                let ExprInfo {
                    ty: t,
                    mut eff,
                    origins,
                    value_gets,
                    ..
                } = info;
                eff.join(here);
                match self.region_class(ctx, &r) {
                    Some(cls @ RegionClass::Tracked) => {
                        let (os, gets) = (&origins, &value_gets);
                        self.check_released_payload(ctx, flow, cls, &r, None, &t, os, gets, span);
                    }
                    Some(RegionClass::Pool) => {
                        let msg = format!(
                            "`{name}` takes an `Arena` or `Tracked` owner, not pool `{r}` (use `gen_new`)"
                        );
                        self.err(Rule::RegionRef, span, msg);
                    }
                    // A cell of an arena, a heap, or an abstract region runs its payload's glue at
                    // its last handle; one in a cycle never does, which leaks memory but must not
                    // leak a linear value or a region owner's release (R-RegionRef clause 10).
                    Some(RegionClass::Arena) | None
                        if self.is_linear(&t)
                            || self.idx.owns_owner(&t, self.scope.tparams.tps()) =>
                    {
                        let msg = format!(
                            "`{name}` in `{r}` may leave cells in a cycle that is never destroyed, so `{t}` must not be linear or hold a region owner (use `tracked_arena`, which releases every cell)"
                        );
                        self.err(Rule::RegionRef, span, msg);
                    }
                    Some(RegionClass::Arena) | None => {}
                }
                ExprInfo::new(Ty::Rc(count, r, Box::new(t)), eff).with_origins(origins)
            }
            Builtin::RcClone(count) => {
                let arg = self.check_expr(ctx, flow, &args[0]);
                match arg.ty {
                    Ty::Borrow(_, t, _) if matches!(*t, Ty::Rc(c, ..) if c == count) => {
                        // The clone is the referent's value: it depends on what the `Rc` depends
                        // on, not on the borrow (decision 67: a read through `&a` takes `a`'s).
                        let origins = match &args[0].kind {
                            ExprKind::Borrow(_, place) => self.read_origins(ctx, flow, place),
                            _ => arg.origins,
                        };
                        ExprInfo::new(*t, arg.eff).with_origins(origins)
                    }
                    Ty::Error => ExprInfo::new(Ty::Error, arg.eff),
                    other => {
                        let msg = format!(
                            "`{name}` takes a `&{}` borrow, not `{other}`",
                            count.type_name()
                        );
                        self.err(Rule::Type, span, msg);
                        ExprInfo::of(Ty::Error)
                    }
                }
            }
            Builtin::Replace => self.check_replace(ctx, flow, args, span),
            Builtin::Swap => self.check_swap(ctx, flow, args, span),
            Builtin::Unbox => self.check_unbox(ctx, flow, caps, &args[0], span),
            Builtin::Push => {
                let queue = ctx.held_place(flow, &args[0]);
                let (mut eff, elem) = self.queue_place(ctx, flow, Builtin::Push, &args[0], span);
                let ExprInfo {
                    ty: vt,
                    eff: ve,
                    owner: ko,
                    ..
                } = self.check_expr(ctx, flow, &args[1]);
                eff.join(ve);
                self.place_after_operands(ctx, flow, queue);
                match elem {
                    Some((t, k)) => self.expect_ty(&Ty::Cont(Box::new(t), k), &vt, args[1].span),
                    None if !matches!(vt, Ty::Cont(..) | Ty::Error | Ty::Never) => self.err(
                        Rule::Type,
                        args[1].span,
                        format!("`push` takes a continuation, found `{vt}`"),
                    ),
                    None => {}
                }
                if matches!(vt, Ty::Cont(..)) || self.owns_cont(&vt) {
                    self.own_check(ctx, ko, "the pushed continuation", args[1].span);
                }
                let qo = match self.pure_place(ctx, &args[0]) {
                    Some(p) if matches!(*p.ty, Ty::Queue(..) | Ty::NewQueue) => p.owner(flow),
                    _ => Owner::Foreign,
                };
                self.own_check(ctx, qo, "the queue pushed into", args[0].span);
                if let Some(id) = ctx.var_local(&args[0]) {
                    flow.set_owner(id, qo.join(ko));
                }
                ExprInfo::new(Ty::Unit, eff)
            }
            Builtin::DropEmpty => {
                let q = &args[0];
                let (qt, eff) = match (&q.kind, self_field(q)) {
                    (ExprKind::Var(x), _) => {
                        let Some((id, ty)) = self.owned_value(ctx, flow, x, q.span) else {
                            return ExprInfo::of(Ty::Unit);
                        };
                        self.consume_local(ctx, flow, id);
                        (ty, Eff::default())
                    }
                    (_, Some(f)) => {
                        let (t, eff, from_self) = self.place_ty(ctx, flow, q);
                        if from_self || ctx.self_ty.is_some() {
                            self.take_self_field(ctx, flow, f, &t, span);
                        }
                        (t, eff)
                    }
                    _ => {
                        self.err(
                            Rule::Type,
                            q.span,
                            "`drop_empty` takes a queue variable or a `self.f` field",
                        );
                        return ExprInfo::of(Ty::Unit);
                    }
                };
                if !matches!(qt, Ty::Queue(..) | Ty::NewQueue | Ty::Error) {
                    self.err(
                        Rule::Type,
                        span,
                        format!("`drop_empty` needs a `Queue`, found `{qt}`"),
                    );
                }
                ExprInfo::new(Ty::Unit, eff)
            }
            Builtin::Pop => {
                let (eff, elem) = self.queue_place(ctx, flow, Builtin::Pop, &args[0], span);
                let ty = elem.map_or(Ty::Error, |(t, k)| Ty::Cont(Box::new(t), k));
                let owner = self.place_owner(ctx, flow, &args[0]);
                ExprInfo::new(ty, eff).with_owner(owner)
            }
            Builtin::AllocRef | Builtin::LeakRef => {
                let Some(at) = self.owner_place(ctx, name, &args[0], "a region owner", span) else {
                    return ExprInfo::of(Ty::Error);
                };
                let (cls, owner) = (at.class, &at.label);
                let r = &at.region;
                let ExprInfo {
                    ty: t,
                    mut eff,
                    origins,
                    value_gets,
                    ..
                } = self.check_expr_in(ctx, flow, &args[1], Some(r));
                // The allocation happens after the value is evaluated, which may end the owner.
                if !self.owner_live(ctx, flow, &at, &args[0]) {
                    return ExprInfo::new(Ty::Error, eff);
                }
                eff.join(self.through_backing(ctx, flow, &at, Role::Alloc, span));
                let ty = Ty::RRef(r.clone(), Box::new(t.clone()));
                if cls == RegionClass::Pool {
                    let msg = format!(
                        "`{name}` takes an `Arena` or `Tracked` owner, not pool `{owner}` (use `gen_new`)"
                    );
                    self.err(Rule::RegionRef, span, msg);
                } else if name == Builtin::LeakRef {
                    if self.destr(&t) != Destr::Forget {
                        self.err(
                            Rule::Forget,
                            span,
                            format!("`leak_ref` skips the destructor, so it requires a `forget` type; `{t}` is not"),
                        );
                    }
                } else if cls == RegionClass::Tracked {
                    let (os, gets) = (&origins, &value_gets);
                    let declared = at.declared.as_deref();
                    self.check_released_payload(ctx, flow, cls, r, declared, &t, os, gets, span);
                } else if self.must_destroy(&t) {
                    self.err(
                        Rule::RegionRef,
                        span,
                        format!("arena `{r}` runs no destructors and frees no boxes, and `{t}` must be destroyed (use `tracked_arena`, or `leak_ref` for a `forget` type)"),
                    );
                }
                ExprInfo::new(ty, eff).with_origins(origins)
            }
            Builtin::Slot(op) => self.check_slot_op(ctx, flow, op, caps, args, span),
            Builtin::SlotSubmit => self.check_slot_submit(ctx, flow, caps, args, span),
            Builtin::SysRun | Builtin::SysTry | Builtin::SysRunIn => {
                self.check_sys(ctx, flow, name, caps, args, span)
            }
            Builtin::Device(_) => {
                self.err(
                    Rule::Device,
                    span,
                    "a device op is written only as `slot_submit`'s last operand or `sys_run`'s, `sys_try`'s or `sys_run_in`'s operand",
                );
                ExprInfo::of(Ty::Error)
            }
            Builtin::Task => self.check_task(ctx, flow, None, &args[0], span),
            Builtin::TaskIn => self.check_task(ctx, flow, Some(&args[0]), &args[1], span),
            Builtin::Atomic(op) => self.check_atomic_op(ctx, flow, op, s),
            Builtin::Fence | Builtin::CompilerFence => self.check_fence(ctx, flow, name, &args[0]),
            Builtin::Mutex => self.check_mutex_new(ctx, flow, targs, &args[0], span, expected),
            Builtin::Add
            | Builtin::Sub
            | Builtin::Mul
            | Builtin::Div
            | Builtin::Rem
            | Builtin::Shl
            | Builtin::Shr => self.check_panic_arith(ctx, flow, s),
            Builtin::Raw(op) => self.check_raw(ctx, flow, op, s),
            Builtin::Proved(op) => {
                let (info, amount) = self.check_by_sig_amount(ctx, flow, s, None);
                self.check_proved(ctx, flow, op, s, info, amount)
            }
            Builtin::Unwrap | Builtin::Expect => self.check_panic_unwrap(ctx, flow, s),
            Builtin::PanicBounds => {
                let usize_ty = Ty::Fixed(IntTy::Usize);
                self.check_panic_never(ctx, flow, s, &[usize_ty.clone(), usize_ty])
            }
            Builtin::PanicDetail => {
                let view = Ty::byte_view(Mutability::Shared);
                self.check_panic_never(ctx, flow, s, &[Ty::Str, view])
            }
            Builtin::Float(FloatOp::FromBits) => self.check_from_bits(ctx, flow, s),
            Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem
            | Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitNot
            | Builtin::SaturatingAdd
            | Builtin::SaturatingSub
            | Builtin::SaturatingMul
            | Builtin::Bits(_)
            | Builtin::SelectUnpredictable
            | Builtin::Float(_) => self.check_by_sig(ctx, flow, s, None),
            Builtin::SpinLoop => ExprInfo::of(Ty::Unit),
            Builtin::Prefetch | Builtin::PrefetchWrite => self.check_prefetch(ctx, flow, s),
            Builtin::Convert(op) => self.check_convert(ctx, flow, op, targs, args, span),
            Builtin::Bytes(op) => self.check_bytes_op(ctx, flow, op, s),
            Builtin::Array(op) => self.check_array_op(ctx, flow, op, s),
            Builtin::Word(op) => self.check_value_op(
                ctx,
                flow,
                s,
                |i, t, _| match i {
                    0 if op.on_str() => Some(Ty::Str),
                    1 => Some(Ty::Fixed(IntTy::Usize)),
                    2 => t.cloned(),
                    _ => None,
                },
                |me, ctx, flow, target, tys| me.word_result(ctx, flow, op, target, tys, s),
            ),
            Builtin::Simd(op) => self.check_value_op(
                ctx,
                flow,
                s,
                |i, t, done| simd_operand_hint(op, i, t, done),
                |me, ctx, flow, target, tys| me.simd_result(ctx, flow, op, target, tys, s),
            ),
            Builtin::Gen(op) => self.check_gen_op(ctx, flow, op, s),
        }
    }

    /// `arena[c]()`, `tracked_arena[c]()`, `pool[c]()`: a new owner of class `cls`, backed by
    /// `c`, whose `alloc` is `tail` (R-Owner): the owner refills inside allocations and
    /// `gen_new`, which take no A edge of their own.
    fn check_owner_new(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        name: Builtin,
        cls: RegionClass,
        caps: &[CapArg],
        span: Span,
    ) -> ExprInfo {
        let ty = Ty::Owner(cls, None, Vec::new());
        let Some(got) = self.backing_cap(ctx, flow, name, caps, span) else {
            return ExprInfo::of(ty);
        };
        let _ = self.recheck_caps(ctx, flow, caps, &got);
        let c = &got[0];
        if let Some(k) = c.sig.kinds.get("alloc").filter(|k| **k != Kind::Tail) {
            let msg = format!(
                "`{name}` draws its storage from `{}`, whose `alloc` is `{k}`: an owner's backing `alloc` is `tail`",
                c.sig.key()
            );
            let why = vec![c.cause(Narrowing::Kind("alloc".into(), Kind::Tail))];
            self.err_blamed(Rule::Owner, caps[0].span, msg, Vec::new(), why);
        }
        // The owner's allocations and its release run the backing's clauses: charged here,
        // where the backing is named (R-Owner), as its `free`, with no edge of its own.
        let mut eff = self.op_eff(ctx, c, "free");
        let what = format!("`{name}`");
        let loans = self.entry_check(ctx, flow, &eff, &[], false, (span, &what));
        eff.loans.join(loans);
        // The owner holds its backing: it depends on the instance and on what its fields
        // borrow, so it cannot outlive them (R-Escape), and its uses find their backing through
        // that dependency wherever the owner goes (`backings`).
        ExprInfo::new(ty, eff).with_origins(c.node.into_iter().collect())
    }

    /// An allocation (`role` `Alloc`) or a release (`Free`) through owner `at` runs its
    /// backings' clauses (R-Owner clause 9): what the owner depends on must still be owned
    /// (R-Escape), its backings are entered here (`enter_backings`, which makes the charge of
    /// one out of view, R-Owner clause 7), and what it writes (`owner_writes`: its allocator
    /// state, its backings' writes) is written here. Rows in view were charged where it was
    /// created.
    fn through_backing(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        at: &OwnerAt,
        role: Role,
        span: Span,
    ) -> Eff {
        if let Some(x) = &at.local
            && let Some(&Binding::Local(id)) = ctx.lookup(x)
        {
            self.check_deps(ctx, flow, id, span);
        }
        let origins = at.origins(flow);
        self.owner_writes(ctx, flow, &origins, Role::Alloc, &at.region, span);
        let here = (self.at.map(Point::At), span);
        self.enter_backings(
            ctx,
            flow,
            &origins,
            here,
            (role, None),
            "this use of its owner",
        )
    }

    /// A use at `at` (`how` names it) of the owners a value holding `origins` is, holds or
    /// borrows that runs their backings' clauses: an allocation through one (`role` `Alloc`), or
    /// its release (`Free`; R-Owner clause 5), with the value's type (`None` for an owner
    /// operand). Each backing in view (`backings`) is entered,
    /// checked against what is borrowed here (R-Loan) by `entry_check`, and one a migration
    /// point left behind is used on another thread (R-Migrate, `stale_use`). One not in view is
    /// the caller's or the `with`'s to enter (`backing_reach`), and charged here
    /// (`owner_charge`).
    pub(super) fn enter_backings(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        origins: &BTreeSet<usize>,
        (at, span): (Option<Point>, Span),
        role: (Role, Option<&Ty>),
        how: &str,
    ) -> Eff {
        let mut e = self.backing_entry(ctx, flow, (origins, NO_ARGS), (at, span), role, how);
        if !e.enters.is_empty() {
            // Visited at `at` above, not at the expression around it.
            let entry = Eff {
                enters: e.enters.clone(),
                ..Eff::default()
            };
            let loans = self.entry_check(ctx, flow, &entry, &[], false, (span, how));
            e.loans.join(loans);
        }
        self.backings_write(ctx, flow, origins, span);
        e
    }

    /// What the clauses of the backings of the owners a value holding `origins` is, holds or
    /// borrows write, written here as a perform on each writes it (`enter_op`): beside what runs
    /// beside it, ending the variants and forgetting the facts it may change. One not in view
    /// may write any storage a handle reaches.
    fn backings_write(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        origins: &BTreeSet<usize>,
        span: Span,
    ) {
        let carried = self.carried(ctx, flow, origins);
        let unseen = carried.unseen.is_some();
        let nodes: Vec<usize> = carried.known.iter().filter_map(|b| b.node).collect();
        for &n in &nodes {
            self.run_writes(ctx, flow, n, Some((&[], None)), span);
        }
        self.forget_ran(ctx, flow, &nodes);
        if unseen {
            self.forget_unknown_writes(ctx, flow);
        }
    }

    /// `enter_backings` but for the R-Loan check, which a call or perform makes once with
    /// everything else it enters: the backings' instances and Δ_inst it enters. `handed` are
    /// the values the code running the backing was handed (a call's or perform's arguments),
    /// which it holds while the backing runs. Every use of an owner's backings comes through
    /// here, so this is where one out of view is charged (`owner_charge`, R-Owner clause 7):
    /// the use's own, `Free` for a release, `Alloc` for an allocation and for code that may do
    /// either (a callee, a perform, a `with`'s clauses, a resumed body).
    pub(super) fn backing_entry(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (origins, handed): (&BTreeSet<usize>, ArgParts),
        (at, span): (Option<Point>, Span),
        role: (Role, Option<&Ty>),
        how: &str,
    ) -> Eff {
        if let Some(at) = at {
            self.visit(Edge::Backing { at });
        }
        let carried = self.carried(ctx, flow, origins);
        let charge = self.owner_charge(&carried, role);
        let (mut backs, reach) = ctx.backing_reach(flow, origins, &carried.known);
        // An owner it reaches was handed to this code (a parameter's, a field's, a `T`'s or an
        // `R`'s value), whatever others it reaches in view: its backing is code this code cannot
        // see (R-Unseen clause 1), met here, and carried as a stand-in instance wherever what
        // this use belongs to runs (a closure, a child, an instance holding the owner).
        if carried.unseen.is_some() {
            let reached = flow.reach(origins);
            self.unseen_backing(ctx, flow, (&reached, handed), span);
            // The clauses of a capability write what an owner its op lent draws from.
            if reached.iter().any(|&n| self.owner_handed(ctx, n)) {
                self.note_beside_tasks(ctx, flow, &[PutBy::Backing], None);
            }
            backs.insert(self.stand_in(ctx, reached, true));
        }
        let used = ctx.owner_tokens(flow, origins);
        self.stale_use(ctx, flow, used, span, how);
        let mut e = Eff {
            enters: reach.into_keys().collect(),
            backs: backs.into_iter().collect(),
            atoms: charge.map(|a| (a, OUTER)).into_iter().collect(),
            ..Eff::default()
        };
        // Charged where the use runs: a release at a scope's end is no expression's.
        e.mark_sites(span, ExprId::default());
        e
    }

    /// The arguments `entered` (by index into `args`) of a call, perform or `with` whose code
    /// allocates through or releases an owner each is, holds or borrows: the callee's or
    /// closure's summary (`enters_backings`), an op's parameter types, every one a callback
    /// whose body is unknown is handed, or the constructor arguments for the fields
    /// whose owners a handler's clauses or `finally` use (`StateMarks::backed_owners`). Each
    /// enters the backings it brings (`backing_entry`), the caller's own when not in view here
    /// (R-Owner clause 9), while that code holds every argument it was handed. `at` is the
    /// point the entry runs at, `None` for a `with`, whose instance enters them where it is
    /// entered and at its exits.
    pub(super) fn enter_arg_backings(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        entered: impl IntoIterator<Item = usize>,
        args: ArgParts,
        (at, span, what): (Option<Point>, Span, &str),
    ) -> Eff {
        let mut here = Eff::default();
        for i in entered {
            if let Some(o) = args.2.get(i) {
                let how = format!("{what}'s use of argument {}", i + 1);
                here.join(self.backing_entry(
                    ctx,
                    flow,
                    (o, args),
                    (at, span),
                    (Role::Alloc, args.1.get(i)),
                    &how,
                ));
            }
        }
        here
    }

    /// What that code writes entering them (`backings_write`), written where the call forgets
    /// what its callee writes: past the callee's entry facts, before its result facts. A
    /// `with`'s clauses write theirs where they run, through the instance's node. An argument
    /// whose own type may carry none (a generic callee's `T`, here handle-free) brings none.
    pub(super) fn arg_backings_write(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        entered: &[usize],
        (_, tys, origins): ArgParts,
        span: Span,
    ) {
        for &i in entered {
            if let (Some(t), Some(o)) = (tys.get(i), origins.get(i))
                && self.idx.may_carry(t)
            {
                self.backings_write(ctx, flow, o, span);
            }
        }
    }

    /// R-FrameAlloc: a frame chunk is taken where no rule charges an A edge (a call's or a
    /// child's start, a task's making, a clause's entry), so the frame capability `c`'s `alloc`
    /// is `tail`, as an owner's backing's is (R-Owner clause 6); `what` names the frame.
    pub(super) fn frame_alloc_tail(&mut self, c: &CapInfo, span: Span, what: &str) {
        if let Some(k) = c.sig.kinds.get("alloc").filter(|k| **k != Kind::Tail) {
            let msg = format!(
                "{what} is a chunk taken from `{}`, whose `alloc` is `{k}`: a frame's `alloc` is `tail`",
                c.sig.key()
            );
            let why = vec![c.cause(Narrowing::Kind("alloc".into(), Kind::Tail))];
            self.err_blamed(Rule::FrameAlloc, span, msg, Vec::new(), why);
        }
    }

    /// `slots[c]()`: a fresh continuation table whose state, slot array and tasks' frames `c`
    /// allocates.
    fn check_slots_new(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: &[CapArg],
        span: Span,
    ) -> ExprInfo {
        let info = ExprInfo::of(Ty::NewSlots).with_owner(Owner::Fresh);
        let Some(got) = self.backing_cap(ctx, flow, Builtin::Slots, caps, span) else {
            return info;
        };
        let c = &got[0];
        let _ = self.recheck_caps(ctx, flow, caps, &got);
        self.frame_alloc_tail(c, caps[0].span, "a task's frame");
        // The table's handler allocates task frames through `c` in clauses that a `cross`
        // handler runs on any thread (R-FrameAlloc, R-ShareCap).
        if let Some((why, fact)) = self.token_moves(ctx, flow, c, &fixed()) {
            let msg = format!(
                "a `Slots` table allocates its tasks' frames through `{}`, {why}, in clauses that may run on any thread",
                c.sig.key()
            );
            self.err_blamed(Rule::FrameAlloc, caps[0].span, msg, Vec::new(), vec![fact]);
        }
        // The table's state is allocated here, and its release runs `c`'s `free`: charged here,
        // where the backing is named, as a perform on it with no edge of its own (its `alloc`
        // is `tail`, clause 13), as an owner's backing is (`check_owner_new`). What its
        // clauses' slot built-ins and tasks allocate is charged through the handler holding
        // the table, which carries `c` (R-BoundSupply clause 2).
        let mut eff = self.op_eff(ctx, c, "free");
        let what = format!("`{}`", Builtin::Slots);
        let loans = self.entry_check(ctx, flow, &eff, &[], false, (span, &what));
        eff.loans.join(loans);
        // The table holds `c`: it cannot outlive `c`'s instance (R-Escape).
        ExprInfo::new(Ty::NewSlots, eff)
            .with_owner(Owner::Fresh)
            .with_origins(c.node.into_iter().collect())
    }

    /// The one backing `Alloc` capability of `arena[c]()`, `slots[c]()`, `rc[c](v)`, …
    fn backing_cap(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        name: Builtin,
        caps: &[CapArg],
        span: Span,
    ) -> Option<Vec<CapInfo>> {
        let [cap] = caps else {
            self.err(
                Rule::Arity,
                span,
                format!(
                    "`{name}` takes 1 backing `Alloc` capability, {} given",
                    caps.len()
                ),
            );
            return None;
        };
        self.alloc_cap(ctx, flow, name.name(), cap)
    }

    /// `cap` resolved, if it is an `Alloc` capability, which `what` allocates through.
    pub(super) fn alloc_cap(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        what: &str,
        cap: &CapArg,
    ) -> Option<Vec<CapInfo>> {
        let got = self.resolve_caps(ctx, flow, std::slice::from_ref(cap))?;
        if got[0].sig.role != Role::Alloc {
            let msg = format!(
                "`{what}` takes an `Alloc` capability, not `{}`",
                got[0].sig.key()
            );
            self.err(Rule::Cap, cap.span, msg);
            return None;
        }
        Some(got)
    }

    /// The region owner `e` names as the first operand of `name` (`alloc_ref(a, v)`,
    /// `gen_free[p](o, g)`), with its region and class; `what` is the owner it takes. Its region
    /// is its type's brand (`owner_operand_region`), else W-Name. Types only: `owner_live`
    /// checks the owner is still there.
    fn owner_place(
        &mut self,
        ctx: &Ctx,
        name: Builtin,
        e: &Expr,
        what: &str,
        span: Span,
    ) -> Option<OwnerAt> {
        let local = ctx
            .var_local(e)
            .filter(|&id| matches!(ctx.locals[id].ty(), Ty::Owner(..)));
        let ty = self.pure_place(ctx, e).map(|p| p.ty.into_owned());
        let Some(Ty::Owner(class, _, declared)) = ty.as_ref().map(strip_pointers) else {
            if let ExprKind::Var(x) = &e.kind {
                self.err(Rule::Name, span, format!("`{x}` is not a region in scope"));
            } else {
                let found = ty.map_or_else(String::new, |t| format!(", found `{t}`"));
                self.err(Rule::Type, span, format!("`{name}` takes {what}{found}"));
            }
            return None;
        };
        let (class, declared) = (*class, declared.clone());
        let region = self.owner_operand_region(e, ty.as_ref()?, span)?;
        let root = ctx.place_root_local(e);
        let state = self_rooted(e).then(|| ctx.state_read_origins(e));
        Some(match local {
            Some(id) => OwnerAt {
                label: ctx.locals[id].name.clone(),
                region,
                class,
                declared: None,
                local: Some(ctx.locals[id].name.clone()),
                root,
                state,
            },
            None => OwnerAt {
                label: crate::print::expr(e),
                region,
                class,
                declared: Some(declared),
                local: None,
                root,
                state,
            },
        })
    }

    /// R-Home clause 6: the region an owner operand `e` of type `ty` names (a call's argument
    /// for an owner parameter, a built-in's owner operand, a handler's owner field): the brand
    /// of the owner it is or borrows (R-Owner). Else W-Name: an owner in a buffer's slot, in an
    /// enum's payload or in either of two binders names no region a handle could be checked
    /// against. A handler field's brand `_` is the instance's region as written: the units that
    /// read one (its clauses and `finally`) bind no other `_`.
    pub(super) fn owner_operand_region(&mut self, e: &Expr, ty: &Ty, span: Span) -> Option<String> {
        let named = ty.owner_brand().map(str::to_string);
        if named.is_none() {
            let msg = format!(
                "`{}` names no region: an owner is used through an owner local, a parameter borrowing one, the field holding its holder's home owner, or a borrow of exactly one of these",
                crate::print::expr(e)
            );
            self.err(Rule::Name, span, msg);
        }
        named
    }

    /// The brand of the place `e` (`a`, `c.f`): a handler's owner field argument, which is an
    /// owner by value (a borrow there is W-Type).
    pub(super) fn owner_named(&self, ctx: &Ctx, e: &Expr) -> Option<String> {
        Some(self.pure_place(ctx, e)?.ty.owner_brand()?.to_string())
    }

    /// R-Owner: the owner `at` is still there, after the operands evaluated after it.
    fn owner_live(&mut self, ctx: &mut Ctx, flow: &mut Flow, at: &OwnerAt, e: &Expr) -> bool {
        match &at.local {
            Some(x) => self.live_owner(ctx, flow, x, e.span).is_some(),
            None => {
                let before = self.diags.len();
                self.place_walk(ctx, flow, e, &mut BTreeSet::new());
                self.diags.len() == before
            }
        }
    }

    /// R-RegionRef's (tracked) or R-GenCheck's (pool) clauses for a payload stored in region
    /// `r` of class `cls`, which releases what it holds: a payload that must be destroyed joins
    /// the owner's release list (or must be in `declared`, the list a field's or parameter's
    /// type fixes: W-Type), its glue must not reach a peer that release may already have
    /// destroyed, and the owner depends on what the payload borrows.
    #[allow(clippy::too_many_arguments)]
    fn check_released_payload(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        cls: RegionClass,
        r: &str,
        declared: Option<&[Ty]>,
        t: &Ty,
        origins: &BTreeSet<usize>,
        value_gets: &BTreeSet<String>,
        span: Span,
    ) {
        let (rule, region, peers) = if cls == RegionClass::Pool {
            (Rule::GenCheck, "a pool region", "same-pool nodes")
        } else {
            (Rule::RegionRef, "a tracked region", "same-region peers")
        };
        if self.is_linear(t) {
            let msg = format!("`{t}` is linear; {region} cannot destroy it implicitly");
            self.err(rule, span, msg);
        }
        let binder = ctx.region_binder(r);
        let dr = self.drop_row(t);
        let reaches_peer = !dr.params.is_empty()
            || dr.gets.iter().any(|g| g == HOME || g == r)
            || value_gets.contains(r);
        if reaches_peer {
            self.err(
                rule,
                span,
                format!("the drop glue of `{t}` reads region `{r}`: it can reach {peers} that release may already have destroyed"),
            );
        } else if let Some(id) = binder
            && let Some(own) = self.own_storage(ctx, flow, id, (t, origins))
            && let Some(glue) = self.glue_seeing(t)
        {
            // A borrow names no region: one of `r`'s storage that the stored value holds where
            // glue its release runs can see it reaches a peer as `get⟨r⟩` does (decision 12630).
            let tail = super::places::peer_read_tail(&own);
            let msg = format!(
                "`alloc_ref` stores into tracked region `{own}` a value of type `{t}` holding a borrow of `{own}`'s own storage, which {glue} can see: {tail}"
            );
            self.err(rule, span, msg);
        }
        // A release list's entry is a by-value position: a stored owner is no binder's.
        let stored = t.stored_brands(false).subst_region(r, HOME);
        if let Some(ts) = declared
            && self.must_destroy(t)
            && !ts
                .iter()
                .any(|d| *d == stored || d.subst_region(r, HOME) == stored)
        {
            let list = ts.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ");
            let msg = format!(
                "this owner's type lists `[{list}]` for its release, which does not destroy `{t}`: list it in the field or parameter type"
            );
            self.err(Rule::Type, span, msg);
        }
        // The release list lives in the owner's type, so it follows every move of the owner;
        // its own region is written `home` there.
        if let Some(id) = binder
            && self.must_destroy(t)
            && let Ty::Owner(c, _, ts) = ctx.locals[id].ty_mut()
            && *c == cls
            && !ts.contains(&stored)
        {
            ts.push(stored);
        }
        let binder = binder.ok_or(r);
        self.region_store(ctx, flow, binder, (t, origins), RegionStore::Fresh, span);
    }

    /// Whether releasing a value of type `t` reads what it borrows: its drop glue, or the
    /// release of an instance it holds by value through its backing (R-Owner clauses 5, 8;
    /// `Carry::released`).
    pub(super) fn release_reads(&self, t: &Ty) -> bool {
        self.needs_drop(t) || self.idx.carry(t).released()
    }

    /// The continuation-table built-ins: a table is part of its handler's state, which owns its
    /// continuations, so it is used as `self.f` in its clauses and `finally` (R-ContCapture).
    /// They synchronise, so they are not plain writes (R-SharedState).
    fn check_slot_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: SlotOp,
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let name = Builtin::Slot(op);
        let s = &args[0];
        let field = self_field(s).filter(|_| ctx.resume_site && ctx.clause.is_some());
        let Some(f) = field else {
            self.err(
                Rule::ContCapture,
                s.span,
                format!("`{name}` takes a continuation table of this code's handler state, `self.f`, in its clauses and `finally` (outside closures)"),
            );
            return ExprInfo::of(Ty::Error);
        };
        if op.finally_only() && !ctx.clause.as_ref().is_some_and(|c| c.finally) {
            self.err(
                Rule::Par,
                span,
                format!("`{name}` is written only in `finally`, which runs the handler's tasks: a clause runs inside one of them"),
            );
        }
        // A group counts the tasks of its table, which only a `cross` handler's clauses make
        // (R-Device clause 15).
        if op.grouped()
            && !ctx
                .clause
                .as_ref()
                .is_some_and(|c| c.cross && one_slots_table(c))
        {
            self.err(
                Rule::Device,
                span,
                format!("`{name}` is written in a clause or `finally` of a `cross` handler with one `Slots` field: a group counts the tasks of that table"),
            );
        }
        if op == SlotOp::GroupJoin {
            let own = args.get(2).is_some_and(|k| matches!(&k.kind, ExprKind::Var(x)
                if matches!(ctx.lookup(x), Some(Binding::Local(id)) if flow.owner(*id) == Owner::OwnCont)));
            // Only a `linear` or `once` clause binds `cont k`, so its own `k` parks it.
            if !own {
                self.err(
                    Rule::Device,
                    args.get(2).map_or(span, |k| k.span),
                    "`slot_group_join`'s `k` is the clause's own continuation, the `cont k` binder of a `linear` or `once` clause: the join parks the code that performed it",
                );
            }
        }
        let (st, mut eff, _) = self.place_ty(ctx, flow, s);
        if name.spec().caps != CapArity::None {
            let Some(rx) = self.root_cap(ctx, flow, name, caps, span) else {
                return ExprInfo::of(Ty::Error);
            };
            eff.join(rx);
        }
        let elem = match &st {
            Ty::Slots(t, k) => Some(((**t).clone(), *k)),
            Ty::Error => None,
            t => {
                self.err(
                    Rule::Type,
                    s.span,
                    format!("`{name}` needs a `Slots` table, found `{t}`"),
                );
                None
            }
        };
        // A join's `k` is its clause's: a `linear` one fits a `linear` or `once` table, as
        // `slot_submit`'s does (R-Device clauses 1, 15), and no cancel reaches it once readied.
        let fits = |cl: Kind, k: Kind| cl == k || (cl == Kind::Linear && k == Kind::Once);
        let join_kind = |k: Kind| match ctx.clause.as_ref().map(|c| c.kind) {
            Some(cl) if op == SlotOp::GroupJoin && fits(cl, k) => cl,
            _ => k,
        };
        let (cont, join_cont) = match elem {
            Some((t, k)) => (
                Ty::Cont(Box::new(t.clone()), k),
                Ty::Cont(Box::new(t), join_kind(k)),
            ),
            None => (Ty::Error, Ty::Error),
        };
        let (waker, int, bool) = (Ty::Waker, Ty::Int, Ty::Bool);
        let group = Ty::Group;
        let group_ref = Ty::Borrow(Mutability::Shared, Box::new(Ty::Group), None);
        let wants: &[&Ty] = match op {
            SlotOp::Park => &[&waker, &cont],
            SlotOp::PushReady => &[&cont],
            SlotOp::Wake | SlotOp::Cancel => &[&waker],
            SlotOp::ReapAt | SlotOp::BytesAt | SlotOp::UntilAt | SlotOp::Label | SlotOp::Kill => {
                &[&int]
            }
            SlotOp::FailAt | SlotOp::ShortAt | SlotOp::EndAt => &[&int, &int],
            SlotOp::LabelAt => &[&int, &bool],
            SlotOp::GroupJoin => &[&group_ref, &join_cont],
            SlotOp::GroupClose => &[&group],
            SlotOp::GroupCancel => &[&group_ref],
            _ => &[],
        };
        let table = ctx.held_place(flow, s);
        let values = &args[1..=wants.len()];
        // `slot_group_close` consumes the group it ends (R-Device clause 15).
        if op == SlotOp::GroupClose {
            self.group_spots.extend(values.iter().map(|a| a.id));
        }
        let ops = self.check_operands(ctx, flow, (name, values), |_, _, _| None, span);
        for ((x, a), want) in ops.infos.into_iter().zip(values).zip(wants) {
            self.expect_ty(want, &x.ty, a.span);
            if self.owns_cont(&x.ty) {
                self.own_check(ctx, x.owner, "the stored continuation", a.span);
            }
        }
        eff.join(ops.eff);
        // In a clause of a `cross` handler another worker may take what is stored at once and
        // resume it beside the rest of the clause: the perform site's frame is no longer the
        // clause's to touch, as after `slot_submit` (R-HandOut clause 1).
        let hands_off = ctx.clause.as_ref().is_some_and(|c| c.cross && !c.finally);
        let ty = match op {
            SlotOp::New => Ty::Waker,
            SlotOp::Park | SlotOp::PushReady | SlotOp::GroupJoin => {
                if hands_off && let Some(f) = ctx.frame {
                    flow.set(f, false);
                }
                Ty::Unit
            }
            SlotOp::Wake | SlotOp::Killed | SlotOp::GroupCancelled => Ty::Bool,
            SlotOp::Next | SlotOp::Parked | SlotOp::JoinedParked => Ty::Bool,
            SlotOp::Take | SlotOp::TakeParked | SlotOp::TakeJoinedParked => cont,
            SlotOp::Done | SlotOp::CancelAll | SlotOp::Cancel | SlotOp::Kill => Ty::Unit,
            SlotOp::GroupClose | SlotOp::GroupCancel => Ty::Unit,
            SlotOp::Group => Ty::Group,
            SlotOp::Label => Ty::Int,
            SlotOp::Reap
            | SlotOp::Inflight
            | SlotOp::Enabled
            | SlotOp::ReapAt
            | SlotOp::BytesAt
            | SlotOp::Timed
            | SlotOp::UntilAt
            | SlotOp::LabelAt => Ty::Int,
            SlotOp::FailAt | SlotOp::ShortAt | SlotOp::EndAt => Ty::Int,
            SlotOp::Drop => {
                if ctx.self_fields.is_some() {
                    self.take_self_field(ctx, flow, f, &st, span);
                } else {
                    self.err(
                        Rule::Linear,
                        span,
                        "`slot_drop` consumes the table, which only `finally` owns",
                    );
                }
                Ty::Unit
            }
        };
        // `slot_new` and `slot_group` may grow the slot array and `slot_drop` releases it with
        // the table's state, each through the table's backing (R-FrameAlloc clause 1).
        let role = match op {
            SlotOp::New | SlotOp::Group => Some(Role::Alloc),
            SlotOp::Drop => Some(Role::Free),
            _ => None,
        };
        if let Some(role) = role {
            let origins = ctx.state_read_origins(s);
            eff.join(self.table_backing(ctx, flow, &origins, (role, &st), span));
        }
        if op != SlotOp::Drop {
            self.place_after_operands(ctx, flow, table);
        }
        // What it hands out is one of this handler's continuations.
        ExprInfo::new(ty, eff).with_owner(Owner::Own)
    }

    /// W-Move: a later operand may have moved the queue or table a built-in read first
    /// (`slot_drop`, `drop_empty`); the built-in then uses a moved value, as a call taking
    /// `&q` first would (`check_args_footed`).
    fn place_after_operands(&mut self, ctx: &Ctx, flow: &Flow, place: Option<(usize, Span)>) {
        if let Some((id, at)) = place {
            self.use_local(ctx, flow, id, false, at);
        }
    }

    /// `slot_submit[rx](self.s, w, k, op)` (R-Device): a clause of a `cross` handler parks its own
    /// continuation `k` in the table under `w`'s slot, and the device runs `op` for it. The op's
    /// borrow operands are loans `k` holds until the op completes.
    fn check_slot_submit(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let name = Builtin::SlotSubmit;
        let cl = ctx.clause.clone().filter(|c| {
            ctx.resume_site && !c.finally && c.cross && matches!(c.kind, Kind::Linear | Kind::Once)
        });
        let Some(cl) = cl else {
            self.err(
                Rule::Device,
                span,
                "`slot_submit` is written directly in a `linear` or `once` clause (not `finally`, not in a closure) of a `cross` handler",
            );
            return ExprInfo::of(Ty::Error);
        };
        let Some(rx) = self.root_cap(ctx, flow, name, caps, span) else {
            return ExprInfo::of(Ty::Error);
        };
        let s = &args[0];
        if self_field(s).is_none() || !one_slots_table(&cl) {
            self.err(
                Rule::Device,
                s.span,
                "`slot_submit`'s table is `self.f`, the handler's one `Slots[Unit, _]` field: only that table's `finally` drains what is in flight",
            );
        }
        let (st, mut eff, _) = self.place_ty(ctx, flow, s);
        eff.join(rx);
        match &st {
            Ty::Slots(t, k) if **t == Ty::Unit => {
                if !matches!(
                    (cl.kind, *k),
                    (Kind::Linear, Kind::Linear | Kind::Once) | (Kind::Once, Kind::Once)
                ) {
                    self.err(
                        Rule::Device,
                        span,
                        format!(
                            "a `{}` clause's continuation does not fit the table's `{k}`: `linear` fits `linear` or `once`, `once` fits `once`",
                            cl.kind
                        ),
                    );
                }
            }
            Ty::Error => {}
            t => self.err(
                Rule::Type,
                s.span,
                format!("`slot_submit` needs a `Slots[Unit, _]` table, found `{t}`"),
            ),
        }
        let w = self.check_expr(ctx, flow, &args[1]);
        self.expect_ty(&Ty::Waker, &w.ty, args[1].span);
        eff.join(w.eff);
        let own = match &args[2].kind {
            ExprKind::Var(x) if matches!(ctx.lookup(x), Some(Binding::Local(id)) if flow.owner(*id) == Owner::OwnCont) => {
                Some(x.as_str())
            }
            _ => None,
        };
        let Some(k) = own else {
            self.err(
                Rule::Device,
                args[2].span,
                "`slot_submit`'s `k` is the clause's own continuation, the `cont k` binder",
            );
            return ExprInfo::of(Ty::Error);
        };
        let msg = "`slot_submit` takes a device op `op_*(…)` as its last operand";
        let Some((op, oargs)) = self.device_operand(&args[3], Rule::Device, msg) else {
            return ExprInfo::of(Ty::Error);
        };
        if !op.submits() {
            // Reported, and checked on as the submit it would be, so its operands are used.
            let msg = format!(
                "`{}` is never in flight: it completes where it is made, so it is `sys_run`'s operand, not `slot_submit`'s",
                op.name()
            );
            self.err(Rule::Device, args[3].span, msg);
        }
        if let Some(want) = &cl.op_ret {
            self.expect_ty(want, &op.result(), args[3].span);
        }
        if !self.device_arity(op, oargs, args[3].span) {
            return ExprInfo::of(Ty::Error);
        }
        // A parameter may have been reassigned to clause storage, which dies when the clause returns.
        let perform_site: BTreeSet<usize> = (cl.clause_param_refs.values().copied())
            .chain(ctx.frame)
            .collect();
        let xs = self.device_args(ctx, flow, op, oargs, &mut eff, args[3].span);
        for ((p, a), x) in op.params().iter().zip(oargs).zip(xs) {
            // Not handed to the generic writer check (R-Spawn): `Fd`, `Int` and `usize` are leaf types, so no two operands alias.
            if !matches!(
                p,
                DeviceParam::FdRef | DeviceParam::BufMut | DeviceParam::Buf
            ) {
                continue;
            }
            // A shared `&` field of the handler (`self.l: &Fd`, `self.b: &Int`) is read-only, and its referent outlives the instance (R-Device clause 3).
            let shared_field = self_field(a).is_some_and(|f| {
                cl.fields
                    .iter()
                    .any(|h| h.name == f && matches!(h.ty, Ty::Borrow(Mutability::Shared, ..)))
            });
            if matches!(p, DeviceParam::FdRef | DeviceParam::Buf) && shared_field {
                // The device reads it until the op is reaped, while the body and its tasks
                // run: the body may not write it (`mark_beside`).
                ctx.mark_beside(a.span);
                continue;
            }
            // A copy's reborrow (R-Loan clause 14, `copy_reborrow`) is a loan node, no storage
            // the operand points into.
            let pts: BTreeSet<usize> = (x.origins.iter().copied())
                .filter(|&o| ctx.locals[o].kind != LocalKind::Loan)
                .collect();
            if pts.is_empty() || !pts.is_subset(&perform_site) {
                self.err(
                    Rule::Device,
                    a.span,
                    format!(
                        "`{}`'s borrow operand points only into the perform site, which the suspended task keeps alive, or is a shared `&` field of the handler the op only reads",
                        op.name()
                    ),
                );
            }
        }
        let _ = self.consume_cont(ctx, flow, k, args[2].span);
        // The device holds the perform site's frame from here: the clause may not touch what it lent.
        if let Some(f) = ctx.frame {
            flow.set(f, false);
        }
        ExprInfo::new(Ty::Unit, eff)
    }

    /// `sys_run[s](op_*(…))`, `sys_try[s](op_*(…))` and `sys_run_in[s](self.t, op_*(…))`
    /// (R-Sys): a device op run to completion, tried once, or run as an entry of the handler's
    /// table `t`, on the calling strand. It completes or gives up before the call returns, so it
    /// parks no continuation and lends nothing past it.
    fn check_sys(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        name: Builtin,
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let tries = name == Builtin::SysTry;
        let run_in = name == Builtin::SysRunIn;
        let Some(mut eff) = self.root_cap(ctx, flow, name, caps, span) else {
            // `sys_try`'s and `sys_run_in`'s answer is an `Option` whatever its op, so its match
            // reports nothing more.
            let ty = if tries || run_in {
                option_of(Ty::Error)
            } else {
                Ty::Error
            };
            return ExprInfo::of(ty);
        };
        let mut table = None;
        if run_in {
            // The table a cancel request reaches the call through: the handler's own, as the
            // table built-ins take it (R-Sys clause 7).
            let t = &args[0];
            if self_field(t).is_some() && ctx.resume_site && ctx.clause.is_some() {
                let (st, e, _) = self.place_ty(ctx, flow, t);
                eff.join(e);
                table = ctx.held_place(flow, t);
                if !matches!(st, Ty::Slots(..) | Ty::Error) {
                    let msg = format!("`sys_run_in` needs a `Slots` table, found `{st}`");
                    self.err(Rule::Type, t.span, msg);
                }
            } else {
                self.err(
                    Rule::Sys,
                    t.span,
                    "`sys_run_in` takes a continuation table of this code's handler state, `self.f`, in its clauses and `finally` (outside closures): a cancel request reaches the call through it",
                );
            }
        }
        let op_arg = &args[usize::from(run_in)];
        let place = if run_in { "last" } else { "only" };
        let msg = format!("`{name}` takes a device op `op_*(…)` as its {place} operand");
        let Some((op, oargs)) = self.device_operand(op_arg, Rule::Sys, &msg) else {
            return ExprInfo::of(Ty::Error);
        };
        if tries && !op.tries() {
            // Reported, and checked on as the call it would be, so its operands are used.
            let msg = format!(
                "`sys_try` takes a socket op that can answer \"would block\" (`op_recv`, `op_send`, `op_accept`), not `{}`",
                op.name()
            );
            self.err(Rule::Sys, op_arg.span, msg);
        }
        if run_in && !op.waits() {
            let msg = format!(
                "`sys_run_in` takes an op whose wait a cancel request can end (`op_accept`, `op_connect`, `op_recv`, `op_send`, `op_poll`, `op_timeout`), not `{}`",
                op.name()
            );
            self.err(Rule::Sys, op_arg.span, msg);
        }
        if !tries && !run_in && !op.runs() {
            let msg = format!(
                "`sys_run` holds no key a `slot_wake` could reach, so `{}` would only time out: it is `slot_submit`'s operand alone",
                op.name()
            );
            self.err(Rule::Sys, op_arg.span, msg);
        }
        let ty = if tries || run_in {
            option_of(op.result())
        } else {
            op.result()
        };
        // The op names its type even when its operands do not fit, so its `match` reports nothing more.
        if !self.device_arity(op, oargs, op_arg.span) {
            return ExprInfo::of(ty);
        }
        // Not handed to the generic writer check: a borrow ends with the call (R-Sys clause 3).
        self.device_args(ctx, flow, op, oargs, &mut eff, op_arg.span);
        self.place_after_operands(ctx, flow, table);
        ExprInfo::new(ty, eff)
    }

    /// The operands `oargs` of device op `op`, made at `span`, whose effects join `eff`, each
    /// checked against its parameter. The device writes through each `&mut Slice u8` buffer, as a
    /// store built-in does (`write_through_operand`, R-Loan clause 15).
    fn device_args(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: DeviceOp,
        oargs: &[Expr],
        eff: &mut Eff,
        span: Span,
    ) -> Vec<ExprInfo> {
        // An unsuffixed literal takes the type its parameter has (R-IntLit clause 2).
        let hint = |_: &mut Self, i: usize, _: &[ExprInfo]| {
            let want = op.params().get(i)?.ty();
            matches!(want, Ty::Fixed(_)).then_some(want)
        };
        let ops = self.check_operands(ctx, flow, (op.name(), oargs), hint, span);
        for (i, ((p, a), x)) in op.params().iter().zip(oargs).zip(&ops.infos).enumerate() {
            let want = p.ty();
            self.expect_ty(&want, &x.ty, a.span);
            if *p == DeviceParam::BufMut {
                let value = (&x.ty, &x.origins);
                self.write_through_operand(ctx, flow, (a, value, i + 1), op.name(), span);
            }
        }
        eff.join(ops.eff);
        ops.infos
    }

    /// The device op `op_*(…)` that operand `e` of `slot_submit` or `sys_run` writes, and its
    /// operands; else `missing` under `rule`.
    fn device_operand<'e>(
        &mut self,
        e: &'e Expr,
        rule: Rule,
        missing: &str,
    ) -> Option<(DeviceOp, &'e [Expr])> {
        let call = match &e.kind {
            ExprKind::Call { targs, caps, .. } => DeviceOp::of_call(e).map(|d| (d, targs, caps)),
            _ => None,
        };
        let Some(((op, oargs), targs, caps)) = call else {
            self.err(rule, e.span, missing);
            return None;
        };
        if !targs.is_empty() || !caps.is_empty() {
            self.err(
                Rule::Arity,
                e.span,
                format!("`{}` takes no capabilities or type arguments", op.name()),
            );
        }
        Some((op, oargs))
    }

    /// Whether device op `op` (written at `at`) is given one operand per parameter. A path op
    /// short of operands is R-Path, whichever it left out: a path names a file only beneath a
    /// directory operand.
    fn device_arity(&mut self, op: DeviceOp, oargs: &[Expr], at: Span) -> bool {
        let n = op.params().len();
        if n != oargs.len() {
            let (rule, msg) = if op.takes_path() && oargs.len() < n {
                let msg = format!(
                    "`{}` takes {n} operands, {} given: the directory `&Fd` its path resolves beneath, then the path; no op names a file by a path alone",
                    op.name(),
                    oargs.len()
                );
                (Rule::Path, msg)
            } else {
                let msg = format!("`{}` takes {n} arguments, {} given", op.name(), oargs.len());
                (Rule::Arity, msg)
            };
            self.err(rule, at, msg);
        }
        n == oargs.len()
    }

    /// The root capability a built-in that drives the device takes, one of `device_roots`'s:
    /// `Reactor` or `Loopback` for the completion path, `Loopback` alone for the built-ins that
    /// make its choices (R-Device clause 1), `Sys` for R-Sys's. Its ops are tail ops: entering
    /// one does not suspend.
    fn root_cap(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        name: Builtin,
        caps: &[CapArg],
        span: Span,
    ) -> Option<Eff> {
        let roots = device_roots(name);
        let wanted = (roots.iter().map(|r| format!("`{}`", r.name())))
            .collect::<Vec<_>>()
            .join(" or ");
        if caps.len() != 1 {
            self.err(
                Rule::Arity,
                span,
                format!("`{name}` takes 1 {wanted} capability, {} given", caps.len()),
            );
            return None;
        }
        let got = self.resolve_caps(ctx, flow, caps)?;
        let c = &got[0];
        if !roots.iter().any(|r| c.sig.effect == r.name()) {
            // `sys_run` reports under R-Sys; the device built-ins under R-Device.
            let rule = if roots == [RootEffect::Sys] {
                Rule::Sys
            } else {
                Rule::Device
            };
            self.err(
                rule,
                caps[0].span,
                format!(
                    "`{name}` takes a {wanted} capability, not `{}`",
                    c.sig.key()
                ),
            );
            return None;
        }
        let _ = self.recheck_caps(ctx, flow, caps, &got);
        let mut eff = Eff::default();
        eff.atoms.insert((c.sig.atom(), c.level));
        enter_cap(
            &mut eff,
            c,
            (op_edges(Kind::Tail, false), false),
            fixed,
            None,
        );
        Some(eff)
    }

    /// `task(f)`: a not-yet-started task, a continuation whose resumption runs `f()` under the
    /// handler's delimiter. `f` is a `held` op parameter of a clause of a `cross` handler (R-Held),
    /// and what it returns is the `with`'s value (R-Clause's answer type). Its frame comes from
    /// the backing allocator of the handler's one `Slots` table (R-FrameAlloc). `task_in(g, f)`
    /// (`group` `g`) is its form for a `held(g)` parameter, whose task counts in the group `g`
    /// borrows (R-Held clause 11; `held_misuses` holds `g` to the clause's own parameter).
    fn check_task(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        group: Option<&Expr>,
        f: &Expr,
        span: Span,
    ) -> ExprInfo {
        let name = match group {
            Some(_) => "task_in(g, f)",
            None => "task(f)",
        };
        let cl = ctx.clause.clone().filter(|c| ctx.resume_site && !c.finally);
        let held_param = match (&cl, &f.kind) {
            (Some(c), ExprKind::Var(x)) => c.held.iter().any(|(h, _)| h == x),
            _ => false,
        };
        let held = held_param && cl.as_ref().is_some_and(|c| c.cross);
        if held_param && !held {
            self.err(
                Rule::Held,
                span,
                format!("`{name}` is written only in a clause of a `cross` handler, and this one is not: only a `cross` handler's perform site checks that the task may run on another thread (add `cross`)"),
            );
        } else if !held {
            self.err(
                Rule::Held,
                span,
                format!("`{name}` takes a `held` op parameter of a clause of a `cross` handler: only its perform site checked that it may outlive the clause and run on another thread"),
            );
        } else if let Some(c) = &cl
            && !one_slots_table(c)
        {
            self.err(
                Rule::FrameAlloc,
                span,
                format!("`{name}` allocates the task's frame from its handler's `Slots` table, so the handler's state has exactly one `Slots` field"),
            );
        }
        let mut eff = Eff::default();
        if let Some(g) = group {
            let gi = self.check_expr(ctx, flow, g);
            let want = Ty::Borrow(Mutability::Shared, Box::new(Ty::Group), None);
            self.expect_ty(&want, &gi.ty, g.span);
            eff.join(gi.eff);
        }
        let i = self.check_expr(ctx, flow, f);
        // `task(f)` takes the parameter: a second one would start the literal's moved
        // captures twice (R-Held clause 1).
        if let ExprKind::Var(x) = &f.kind
            && let Some(&Binding::Local(id)) = ctx.lookup(x)
            && ctx.locals[id].held_param
        {
            flow.set(id, false);
        }
        match (&i.ty, &cl) {
            (Ty::Fn(fty), Some(c)) if fty.params.is_empty() => {
                self.expect_ty(&c.with_ty, &fty.ret, f.span);
            }
            (Ty::Error, _) | (_, None) => {}
            (t, _) => self.err(
                Rule::Type,
                f.span,
                format!("`task` runs a `fn() -> R`, found `{t}`"),
            ),
        }
        // The task's frame chunk comes through the table's backing.
        eff.join(i.eff);
        if let Some(c) = &cl
            && let Some(t) = (c.fields.iter()).find(|p| matches!(p.ty, Ty::Slots(..)))
        {
            let backs = ctx.self_backs_of(Some(&t.name), false);
            let origins = ctx.self_deps.into_iter().chain(backs).collect();
            eff.join(self.table_backing(ctx, flow, &origins, (Role::Alloc, &t.ty), span));
        }
        ExprInfo::new(Ty::Cont(Box::new(Ty::Unit), Kind::Once), eff).with_owner(Owner::Own)
    }

    /// The backing of its handler's `Slots` table that a slot built-in or `task(f)` runs, the
    /// table's value holding `origins` (R-FrameAlloc clause 1): `slot_new` growing the slot
    /// array and `task(f)` taking a frame chunk (`role` `Alloc`), `slot_drop` releasing them
    /// (`Free`). The table is a field of the handler's state, so its backing is the stand-in
    /// the constructor argument brought (`Ctx::self_backs`), charged as an owner's out of view
    /// is (R-Owner clause 7, `owner_charge`) and carried to an enclosing `within` (R-BoundSupply
    /// clause 8). Its row and its entry are the `with`'s, which holds the table's backing in
    /// the instance's clause row and enters it (`state_carried`), so no loan or migration is
    /// checked here.
    fn table_backing(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        (role, ty): (Role, &Ty),
        span: Span,
    ) -> Eff {
        let carried = self.carried(ctx, flow, origins);
        let mut backs: BTreeSet<usize> = carried.known.iter().map(|b| b.uid).collect();
        if carried.unseen.is_some() {
            backs.insert(self.stand_in(ctx, flow.reach(origins), false));
        }
        let charge = self.owner_charge(&carried, (role, Some(ty)));
        let mut e = Eff {
            backs: backs.into_iter().collect(),
            atoms: charge.map(|a| (a, OUTER)).into_iter().collect(),
            ..Eff::default()
        };
        e.mark_sites(span, ExprId::default());
        e
    }

    /// `par[th] i in 0..n { b }` (R-Par): the width `n` is evaluated once, here, and `b` runs on
    /// that many threads at once, each a cross-thread child of this clause or `finally`
    /// (R-Spawn): what it names from outside is shared, so portable and never written or moved;
    /// no S edge leaves it, since a thread is not a task.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_par(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (cap, cap_span): (&str, Span),
        var: &str,
        n: &Expr,
        body: &Block,
        span: Span,
    ) -> ExprInfo {
        let denied = match &ctx.clause {
            Some(c) if ctx.resume_site => c.par_denied.to_vec(),
            _ => vec![(Reason::bare("`par` is written only directly in a clause or `finally` of a handler, outside closures: starting threads is a handler's authority".into()), fixed())],
        };
        for (why, fact) in denied {
            self.err_blamed(Rule::Par, span, why.msg, why.notes, vec![fact]);
        }
        // The width, evaluated before any branch starts, into a local no code names: the
        // branch index's type and its bound (clause 3).
        let ni = self.check_expr(ctx, flow, n);
        let ty = match &ni.ty {
            Ty::Int | Ty::Fixed(_) | Ty::Error => ni.ty.clone(),
            // No branch runs, so the index is of any integer type.
            Ty::Never => Ty::Int,
            t => {
                let msg = format!("a `par` width is an integer, found `{t}`");
                self.err(Rule::Type, n.span, msg);
                Ty::Error
            }
        };
        let mut eff = ni.eff;
        let width = self.affine_of(ctx, flow, n);
        if width.is_some_and(|w| w.term.is_none() && w.offset < 1) {
            self.err(Rule::Par, n.span, "a `par` runs at least one branch");
        }
        ctx.scopes.push(Scope::default());
        let width_id = self.declare(ctx, flow, "<par n>", ty.clone(), None, n.span);
        ctx.bind_fact(flow, width_id, width);
        // Branches run at once: a local one writes may change under another's facts.
        self.unsettle_writes(ctx, flow, free_writes([var], body));
        // `cap` resolves lexically, as everywhere, and must be a capability of the Δ_inst.
        let th = match ctx.lookup(cap) {
            Some(Binding::Cap(c)) => Some((**c).clone()),
            _ => None,
        }
        .filter(|c| c.sig.effect == RootEffect::Threads.name() && Some(c.uid) != ctx.own_cap)
        .filter(|c| {
            (ctx.scopes.first().into_iter().flatten())
                .any(|(_, b)| matches!(b, Binding::Cap(d) if d.uid == c.uid))
        });
        // R-GroundCharge: starting the branches' threads, whatever handler serves `cap`.
        self.ground_sites.insert(span);
        for g in prelude::PAR_GROUND.iter() {
            eff.atoms.insert((Atom::Ground(g), OUTER));
        }
        match &th {
            Some(c) => {
                self.cap_use(ctx, flow, c, cap, cap_span);
                eff.atoms.insert((c.sig.atom(), c.level));
                eff.caps.insert(c.uid);
            }
            None => self.err(
                Rule::Par,
                cap_span,
                format!("`{cap}` is not a `Threads` capability the handler was given: starting threads is the root's authority"),
            ),
        }
        let mark = ctx.locals.len();
        // A branch that runs the `spawn` clause's argument runs it beside the other branches,
        // and its perform site checked a child that runs once (R-Spawn clause 19); a branch
        // that takes a `held` parameter makes its task once per branch (R-Held clause 1).
        let one_branch = (flow.facts).entails(
            factstate::Affine::local(width_id),
            factstate::Affine::constant(1),
            0,
        );
        // What the branches name from outside is shared by all of them, on other threads: the
        // index is each branch's own.
        let mut shared: Vec<&str> = free_names([var], body).into_iter().collect();
        shared.sort_unstable();
        for x in shared {
            match ctx.lookup(x).cloned() {
                Some(Binding::Local(id)) => {
                    let l = &ctx.locals[id];
                    // A parameter's referent among what it borrows is held on other threads:
                    // the caller checks it (R-Migrate clause 6).
                    let dep = self.value_moves(ctx, flow, flow.origins(id), &fixed());
                    if !self.shallow_portable(ctx, id) {
                        let msg = format!(
                            "the branches of `par` share `{x}: {}`, which is not portable",
                            l.ty()
                        );
                        self.err(Rule::Par, span, msg);
                    } else if let Some(d) = dep {
                        let msg = format!(
                            "the branches of `par` share `{x}`, which borrows {}",
                            ctx.non_portable_storage(d)
                        );
                        self.err(Rule::Par, span, msg);
                    }
                    if l.held_param && !one_branch {
                        // The advice names the clause's `Slots` field, which `task(f)` needs
                        // (R-FrameAlloc clause 2): a task made before the `par` and handed on
                        // in the branches would be consumed by each (R-Par clause 5).
                        let table = (ctx.clause.iter())
                            .flat_map(|c| c.fields.iter())
                            .find(|p| matches!(p.ty, Ty::Slots(..)));
                        let group = (ctx.clause.iter())
                            .flat_map(|c| c.held.iter())
                            .find_map(|(h, g)| g.as_deref().filter(|_| h == x));
                        let take = match group {
                            Some(g) => format!("task_in({g}, {x})"),
                            None => format!("task({x})"),
                        };
                        let hand = table.map_or(String::new(), |t| {
                            format!(" (`slot_push_ready(self.{}, {take});`)", t.name)
                        });
                        let msg = format!(
                            "the branches of `par` may each take `{x}` with `{take}`, which makes a task once per branch, on several threads, of an argument its perform site checked as a task that runs once: make the task and hand it on once, before the `par`{hand}, or perform the op once per task at the perform site"
                        );
                        self.err(Rule::Held, span, msg);
                    }
                }
                Some(Binding::Cap(c)) if x != cap => {
                    if let Some((why, fact)) = self.token_moves(ctx, flow, &c, &fixed()) {
                        let msg = format!("the branches of `par` share `{x}`, {why}");
                        self.err_blamed(Rule::Par, span, msg, Vec::new(), vec![fact]);
                    }
                }
                // What the fields borrow is the caller's to check, like a parameter's referent.
                None if x == "self" => {
                    if let Some(d) = ctx.self_deps {
                        ctx.mark_migrated(flow.reach(&BTreeSet::from([d])), &fixed());
                    }
                }
                _ => {}
            }
        }
        // A branch may resume a continuation another thread captured: only a `strict`
        // handler's suspensions keep their state portable (R-Migrate).
        let resumes = any_expr(body, |e| {
            matches!(e.kind, ExprKind::Resume(..) | ExprKind::Cancel(_))
        });
        if resumes && ctx.clause.as_ref().is_some_and(|c| !c.strict) {
            self.err(
                Rule::Par,
                span,
                "a `par` branch resumes continuations that another thread may have captured, and only a `strict` handler's suspensions keep their state portable",
            );
        }
        let width_term = factstate::Affine::local(width_id);
        let one = factstate::Affine::constant(1);
        // A width the facts do not place at least 1 may run no branch: the path past the `par`
        // joins the one that skips them.
        let skipped = (!flow.facts.entails(one, width_term, 0)).then(|| flow.clone());
        let mut named = super::gates::Gates::new();
        for x in walk::free_names([], body) {
            let Some(&Binding::Local(id)) = ctx.lookup(x) else {
                continue;
            };
            for (n, by) in self.gates(ctx, flow, &BTreeSet::from([id])) {
                named.entry(n).or_default().extend(by);
            }
        }
        let branch = Par::Branch {
            first: mark,
            body: ctx.body_scope,
            named: Rc::new(named),
        };
        let outer = ctx.beside.par.replace(branch);
        ctx.scopes.push(Scope::default());
        // The branch index, of the width's type, with `0 <= i < n` as facts.
        let id = self.declare(ctx, flow, var, ty, None, span);
        ctx.bind_fact(flow, id, None);
        let i = factstate::Affine::local(id);
        flow.facts
            .assume(factstate::Atom::Le(factstate::Affine::constant(0), i));
        flow.facts.assume(factstate::Atom::Lt(i, width_term));
        let mut b = self.check_block(ctx, flow, body);
        let end = (Point::End(body.id), body.end);
        // The index's scope ends with the branch: what outlives it may not hold a borrow of it
        // (R-Escape clause 10; decision 3666).
        let nodes = BTreeSet::from([id]);
        let ends = ScopeEnd {
            nodes: &nodes,
            what: "this `par` branch",
            end: body.end,
        };
        let holders: Vec<usize> = ctx.in_scope().filter(|&h| h != id).collect();
        let _ = self.scope_end_escape(ctx, flow, &ends, None, holders);
        b.eff.join(self.end_scope(ctx, flow, end));
        // The body that one branch resumes runs beside the others: what those read through the
        // state, or by the clauses of the capabilities they enter, it may not write (R-Spawn
        // clause 21). A table's frames are its own.
        let lends = |f: &Param| {
            let mut named = BTreeSet::new();
            self.storage_regions(&f.ty, &mut named);
            !matches!(f.ty, Ty::Slots(..)) && (!named.is_empty() || self.concrete_borrow(&f.ty))
        };
        let read = walk::self_fields_named(body);
        let reads = (ctx.clause.iter().flat_map(|c| c.fields.iter()))
            .any(|f| read.contains(&f.name) && lends(f));
        let enters = |e: &Expr| match &e.kind {
            ExprKind::Perform { .. } => true,
            ExprKind::Call { caps, .. } => !caps.is_empty(),
            _ => false,
        };
        if resumes && (reads || any_expr(body, enters)) {
            ctx.mark_branched(span);
        }
        ctx.beside.par = outer;
        if let Some(skipped) = skipped {
            let ran = flow.clone();
            *flow = self.merge(ctx, skipped, ran, span);
        }
        b.eff.join(self.end_scope(ctx, flow, end));
        self.expect_ty(&Ty::Unit, &b.ty, body.span);
        // Nor may an edge of a callback a branch runs, which only its supplier sees (R-Envelope
        // clause 1).
        ctx.restrict_callbacks(&b.eff.calls, Edges::default());
        // A thread is not a task: no suspension through a capability bound outside may leave it.
        let level = ctx.level;
        if let Some(&l) = b.eff.susp.iter().find(|&&l| l < level) {
            let at = b.eff.level_site(l).unwrap_or(span);
            let why = b.eff.susp_why(|l| l < level);
            self.err_blamed(
                Rule::Par,
                at,
                "a `par` branch may suspend through a capability bound outside it: a thread is not a task, and nothing outside it can be suspended with it",
                Vec::new(),
                vec![why],
            );
        }
        // A thread is not a task either: an abort leaving it would find no frame of its
        // handler's on the branch's stack, and the run would halt (clause 9). One beside an S
        // edge to the same handler (a `once` op's cancellation) was reported above.
        let alone = |l: Level| l < level && !b.eff.susp.contains(&l);
        if let Some(&l) = b.eff.aborts.iter().find(|&&l| alone(l)) {
            let at = b.eff.abort_site_at(l).unwrap_or(span);
            let why = b.eff.aborts_why(alone);
            self.err_blamed(
                Rule::Par,
                at,
                "a `par` branch may abort through a capability bound outside it: a branch is a thread, whose stack holds no frame of that handler, so the abort would halt the process; handle it inside the branch",
                Vec::new(),
                vec![why],
            );
        }
        eff.join(b.eff);
        ExprInfo::new(Ty::Unit, eff)
    }

    /// Resolves the `Panic` capability of a trapping built-in (`add[p]`, `unwrap[p]`, `gen_get[p]`, …).
    pub(super) fn check_panic_cap(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        s: &BuiltinSite,
        rule: Rule,
    ) -> Option<CapInfo> {
        let name = s.name;
        let [cap] = s.caps else {
            let free = "use `+%`/`-%`/`*%`, `saturating_*`, `checked_*`, `match` on `Option`, or `gen_live(p, g)` for a panic-free form";
            let msg = format!(
                "`{name}` may panic and must name a `Panic` capability (`{name}[p](…)`); {free}"
            );
            let surface = format!(
                "`{name}` may panic, so it needs a `Panic` capability: add `Panic` to the row; or {free}"
            );
            self.err_surface(rule, s.span, msg, Some(surface));
            return None;
        };
        let got = self.resolve_caps(ctx, flow, std::slice::from_ref(cap))?;
        let c = got.into_iter().next().expect("one cap");
        if c.sig.effect != RootEffect::Panic.name() {
            self.err(
                Rule::Cap,
                cap.span,
                format!(
                    "`{name}` takes a `Panic` capability, given `{}`",
                    c.sig.key()
                ),
            );
            return None;
        }
        Some(c)
    }

    /// Charges a `Panic` capability's effect after evaluating the built-in's operands; the value
    /// the site owns (`site_owns`) is its operand.
    pub(super) fn finish_panic_site(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
        p: Option<CapInfo>,
        handed: &[BTreeSet<usize>],
        eff: &mut Eff,
    ) {
        let Some(c) = p else { return };
        self.recheck_caps(ctx, flow, s.caps, std::slice::from_ref(&c));
        let mut here = self.op_eff(ctx, &c, "panic");
        let owned = self.site_owns.take();
        let o = owned.as_ref().map(|(v, held)| (v, held.as_str()));
        let what = format!("`{}`", s.name);
        self.owning_point(ctx, flow, &mut here, (o, handed), s.span, &what);
        self.site_owns = owned;
        eff.join(here);
    }

    /// A word or vector built-in (`WordOp`, `SimdOp`): its type argument well-formed, a panic
    /// site where it names a `Panic` capability (else a proved form), its operands checked by
    /// `check_operands` against `hint` (given the type argument and the operands before), then
    /// `result` from the type argument and the operand types.
    pub(super) fn check_value_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
        hint: impl Fn(usize, Option<&Ty>, &[ExprInfo]) -> Option<Ty>,
        result: impl FnOnce(&mut Self, &mut Ctx, &mut Flow, Option<(Ty, Span)>, &[Ty]) -> Ty,
    ) -> ExprInfo {
        let target = s.targs.first().map(|(t, at)| {
            self.check_ty_wf_in(t, Some(ctx), *at);
            (t.clone(), *at)
        });
        let p = if s.caps.is_empty() || s.name.spec().caps != CapArity::Panic {
            None
        } else {
            self.check_panic_cap(ctx, flow, s, Rule::PanicSite)
        };
        let held: Vec<usize> = p.iter().filter_map(|c| c.node).collect();
        let t = target.as_ref().map(|(t, _)| t);
        let at = |_: &mut Self, i: usize, done: &[ExprInfo]| hint(i, t, done);
        let ops = self.check_operands(ctx, flow, (s.name, s.args), at, s.span);
        let mut eff = ops.eff;
        let (mut tys, mut origins) = (Vec::new(), Vec::new());
        for ((x, e), a) in ops.infos.into_iter().zip(ops.exps).zip(s.args) {
            if let Some(e) = e {
                self.expect_ty(&e, &x.ty, a.span);
            }
            tys.push(x.ty);
            origins.push(x.origins);
        }
        // R-Loan: a store writes through its `&mut` view as `*v = …` does.
        let stores = match s.name {
            Builtin::Word(op) => op.stores(),
            Builtin::Simd(op) => op == SimdOp::Store,
            _ => false,
        };
        if stores
            && let (Some(a), Some(t), Some(o)) = (s.args.first(), tys.first(), origins.first())
        {
            self.write_through_operand(ctx, flow, (a, (t, o), 1), s.name, s.span);
        }
        self.finish_panic_site(ctx, flow, s, p, &origins, &mut eff);
        let ret = result(self, ctx, flow, target, &tys);
        self.forget_ran(ctx, flow, &held);
        ExprInfo::new(ret, eff)
    }

    /// A built-in typed by its signature (`Spec::sig`): each operand checked by `check_operands`
    /// against the type the signature gives it; `T` is the type of the first `T` operand that
    /// returns, which must be of the signature's class and which the later ones take; the result
    /// is `!` where none does. The writes of the capability node `held` run once the operands
    /// have (`check_panic_arith`).
    pub(super) fn check_by_sig(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
        held: Option<usize>,
    ) -> ExprInfo {
        self.check_by_sig_amount(ctx, flow, s, held).0
    }

    /// `check_by_sig`, and the type of its shift amount operand, if it has one: a scalar
    /// shift's amount is `T`'s type or any unsigned fixed-width type, as in Rust (W-Type,
    /// decision 9422); a vector's is its lane type, or on `Amount` the vector's own.
    pub(super) fn check_by_sig_amount(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
        held: Option<usize>,
    ) -> (ExprInfo, Option<Ty>) {
        let &BuiltinSite {
            name,
            args,
            span,
            expected,
            ..
        } = s;
        let sig = name.spec().sig.expect("a built-in typed by its signature");
        let exp = match (sig.ret, expected) {
            (SigTy::T, e) => e,
            (SigTy::OptionT, Some(Ty::Named(_, _, ts))) => ts.first(),
            _ => None,
        };
        let exp = exp.filter(|t| sig.admits(t));
        let hint = |_: &mut Self, i: usize, done: &[ExprInfo]| match sig.params[i] {
            SigTy::Bool => Some(Ty::Bool),
            p => {
                let mut ts = sig.params.iter().zip(done).filter(|(p, _)| **p == SigTy::T);
                match ts.find(|(_, t)| t.ty != Ty::Never) {
                    Some((_, t)) if sig.admits(&t.ty) && p.amount() => Some(lane_ty(&t.ty)),
                    Some((_, t)) if sig.admits(&t.ty) => Some(t.ty.clone()),
                    _ => exp.cloned(),
                }
            }
        };
        let ops = self.check_operands(ctx, flow, (name, args), hint, span);
        if let Some(h) = held {
            self.run_writes(ctx, flow, h, Some((&[], None)), span);
        }
        let mut t: Option<Ty> = None;
        let mut amount = None;
        for ((p, x), a) in sig.params.iter().zip(&ops.infos).zip(args) {
            match (p, &t) {
                (SigTy::Bool, _) => self.expect_ty(&Ty::Bool, &x.ty, a.span),
                // One amount for every lane, or on `Amount` one per lane (R-OverflowFact).
                (p, Some(t)) if p.amount() => {
                    let per_lane = *p == SigTy::Amount && matches!(x.ty, Ty::Simd(..));
                    let want = if per_lane { t.clone() } else { lane_ty(t) };
                    let unsigned = matches!(x.ty, Ty::Fixed(it) if !it.signed());
                    if !(unsigned && matches!(t, Ty::Fixed(_) | Ty::Int)) {
                        self.expect_ty(&want, &x.ty, a.span);
                    }
                    amount = Some(x.ty.clone());
                }
                (_, Some(t)) => self.expect_ty(t, &x.ty, a.span),
                (_, None) if x.ty == Ty::Never => {}
                (p, None) if p.amount() && sig.admits(&x.ty) => amount = Some(x.ty.clone()),
                (_, None) if sig.admits(&x.ty) => t = Some(x.ty.clone()),
                (_, None) => {
                    if !has_error(&x.ty) {
                        let msg = format!("`{name}` requires {}, found `{}`", sig.wants(), x.ty);
                        self.err(Rule::Type, a.span, msg);
                    }
                    return (ExprInfo::new(Ty::Error, ops.eff), None);
                }
            }
        }
        let Some(t) = t else {
            return (ExprInfo::new(Ty::Never, ops.eff), amount);
        };
        let ty = match (sig.ret, t) {
            (SigTy::OptionT, t) => option_of(t),
            (SigTy::Bool, Ty::Simd(n, lane)) => Ty::Mask(n, lane),
            (SigTy::Bool, _) => Ty::Bool,
            (SigTy::Bits, Ty::Float(ft)) => Ty::Fixed(ft.bits_ty()),
            (_, t) => t,
        };
        (ExprInfo::new(ty, ops.eff), amount)
    }

    /// A `[p]` arithmetic site: a panic site, at which whether the facts entail the proved
    /// form's judgement is recorded for native lowering (`note_arith_entailed`).
    fn check_panic_arith(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let p = self.check_panic_cap(ctx, flow, s, Rule::PanicSite);
        let node = p.as_ref().and_then(|c| c.node);
        let (mut info, amount) = self.check_by_sig_amount(ctx, flow, s, node);
        self.note_arith_entailed(ctx, flow, s, (&info.ty, amount.as_ref()));
        self.finish_panic_site(ctx, flow, s, p, &[], &mut info.eff);
        info
    }

    /// `replace(p, v)`: stores `v` into the place `p` points to and returns what it held. The
    /// type of `p` is read off the place alone, so `v` is checked against it as an argument
    /// of `fn replace<T>(p: &mut T, v: T) -> T`.
    fn check_replace(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let Some(t) = self.written_pointee(ctx, &args[0]) else {
            let msg = "`replace` takes `&mut place` or an `&mut` local as its first argument: of a call's `&mut` result, `&mut *f(…)`";
            self.err(Rule::Type, args[0].span, msg);
            return ExprInfo::of(Ty::Error);
        };
        let pts = [
            Ty::Borrow(Mutability::Mut, Box::new(t.clone()), None),
            t.clone(),
        ];
        let what = "`replace`";
        self.takes_fixed(what, &t, span);
        let a = self.check_args(ctx, flow, &pts, ArgTypes::Checked, args, span, what, &[]);
        self.forget_handed(ctx, flow, (&args[0], &pts[0]), &Footprint::All);
        // It returns what `p` pointed to: what the arguments reach here (R-Escape clause 1), but
        // not the borrow of that storage `p` itself is, nor a local it lies in, which held it.
        let mut origins = match self.borrows_concretely(&t) {
            true => ctx.reach_atoms(flow, &a.all_origins()),
            false => {
                let mut held = self.past_borrow(ctx, flow, &flow.reach(&a.origins[0]));
                held.extend(a.origins.iter().skip(1).flatten().copied());
                ctx.reach_atoms(flow, &held)
            }
        };
        for l in ctx.own_loans(flow, &a.origins[0]) {
            origins.remove(&l);
            let loan = &ctx.nodes.loans[&l];
            for x in loan.base.difference(&loan.behind) {
                if matches!(ctx.locals[*x].kind, LocalKind::Var(_)) {
                    origins.remove(x);
                }
            }
        }
        ExprInfo::new(t, a.eff).with_origins(origins)
    }

    /// R-NoMove: the built-in `what` takes a value of type `t` out of its place.
    pub(super) fn takes_fixed(&mut self, what: &str, t: &Ty, span: Span) {
        if self.is_fix(t) {
            let msg = format!(
                "{what} takes a value out of its place, and `{t}` is `fix`; it cannot be moved after construction"
            );
            self.err(Rule::NoMove, span, msg);
        }
    }

    /// What `replace`'s first operand, or either of `swap`'s, points to: the type of the place
    /// `p` of `&mut p`, or `T` of an `&mut T` local (a place of its own); `None` for any other
    /// operand, which W-Type refuses.
    fn written_pointee(&self, ctx: &Ctx, arg: &Expr) -> Option<Ty> {
        match &arg.kind {
            ExprKind::Borrow(Mutability::Mut, place) => {
                self.pure_place(ctx, place).map(|p| p.ty.into_owned())
            }
            _ => match self.pure_place(ctx, arg).as_ref().map(|p| &*p.ty) {
                Some(Ty::Borrow(Mutability::Mut, t, _)) => Some((**t).clone()),
                _ => None,
            },
        }
    }

    /// `swap(a, b)`: two `replace`s at once, `*b`'s value stored through `a` and `*a`'s through
    /// `b`. Each operand is what `replace`'s first is, an `&mut place` or an `&mut` local, and
    /// `T`, what the first points to, is sized: a `Slice` has no value to move (W-Type, as
    /// R-UnsafeScope clause 7 keeps one behind a borrow). The second is checked against
    /// `&mut T`. Both are a built-in's write operands (`mark_builtin`), so each is judged as
    /// `replace`'s place is (W-Type clauses 19-21, R-SharedState clause 8), and the handing
    /// check keeps them apart (R-Loan). Each place forgets what its facts said.
    fn check_swap(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let mut t = None;
        for arg in args {
            let Some(p) = self.written_pointee(ctx, arg) else {
                let msg = "`swap` takes `&mut place` or an `&mut` local as each argument";
                self.err(Rule::Type, arg.span, msg);
                return ExprInfo::of(Ty::Error);
            };
            t.get_or_insert(p);
        }
        let t = t.expect("`swap` has two operands (W-Arity)");
        if let Ty::Slice(_) = t {
            let msg = format!(
                "`swap` exchanges two values of a sized type, and `{t}` is unsized: swap the views themselves (`swap(&mut a, &mut b)` of two `&mut` locals), or their elements one by one"
            );
            self.err(Rule::Type, span, msg);
            return ExprInfo::of(Ty::Error);
        }
        self.takes_fixed("`swap`", &t, span);
        let pt = Ty::Borrow(Mutability::Mut, Box::new(t), None);
        let pts = [pt.clone(), pt];
        let reported = self.diags.len();
        let none = BTreeMap::from([(0, BTreeSet::new()), (1, BTreeSet::new())]);
        let seed = super::calls::Seed {
            lockless: true,
            stored: Some(&none),
            ..super::calls::Seed::NONE
        };
        let (pts_only, types) = ((&pts[..], &[][..], &[][..]), (ArgTypes::Checked, seed));
        let mut a = self.check_args_footed(ctx, flow, pts_only, types, args, span, "`swap`", &[]);
        // Two parts of one value exchanged, it holds what it held (R-Loan clause 33).
        a.gains = match self.parts_handed(ctx, flow, (args, 0, 1)) {
            true => none,
            false => BTreeMap::from([(0, BTreeSet::from([1])), (1, BTreeSet::from([0]))]),
        };
        self.cross_args(ctx, flow, &a, &[], span);
        // Two `&mut` locals, as two element borrows of one buffer lower to: where R-Loan finds
        // them one place, its in-place exchange needs only the buffer's one borrow.
        if args.iter().all(|a| matches!(a.kind, ExprKind::Var(_))) {
            for d in self.diags.iter_mut().skip(reported) {
                if d.rule == Rule::Loan {
                    d.notes.push(Note {
                        span,
                        msg: "`swap` exchanges two distinct places; two elements of one buffer, slice or array are exchanged in place by `v.swap(i, j)` (`std::slice`), which borrows it once".to_string(),
                        surface: None,
                    });
                }
            }
        }
        for (arg, ty) in args.iter().zip(&pts) {
            self.forget_handed(ctx, flow, (arg, ty), &Footprint::All);
        }
        ExprInfo::new(Ty::Unit, a.eff)
    }

    /// `unbox[caps](b)` (docs/research/unbox.md): the payload of the owned box `b`, moved out.
    /// `b` is an operand like any other, so a borrow, a field or a moved box is W-Move's and a
    /// loan into the payload ends as at any move (R-Loan). The box's block is then released as
    /// `destroy[caps]` of a box whose payload has no glue (R-DropRow, R-Owner), the payload held
    /// meanwhile (R-Migrate, R-Edge); the payload depends on what the box did.
    fn check_unbox(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: &[CapArg],
        arg: &Expr,
        span: Span,
    ) -> ExprInfo {
        let one = std::slice::from_ref(arg);
        let ops = self.check_operands(ctx, flow, (Builtin::Unbox, one), |_, _, _| None, span);
        let mut eff = ops.eff;
        let info = (ops.infos.into_iter().next()).expect("`unbox` has one operand");
        let (r, t) = match &info.ty {
            Ty::Boxed(r, t) => (r.clone(), Ty::clone(t)),
            Ty::Never => return ExprInfo::new(Ty::Never, eff),
            Ty::Error => return ExprInfo::new(Ty::Error, eff),
            other => {
                let why = match other {
                    Ty::Dyn(..) => ": a `dyn` box's payload is a closure with no type of its own",
                    _ => "",
                };
                let msg = format!("`unbox` takes an owned `Box[r] T`, found `{other}`{why}");
                self.err(Rule::Type, arg.span, msg);
                return ExprInfo::new(Ty::Error, eff);
            }
        };
        self.takes_fixed("`unbox`", &t, span);
        let mut payload = ExprInfo::new(t, Eff::default()).with_origins(info.origins);
        payload.owner = info.owner;
        payload.value_gets = info.value_gets;
        let mark = ctx.hold(
            flow,
            &payload,
            || "the payload `unbox` moves out".into(),
            arg.span,
        );
        let caps = (!caps.is_empty()).then_some(caps);
        let what = format!("`unbox` releasing the block of a `{}`", info.ty);
        let block = (&Ty::Boxed(r, Box::new(Ty::Unit)), BTreeSet::new());
        let named = ("the box", Some(what.as_str()));
        let freed = self.check_release(ctx, flow, caps, block, named, span);
        eff.join(freed.eff);
        if ctx.pending.len() > mark {
            payload.origins = ctx.held_origins(flow, mark);
        }
        ctx.release(flow, mark);
        payload.eff = eff;
        payload
    }

    fn check_panic_unwrap(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let &BuiltinSite {
            name,
            targs,
            args,
            span,
            ..
        } = s;
        let p = self.check_panic_cap(ctx, flow, s, Rule::PanicSite);
        let opt_decl = self.idx.enum_decl("Option").expect("prelude Option");
        let what = format!("`{name}`");
        let checked = self.check_type_args(ctx, &what, &opt_decl.tparams, targs, None, span);
        let t = checked.and_then(|mut v| v.pop()).unwrap_or(Ty::Error);
        let opt_ty = option_of(t.clone());
        let mut pts = vec![opt_ty];
        if name == Builtin::Expect {
            pts.push(Ty::Str);
        }
        let held: Vec<usize> = p.iter().filter_map(|c| c.node).collect();
        let mut a = self.check_args(ctx, flow, &pts, ArgTypes::Checked, args, span, &what, &held);
        self.forget_ran(ctx, flow, &held);
        let mut eff = std::mem::take(&mut a.eff);
        let origins = a.all_origins();
        let owner = a.owners.first().copied().unwrap_or(Owner::Foreign);
        self.finish_panic_site(ctx, flow, s, p, &a.origins, &mut eff);
        ExprInfo::new(t, eff)
            .with_origins(origins)
            .with_owner(owner)
    }

    /// R-PanicSite: `panic_bounds[p](i, len)`, two `usize` operands, and `panic_detail[p](m,
    /// detail)`, a `Str` and a `&Slice u8` view; neither returns.
    fn check_panic_never(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        s: &BuiltinSite,
        pts: &[Ty],
    ) -> ExprInfo {
        let p = self.check_panic_cap(ctx, flow, s, Rule::PanicSite);
        let what = format!("`{}`", s.name);
        let held: Vec<usize> = p.iter().filter_map(|c| c.node).collect();
        let mut a = self.check_args(
            ctx,
            flow,
            pts,
            ArgTypes::Checked,
            s.args,
            s.span,
            &what,
            &held,
        );
        self.forget_ran(ctx, flow, &held);
        let mut eff = std::mem::take(&mut a.eff);
        self.finish_panic_site(ctx, flow, s, p, &a.origins, &mut eff);
        ExprInfo::new(Ty::Never, eff)
    }

    /// R-Convert: `from<S, D>(x)`, `try_from<S, D>(x)`, `wrap<S, D>(x)`, `sat<S, D>(x)` and
    /// `nearest<S, D>(x)` between integer and float types, and `from` and `try_from` between
    /// integer types and `char` (systems.md §1.2, §1.7, R-Char).
    fn check_convert(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: ConvertOp,
        targs: &[(Ty, Span)],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let name = op.name();
        for (t, s) in targs {
            self.check_ty_wf_in(t, Some(ctx), *s);
        }
        let [(src_ty, src_span), (dst_ty, dst_span)] = targs else {
            let ia = self.check_expr(ctx, flow, &args[0]);
            return ExprInfo::new(Ty::Error, ia.eff);
        };
        // `Int` converts as the 64-bit signed type it is (decision 411), so its range and
        // losslessness are `i64`'s. Between two `Simd` types of one lane count the conversion
        // is the lanes' (systems.md §18.2).
        let mut num_arg = |t: &Ty, s: Span| match t {
            Ty::Int => Some(Num::Int(IntTy::I64)),
            Ty::Fixed(it) => Some(Num::Int(*it)),
            Ty::Float(ft) => Some(Num::Float(*ft)),
            Ty::Char => Some(Num::Char),
            Ty::Simd(_, Lane::Int(it)) => Some(Num::Int(*it)),
            Ty::Simd(_, Lane::Float(ft)) => Some(Num::Float(*ft)),
            _ => {
                self.err(
                    Rule::Type,
                    s,
                    format!(
                        "`{name}` converts between integer, float and `char` types, found `{t}`"
                    ),
                );
                None
            }
        };
        let mut src = num_arg(src_ty, *src_span);
        let mut dst = num_arg(dst_ty, *dst_span);
        let lanes = |t: &Ty| match t {
            Ty::Simd(n, _) => Some(n.value()),
            _ => None,
        };
        if src.is_some() && dst.is_some() && lanes(src_ty) != lanes(dst_ty) {
            let msg = format!(
                "`{name}<{src_ty}, {dst_ty}>`: a vector converts lane by lane to a vector of as many lanes"
            );
            self.err(Rule::Type, span, msg);
            (src, dst) = (None, None);
        }
        let exp_arg = src.map(|_| src_ty.clone());
        let ia = self.check_expr_expected(ctx, flow, &args[0], exp_arg.as_ref());
        if let Some(exp) = &exp_arg {
            self.expect_ty(exp, &ia.ty, args[0].span);
        }
        let (Some(s), Some(d)) = (src, dst) else {
            return ExprInfo::new(Ty::Error, ia.eff);
        };
        let pair = format!("{name}<{src_ty}, {dst_ty}>");
        let admitted = match (op, s, d) {
            // A `char` is no number: only `from` and `try_from` take it, to or from an integer.
            (ConvertOp::From | ConvertOp::TryFrom, Num::Char, Num::Int(_) | Num::Char)
            | (ConvertOp::From | ConvertOp::TryFrom, Num::Int(_), Num::Char) => true,
            (_, Num::Char, _) | (_, _, Num::Char) => false,
            (ConvertOp::Wrap, Num::Int(_), Num::Int(_)) => true,
            (ConvertOp::Wrap, ..) => false,
            (ConvertOp::Sat, _, Num::Int(_)) => true,
            (ConvertOp::Sat, _, Num::Float(_)) => false,
            (ConvertOp::Nearest, _, d) => matches!(d, Num::Float(_)),
            (ConvertOp::TryFrom, s, d) => !matches!((s, d), (Num::Float(_), Num::Float(_))),
            (ConvertOp::From, Num::Float(_), Num::Int(_)) => false,
            (ConvertOp::From, ..) => true,
        };
        if !admitted {
            let msg = format!(
                "`{pair}` is not a conversion: `wrap` is integer to integer, `sat` to an integer, `nearest` to a float, `try_from` not float to float, `from` not float to integer, and a `char` converts only by `from` or `try_from`, to or from an integer"
            );
            self.err(Rule::Type, span, msg);
            return ExprInfo::new(Ty::Error, ia.eff);
        }
        let lossless = match (s, d) {
            (Num::Int(s), Num::Int(d)) => d.lossless_from(s),
            (Num::Int(s), Num::Float(d)) => d.exact_from_int(s),
            (Num::Float(s), Num::Float(d)) => s.bits() <= d.bits(),
            (Num::Float(_), Num::Int(_)) => false,
            // Every scalar value fits the destination; only a `u8` is a scalar value whole.
            (Num::Char, Num::Int(d)) => d.max_val() >= 0x10FFFF,
            (Num::Int(s), Num::Char) => s == IntTy::U8,
            (Num::Char, Num::Char) => true,
            (Num::Char, Num::Float(_)) | (Num::Float(_), Num::Char) => false,
        };
        if op == ConvertOp::From && !lossless {
            let other = match (s, d) {
                (Num::Char, _) | (_, Num::Char) => "`try_from`",
                (_, Num::Int(_)) => "`try_from`, `wrap` or `sat`",
                (_, Num::Float(_)) => "`try_from` or `nearest`",
            };
            self.err(
                Rule::Convert,
                span,
                format!(
                    "`from<{src_ty}, {dst_ty}>` is not lossless on every supported target (`{src_ty}` does not fit in `{dst_ty}`); use {other}"
                ),
            );
        }
        let ret = if op == ConvertOp::TryFrom {
            option_of(dst_ty.clone())
        } else {
            dst_ty.clone()
        };
        ExprInfo::new(ret, ia.eff)
    }

    /// `ffrom_bits<F>(u)`: `u` of `F`'s bits, `F` a float type (systems.md §1.7).
    fn check_from_bits(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let &BuiltinSite {
            name, targs, args, ..
        } = s;
        let ft = match targs {
            [(Ty::Float(ft), _)] => Some(*ft),
            [(t, s)] => {
                self.check_ty_wf_in(t, Some(ctx), *s);
                let msg = format!("`{name}` makes a float type, found `{t}`");
                self.err(Rule::Type, *s, msg);
                None
            }
            _ => None,
        };
        let want = ft.map(|ft| Ty::Fixed(ft.bits_ty()));
        let ia = self.check_expr_expected(ctx, flow, &args[0], want.as_ref());
        if let Some(w) = &want {
            self.expect_ty(w, &ia.ty, args[0].span);
        }
        ExprInfo::new(ft.map_or(Ty::Error, Ty::Float), ia.eff)
    }

    /// Whether `t` may be an atomic cell's element (R-AtomicOrd clause 1: an integer, `Bool` or
    /// a raw pointer); else W-Type, naming the built-in `name`.
    fn check_atomic_elem_ty(&mut self, t: &Ty, span: Span, name: &str) -> bool {
        if t.atomic_elem() {
            return true;
        }
        self.err(
            Rule::Type,
            span,
            format!("`{name}` requires an integer, `Bool` or `Ptr[r] T` element type, found `{t}`"),
        );
        false
    }

    /// The element type an atomic built-in `name` is given as its type argument `t`.
    fn atomic_targ(&mut self, ctx: &Ctx, (t, s): &(Ty, Span), name: &str) -> Ty {
        self.check_ty_wf_in(t, Some(ctx), *s);
        let rt = self.written_regions(ctx, t, *s);
        self.check_atomic_elem_ty(&rt, *s, name);
        rt
    }

    fn check_atomic_new(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targs: &[(Ty, Span)],
        arg: &Expr,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let exp_elem = match (targs.first(), exp) {
            (Some(ta), _) => Some(self.atomic_targ(ctx, ta, "atomic")),
            (None, Some(Ty::Atomic(t))) => Some((**t).clone()),
            (None, _) => None,
        };
        let i = self.check_expr_expected(ctx, flow, arg, exp_elem.as_ref());
        let elem = match exp_elem {
            Some(want) => {
                self.expect_ty(&want, &i.ty, arg.span);
                want
            }
            None => {
                if self.check_atomic_elem_ty(&i.ty, arg.span, "atomic") {
                    i.ty
                } else {
                    Ty::Int
                }
            }
        };
        ExprInfo::new(Ty::Atomic(Box::new(elem)), i.eff)
    }

    /// The ordering operand `e`, whose effect joins `eff`: a compile-time `Ordering` constant.
    fn check_ordering(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        eff: &mut Eff,
    ) -> Option<AtomicOrd> {
        let ord_ty = Ty::Named("Ordering".into(), None, Vec::new());
        let info = self.check_expr_expected(ctx, flow, e, Some(&ord_ty));
        self.expect_ty(&ord_ty, &info.ty, e.span);
        eff.join(info.eff);
        let ord = match &e.kind {
            ExprKind::Var(x) if ctx.lookup(x).is_none() => AtomicOrd::from_name(x),
            _ => None,
        };
        if ord.is_none() && !has_error(&info.ty) {
            self.err(
                Rule::Type,
                e.span,
                "an atomic ordering must be a compile-time `Ordering` constant (`Relaxed`, `Acquire`, `Release`, `AcqRel`, or `SeqCst`)",
            );
        }
        ord
    }

    /// The element type of `op`'s `&Atomic[T]` operand, of type `ty` at `at`, given the type
    /// argument `explicit_t`.
    fn atomic_cell(
        &mut self,
        op: AtomicOp,
        explicit_t: Option<Ty>,
        (ty, arg_span): (&Ty, Span),
        span: Span,
    ) -> Ty {
        let name = op.name();
        let elem = match (ty, explicit_t) {
            (Ty::Borrow(_, inner, _), exp) if let Ty::Atomic(t) = &**inner => {
                if let Some(want) = &exp {
                    self.expect_ty(
                        &Ty::Borrow(
                            Mutability::Shared,
                            Box::new(Ty::Atomic(Box::new(want.clone()))),
                            None,
                        ),
                        &Ty::Borrow(Mutability::Shared, Box::new(Ty::Atomic(t.clone())), None),
                        arg_span,
                    );
                }
                let elem = exp.unwrap_or_else(|| (**t).clone());
                self.check_atomic_elem_ty(&elem, arg_span, name);
                elem
            }
            (ty, exp) => {
                if !has_error(ty) {
                    let want = exp
                        .as_ref()
                        .map_or_else(|| "&Atomic[T]".to_string(), |t| format!("&Atomic[{t}]"));
                    self.err(
                        Rule::Type,
                        arg_span,
                        format!("`{name}` takes `{want}`, found `{ty}`"),
                    );
                }
                exp.unwrap_or(Ty::Error)
            }
        };
        let ok = match op {
            AtomicOp::FetchAdd | AtomicOp::FetchSub | AtomicOp::FetchMax | AtomicOp::FetchMin => {
                matches!(elem, Ty::Int | Ty::Fixed(_) | Ty::Error)
            }
            _ if op.bitwise() => matches!(elem, Ty::Int | Ty::Fixed(_) | Ty::Bool | Ty::Error),
            _ => true,
        };
        if !ok {
            let want = if op.bitwise() {
                "an integer or `Bool`"
            } else {
                "an integer"
            };
            self.err(
                Rule::Type,
                span,
                format!("`{name}` requires {want} atomic cell, found `Atomic[{elem}]`"),
            );
        }
        elem
    }

    fn check_atomic_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: AtomicOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            targs,
            args,
            span,
            expected: exp,
            ..
        } = s;
        match op {
            AtomicOp::New => return self.check_atomic_new(ctx, flow, targs, &args[0], exp),
            AtomicOp::IntoInner => {
                return self.check_atomic_into_inner(ctx, flow, targs, args, span);
            }
            _ => {}
        }
        let name = op.name();
        let explicit_t = targs.first().map(|ta| self.atomic_targ(ctx, ta, name));
        // The cell, then the values of its element type; the orderings are constants.
        let values = match op {
            AtomicOp::Load => 0,
            AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak => 2,
            _ => 1,
        };
        let hint = |_: &mut Self, i: usize, done: &[ExprInfo]| match (i, &explicit_t) {
            (0, _) => None,
            (_, Some(t)) => Some(t.clone()),
            (_, None) => Some(match &done[0].ty {
                Ty::Borrow(_, inner, _) if let Ty::Atomic(t) = &**inner => (**t).clone(),
                _ => Ty::Error,
            }),
        };
        let ops = self.check_operands(ctx, flow, (name, &args[..=values]), hint, span);
        let elem = self.atomic_cell(op, explicit_t, (&ops.infos[0].ty, args[0].span), span);
        for (v, a) in ops.infos.iter().zip(args).skip(1) {
            self.expect_ty(&elem, &v.ty, a.span);
        }
        let mut eff = ops.eff;
        let ty = match op {
            AtomicOp::New | AtomicOp::IntoInner => unreachable!("checked above"),
            AtomicOp::Load => {
                let ord = self.check_ordering(ctx, flow, &args[1], &mut eff);
                if let Some(o @ (AtomicOrd::Release | AtomicOrd::AcqRel)) = ord {
                    self.err(
                        Rule::AtomicOrd,
                        args[1].span,
                        format!(
                            "`atomic_load` does not admit ordering `{o}` (allowed: `Relaxed`, `Acquire`, `SeqCst`; R-AtomicOrd)"
                        ),
                    );
                }
                elem
            }
            AtomicOp::Store => {
                let ord = self.check_ordering(ctx, flow, &args[2], &mut eff);
                if let Some(o @ (AtomicOrd::Acquire | AtomicOrd::AcqRel)) = ord {
                    self.err(
                        Rule::AtomicOrd,
                        args[2].span,
                        format!(
                            "`atomic_store` does not admit ordering `{o}` (allowed: `Relaxed`, `Release`, `SeqCst`; R-AtomicOrd)"
                        ),
                    );
                }
                Ty::Unit
            }
            AtomicOp::Swap
            | AtomicOp::FetchAdd
            | AtomicOp::FetchSub
            | AtomicOp::FetchAnd
            | AtomicOp::FetchOr
            | AtomicOp::FetchXor
            | AtomicOp::FetchMax
            | AtomicOp::FetchMin => {
                self.check_ordering(ctx, flow, &args[2], &mut eff);
                elem
            }
            AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak => {
                let succ = self.check_ordering(ctx, flow, &args[3], &mut eff);
                let fail = self.check_ordering(ctx, flow, &args[4], &mut eff);
                if let Some(f) = fail {
                    if matches!(f, AtomicOrd::Release | AtomicOrd::AcqRel) {
                        self.err(
                            Rule::AtomicOrd,
                            args[4].span,
                            format!(
                                "`{name}` failure ordering cannot be `{f}` (allowed: `Relaxed`, `Acquire`, `SeqCst`; R-AtomicOrd)"
                            ),
                        );
                    } else if let Some(s) = succ
                        && !f.valid_fail_for(s)
                    {
                        self.err(
                            Rule::AtomicOrd,
                            args[4].span,
                            format!(
                                "`{name}` failure ordering `{f}` is stronger than success ordering `{s}` (R-AtomicOrd)"
                            ),
                        );
                    }
                }
                if elem == Ty::Error {
                    Ty::Error
                } else {
                    Ty::Named("Result".into(), None, vec![elem.clone(), elem])
                }
            }
        };
        ExprInfo::new(ty, eff)
    }

    /// `atomic_into_inner(a)`: consumes the owned cell `a` and gives what it holds. It takes no
    /// ordering: owning the cell, no other thread reaches it.
    fn check_atomic_into_inner(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targs: &[(Ty, Span)],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let name = AtomicOp::IntoInner.name();
        let explicit_t = targs.first().map(|ta| self.atomic_targ(ctx, ta, name));
        let want = explicit_t.clone().map(|t| Ty::Atomic(Box::new(t)));
        let hint = |_: &mut Self, _: usize, _: &[ExprInfo]| want.clone();
        let mut ops = self.check_operands(ctx, flow, (name, args), hint, span);
        let cell = ops.infos.pop().expect("one operand");
        let elem = match (&cell.ty, explicit_t) {
            (Ty::Atomic(_), Some(want)) => {
                self.expect_ty(&Ty::Atomic(Box::new(want.clone())), &cell.ty, args[0].span);
                want
            }
            (Ty::Atomic(t), None) => (**t).clone(),
            (ty, want) => {
                if !has_error(ty) {
                    let msg = format!("`{name}` takes an owned `Atomic[T]`, found `{ty}`");
                    self.err(Rule::Type, args[0].span, msg);
                }
                want.unwrap_or(Ty::Error)
            }
        };
        ExprInfo::new(elem, ops.eff)
    }

    /// `fence(o)` and `compiler_fence(o)`: `o` a compile-time ordering other than `Relaxed`, a
    /// fence that would order nothing (R-AtomicOrd clause 3).
    fn check_fence(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        name: Builtin,
        arg: &Expr,
    ) -> ExprInfo {
        let mut eff = Eff::default();
        if let Some(AtomicOrd::Relaxed) = self.check_ordering(ctx, flow, arg, &mut eff) {
            self.err(
                Rule::AtomicOrd,
                arg.span,
                format!(
                    "`{name}` does not admit ordering `Relaxed` (allowed: `Acquire`, `Release`, `AcqRel`, `SeqCst`; R-AtomicOrd)"
                ),
            );
        }
        ExprInfo::new(Ty::Unit, eff)
    }

    /// `prefetch(p)`, `prefetch_write(p)`: `p` a reference to a sized place or a raw pointer,
    /// checked as any operand is (a reference's borrow is a use of its place); the hint itself
    /// accesses nothing, so a raw pointer need not be valid (W-Type).
    fn check_prefetch(&mut self, ctx: &mut Ctx, flow: &mut Flow, s: &BuiltinSite) -> ExprInfo {
        let ops = self.check_operands(ctx, flow, (s.name, s.args), |_, _, _| None, s.span);
        let ty = &ops.infos[0].ty;
        let ok = match ty {
            Ty::Borrow(_, t, _) => !matches!(**t, Ty::Slice(..)),
            Ty::Ptr(..) => true,
            t => has_error(t),
        };
        if !ok {
            let msg = format!(
                "`{}` takes a reference to a sized place or a raw pointer (`&x`, `&a[i]`, `ptr_offset(p, i)`), found `{ty}`",
                s.name
            );
            self.err(Rule::Type, s.args[0].span, msg);
        }
        ExprInfo::new(Ty::Unit, ops.eff)
    }

    fn check_mutex_new(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targs: &[(Ty, Span)],
        arg: &Expr,
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let exp_elem = match (targs.first(), exp) {
            (Some((t, s)), _) => {
                self.check_ty_wf_in(t, Some(ctx), *s);
                Some(self.written_regions(ctx, t, *s))
            }
            (None, Some(Ty::Mutex(t))) => Some((**t).clone()),
            (None, _) => None,
        };
        // A payload holding its home's owner moves into the mutex's own region, `home` in its
        // type, which only `with_lock`'s callback names (R-Home clause 15).
        let owned = |me: &Self, t: &Ty| match t {
            Ty::Named(_, Some(h), _) if me.idx.home_owner(t).is_some() => Some(h.clone()),
            _ => None,
        };
        let exp_arg = exp_elem.as_ref().filter(|t| owned(self, t).is_none());
        let mut i = self.check_expr_expected(ctx, flow, arg, exp_arg);
        if let Some(h) = owned(self, &i.ty) {
            i.ty = i.ty.subst_region(&h, HOME);
        }
        let elem = match exp_elem {
            Some(want) => {
                self.expect_ty(&want, &i.ty, arg.span);
                want
            }
            None => i.ty.clone(),
        };
        if self.is_fix(&elem) {
            self.err(
                Rule::Type,
                span,
                format!("`Mutex[{elem}]` requires a movable element type; `{elem}` is `fix`"),
            );
        }
        // The payload is a holder, a node of its own made here (R-Store clause 2): what the
        // payload borrows, it depends on, and every value holding or borrowing the mutex
        // reaches it through its origins.
        let ty = Ty::Mutex(Box::new(elem));
        let h = ctx.locals.len();
        let mut node = LocalInfo::node("mutex(…)", LocalKind::Holder, OUTER);
        // The node is the payload's storage: an owner moved in no longer binds its region.
        node.set_ty(ty.stored_brands(true).into_owned());
        ctx.locals.push(node);
        flow.set_origins(&ctx.locals, h, i.origins.clone());
        i.origins.insert(h);
        ExprInfo { ty, ..i }
    }

    /// R-GenCheck: `gen_new(p, v)`, `gen_get[pa](g)`, `gen_set[pa](g, v)`, `gen_free[pa](p, g)`, `gen_live(p, g)`.
    fn check_gen_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: GenOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            name,
            args,
            span,
            expected: exp,
            ..
        } = s;
        let pool_owner = "a pool region owner";
        match op {
            GenOp::New => {
                let Some(at) = self.owner_place(ctx, name, &args[0], pool_owner, span) else {
                    return ExprInfo::of(Ty::Error);
                };
                let (cls, owner, r) = (at.class, &at.label, &at.region);
                // `Gen` is invariant, so the slot's type comes from context, as `Mutex::new`'s.
                let exp_elem = match exp {
                    Some(Ty::Gen(_, t)) => Some((**t).clone()),
                    _ => None,
                };
                let mut v = self.check_expr_in(ctx, flow, &args[1], Some(r));
                if let Some(want) = exp_elem {
                    self.expect_ty(&want, &v.ty, args[1].span);
                    v.ty = want;
                }
                if !self.owner_live(ctx, flow, &at, &args[0]) {
                    return ExprInfo::new(Ty::Error, v.eff);
                }
                // The node takes a slot of the table every `Gen[r]` handle indexes: region
                // storage, written here as `gen_set` writes its slot (§4 `Loc::PoolSlot`).
                self.region_write(ctx, flow, Storage::Region(r.clone()), span);
                v.eff
                    .join(self.through_backing(ctx, flow, &at, Role::Alloc, span));
                let ExprInfo {
                    ty: t,
                    eff,
                    origins,
                    value_gets,
                    ..
                } = v;
                let ty = Ty::Gen(r.clone(), Box::new(t.clone()));
                if cls != RegionClass::Pool {
                    self.err(
                        Rule::GenCheck,
                        span,
                        format!(
                            "`gen_new` requires a `Pool` region owner, found `{cls}` owner `{owner}`"
                        ),
                    );
                    return ExprInfo::new(ty, eff).with_origins(origins);
                }
                if self.is_fix(&t) {
                    self.err(
                        Rule::GenCheck,
                        span,
                        format!(
                            "`gen_new` requires a movable node type; `{t}` is `fix`, and a pool may move its nodes"
                        ),
                    );
                }
                let (os, gets, declared) = (&origins, &value_gets, at.declared.as_deref());
                self.check_released_payload(ctx, flow, cls, r, declared, &t, os, gets, span);
                ExprInfo::new(ty, eff).with_origins(origins)
            }
            GenOp::Get => {
                let pa = self.check_panic_cap(ctx, flow, s, Rule::GenCheck);
                let g = self.check_expr(ctx, flow, &args[0]);
                let mut eff = g.eff;
                self.panic_writes(ctx, flow, pa.as_ref(), span);
                let (elem, stored) = match self.gen_handle(name, &g.ty, None, args[0].span) {
                    Ok((r, t)) => {
                        eff.gets.insert(r.to_string());
                        if !self.is_copy(t) {
                            self.err(
                                Rule::Move,
                                span,
                                format!(
                                    "cannot copy non-`copy` `{t}` with `gen_get`; use `gen_set` or `gen_free`"
                                ),
                            );
                        }
                        // A copy out of a node, which every copy of `g` reaches (W-Type clause
                        // 15's copy-out rule).
                        self.node_copy(t, span);
                        (t.clone(), self.stored_in(ctx, flow, r, t))
                    }
                    Err(t) => (t, BTreeSet::new()),
                };
                let handed = std::slice::from_ref(&g.origins);
                self.finish_panic_site(ctx, flow, s, pa, handed, &mut eff);
                let mut origins = g.origins;
                origins.extend(stored);
                ExprInfo::new(elem, eff).with_origins(origins)
            }
            GenOp::Set => {
                let pa = self.check_panic_cap(ctx, flow, s, Rule::GenCheck);
                let g = self.check_expr(ctx, flow, &args[0]);
                let mark = ctx.hold(flow, &g, || "argument 1 of gen_set".into(), args[0].span);
                let (r_opt, elem) = match self.gen_handle(name, &g.ty, None, args[0].span) {
                    Ok((r, t)) => (Some(r.to_string()), t.clone()),
                    Err(t) => (None, t),
                };
                let exp = (!matches!(elem, Ty::Error | Ty::Never)).then_some(&elem);
                let v = self.check_expr_full(ctx, flow, &args[1], r_opt.as_deref(), exp);
                // A stale handle traps after both operands are evaluated: the value is pending
                // until then, and the built-in's own operand at its panic site (R-Edge 11).
                let held = ctx.hold(flow, &v, || "argument 2 of gen_set".into(), args[1].span);
                let mut eff = g.eff;
                eff.join(v.eff);
                self.panic_writes(ctx, flow, pa.as_ref(), span);
                self.check_value_deps(ctx, flow, &g.ty, &g.origins, 1, span);
                self.check_value_deps(ctx, flow, &v.ty, &v.origins, 2, span);
                let mut old = BTreeSet::new();
                if let Some(r) = &r_opt {
                    // The old value, read out of the node before this store lands.
                    old = self.stored_in(ctx, flow, r, &elem);
                    eff.gets.insert(r.clone());
                    self.region_write(ctx, flow, Storage::Region(r.clone()), span);
                    self.expect_ty(&elem, &v.ty, args[1].span);
                    // A store into a node other copies of `g` reach (R-Store clause 3).
                    let stored = (&elem, &v.origins);
                    let binder = ctx.region_binder(r).ok_or(r.as_str());
                    let into = RegionStore::Overwrite(Some(&elem));
                    self.region_store(ctx, flow, binder, stored, into, span);
                }
                ctx.release(flow, held);
                let owned = ExprInfo::of(v.ty).with_origins(v.origins);
                self.site_owns = Some((owned, "argument 2 of gen_set".into()));
                let handed = std::slice::from_ref(&g.origins);
                self.finish_panic_site(ctx, flow, s, pa, handed, &mut eff);
                self.site_owns = None;
                ctx.release(flow, mark);
                let mut origins = g.origins;
                origins.extend(old);
                ExprInfo::new(elem, eff).with_origins(origins)
            }
            GenOp::Free | GenOp::Live => {
                let pa = (op == GenOp::Free)
                    .then(|| self.check_panic_cap(ctx, flow, s, Rule::GenCheck))
                    .flatten();
                let Some(at) = self.owner_place(ctx, name, &args[0], pool_owner, span) else {
                    return ExprInfo::of(Ty::Error);
                };
                let g = self.check_expr(ctx, flow, &args[1]);
                let mut eff = g.eff;
                if !self.owner_live(ctx, flow, &at, &args[0]) {
                    return ExprInfo::new(Ty::Error, eff);
                }
                // `gen_free` gives the node back through the backing and frees its slot of the
                // table every `Gen[r]` handle indexes (§4 `Loc::PoolSlot`); `gen_live` only reads.
                if op == GenOp::Free {
                    self.region_write(ctx, flow, Storage::Region(at.region.clone()), span);
                    eff.join(self.through_backing(ctx, flow, &at, Role::Free, span));
                }
                let (cls, owner, r) = (at.class, &at.label, &at.region);
                if cls != RegionClass::Pool {
                    self.err(
                        Rule::GenCheck,
                        span,
                        format!(
                            "`{name}` requires a `Pool` region owner, found `{cls}` owner `{owner}`"
                        ),
                    );
                }
                self.panic_writes(ctx, flow, pa.as_ref(), span);
                let elem = match self.gen_handle(name, &g.ty, Some(r), args[1].span) {
                    Ok((gr, t)) => {
                        if gr != r {
                            self.err(
                                Rule::Type,
                                args[1].span,
                                format!(
                                    "`{name}` on pool `{owner}` (region `{r}`) given handle of region `{gr}`"
                                ),
                            );
                        }
                        t.clone()
                    }
                    Err(t) => t,
                };
                if op == GenOp::Free {
                    let mut origins = self.stored_in(ctx, flow, r, &elem);
                    let handed = std::slice::from_ref(&g.origins);
                    self.finish_panic_site(ctx, flow, s, pa, handed, &mut eff);
                    origins.extend(g.origins);
                    ExprInfo::new(elem, eff).with_origins(origins)
                } else {
                    ExprInfo::new(Ty::Bool, eff)
                }
            }
        }
    }

    /// The region and element type of the `Gen[r] T` handle of type `ty` that operand `at` of
    /// `name` gives; else the type the built-in's value takes: an already-reported operand's, or
    /// `{error}` after W-Type. `pool` is the handle's region when the pool is an operand.
    fn gen_handle<'t>(
        &mut self,
        name: Builtin,
        ty: &'t Ty,
        pool: Option<&str>,
        at: Span,
    ) -> Result<(&'t str, &'t Ty), Ty> {
        match ty {
            Ty::Gen(r, t) => Ok((r, t)),
            Ty::Error | Ty::Never => Err(ty.clone()),
            other => {
                let r = pool.unwrap_or("r");
                let msg = format!("`{name}` takes a `Gen[{r}] T` handle, found `{other}`");
                self.err(Rule::Type, at, msg);
                Err(Ty::Error)
            }
        }
    }

    /// A trapping built-in's `Panic` capability `p` may enter its handler here: what the
    /// instance may write when it runs (R-Spawn, R-ShapeStable).
    fn panic_writes(&mut self, ctx: &mut Ctx, flow: &mut Flow, p: Option<&CapInfo>, span: Span) {
        if let Some(h) = p.and_then(|c| c.node) {
            self.run_writes(ctx, flow, h, Some((&[], None)), span);
        }
    }

    /// R-GenCheck at `*[pa] g`, a `Gen` handle's node in place: the check may find the node
    /// freed, so it names one `Panic` capability and is a panic site, as `gen_get` is.
    pub(super) fn gen_node_site(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: &[CapArg],
        eff: &mut Eff,
        span: Span,
    ) {
        let s = BuiltinSite {
            name: Builtin::Gen(GenOp::Get),
            targs: &[],
            caps,
            args: &[],
            span,
            expected: None,
            id: None,
        };
        let pa = if caps.is_empty() {
            let msg = "`*g` on a `Gen` handle may find its node freed, so it names a `Panic` capability (`*[p] g`); `gen_live(p, g)` probes without one";
            self.err(Rule::GenCheck, span, msg);
            None
        } else {
            self.check_panic_cap(ctx, flow, &s, Rule::GenCheck)
        };
        self.panic_writes(ctx, flow, pa.as_ref(), span);
        self.finish_panic_site(ctx, flow, &s, pa, &[], eff);
    }
}

/// The prelude's `Option[t]`.
pub(super) fn option_of(t: Ty) -> Ty {
    Ty::Named("Option".into(), None, vec![t])
}

/// Whether the handler state `cl` names has exactly one `Slots` table: the one a task's frame
/// and a device op's continuation are in (R-FrameAlloc, R-Device).
fn one_slots_table(cl: &ClauseCtx) -> bool {
    (cl.fields.iter())
        .filter(|f| matches!(f.ty, Ty::Slots(..)))
        .count()
        == 1
}

/// The root capabilities built-in `name` takes, read from its `spec().caps` (R-Device clause 1,
/// R-Sys clause 1). A cancel request reaches every entry of the table, its blocking calls' (R-Sys
/// clause 7) too, so any of the root's device capabilities makes `slot_cancel_all`.
fn device_roots(name: Builtin) -> &'static [RootEffect] {
    match name.spec().caps {
        CapArity::Device if name == Builtin::Slot(SlotOp::CancelAll) => {
            &[RootEffect::Reactor, RootEffect::Loopback, RootEffect::Sys]
        }
        CapArity::Device => &[RootEffect::Reactor, RootEffect::Loopback],
        CapArity::Loopback => &[RootEffect::Loopback],
        CapArity::Sys => &[RootEffect::Sys],
        CapArity::None | CapArity::Panic | CapArity::Alloc | CapArity::Any => &[],
    }
}

/// The region an `Alloc` capability's allocations live in: the one it serves, else the heap.
pub(super) fn alloc_region(c: &CapInfo) -> String {
    c.sig.region.clone().unwrap_or_else(|| prelude::HEAP.into())
}

/// A conversion's source or destination (R-Convert).
#[derive(Clone, Copy)]
enum Num {
    Int(IntTy),
    Float(FloatTy),
    Char,
}

impl Ctx {
    /// The backings in view `known` (`Carried::known`) of the owners a value holding `origins`
    /// is, holds or borrows, by uid, and what running their clauses enters: each with its
    /// Δ_inst, by uid with its `excl` fact. The one place a use of an owner finds its backings:
    /// what it reaches is marked (`Marks::backed`), so an owner whose backing is not in view (a
    /// parameter's, the handler state's) has the code's facts say that its caller or `with`
    /// enters the backing the argument brought (`enters the backing of p`, `clauses enter the
    /// backing of an owner in the state`).
    pub(super) fn backing_reach(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        known: &[&CapInfo],
    ) -> (BTreeSet<usize>, BTreeMap<usize, Fact>) {
        self.mark_backed(flow.reach(origins));
        let (mut backs, mut reach) = (BTreeSet::new(), BTreeMap::new());
        for b in known {
            backs.insert(b.uid);
            reach.extend(b.reached());
        }
        (backs, reach)
    }

    /// The node of place `e`, a local or (where `finally` owns `self`) a field `self.f`, while it
    /// still holds its value: a queue or table a built-in reads before its later operands run.
    fn held_place(&self, flow: &Flow, e: &Expr) -> Option<(usize, Span)> {
        let id = match self_field(e) {
            Some(f) => self.self_fields.as_ref().and_then(|m| m.get(f)),
            None => self.var_local(e),
        };
        id.filter(|&id| flow.get(id)).map(|id| (id, e.span))
    }
}
