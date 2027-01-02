//! Expressions: variables, struct literals, assignment and origin stores.

use std::borrow::Cow;

use super::edges::By;
use super::loanstate::Spot;
use super::places::{Landing, NODE_MOVE, RegionStore, is_handle_target, is_node};
use super::*;

/// The passes an outermost loop's fixpoint may run, its nested loops' passes included, before
/// `check_loop` stops the check (`Checker::loop_pass`). Every pass joins into a finite lattice, so
/// the fixpoint is reached in finitely many; a loop still unstable here is a checker bug (a pass
/// that undoes what it learned, a memo lost), which fails loudly instead of hanging. Over the
/// repository's 9,171 programs at bb6308c2e the most is 324, A-loop-nested-deep's 24 nested
/// loops (quadratic in depth, decision 564), then 52 (std/sim.weir); decision 8040's seven hang
/// mutants fail here in 4–26 s each on 2 loaded cores, where they ran forever.
const LOOP_PASSES: usize = 100_000;

/// Whether `passes` passes are within `bound` (`Checker::loop_pass`).
fn within_passes(passes: usize, bound: usize) -> bool {
    passes <= bound
}

/// What the payload values of one struct or variant literal do and hold (`check_payload`).
struct Payload {
    eff: Eff,
    origins: BTreeSet<usize>,
    value_gets: BTreeSet<String>,
    owner: Owner,
}

impl Default for Payload {
    /// A literal is a fresh value until a payload hands it a continuation of another owner.
    fn default() -> Self {
        Payload {
            eff: Eff::default(),
            origins: BTreeSet::new(),
            value_gets: BTreeSet::new(),
            owner: Owner::Fresh,
        }
    }
}

/// Which payload value of a literal is checked, for its messages.
#[derive(Clone, Copy)]
enum PayloadAt<'a> {
    Field { lit: &'a str, field: &'a str },
    Arg { variant: &'a str, i: usize },
}

impl PayloadAt<'_> {
    fn hold(self) -> String {
        match self {
            PayloadAt::Field { lit, field } => format!("field {field} of a {lit} literal"),
            PayloadAt::Arg { variant, i } => format!("argument {} of {variant}", i + 1),
        }
    }

    fn fn_value(self) -> String {
        match self {
            PayloadAt::Field { field, .. } => format!(
                "field `{field}` stores a fn value with no known summary: store a closure literal, or give `{field}` a boxed closure's type, `Box<dyn Fn(…) -> …>`"
            ),
            PayloadAt::Arg { variant, .. } => format!(
                "variant `{variant}` stores a fn value with no known summary: store a closure literal, or give its payload a boxed closure's type, `Box<dyn Fn(…) -> …>`"
            ),
        }
    }

    /// How R-Home names the payload whose region differs from the home.
    fn name(&self) -> &str {
        match self {
            PayloadAt::Field { field, .. } => field,
            PayloadAt::Arg { variant, .. } => variant,
        }
    }
}

/// A deferred run a loop pass declared in an outer scope (a `held` task and the copies in its
/// frame it may write through, `hold_task`), which every later iteration runs beside until
/// that scope ends (R-Held clause 6, R-Spawn clauses 14 and 19). A pass that is not the last is
/// undone of it (`Ctx::undo_pass`), so the next pass declares it again, first after the loop's
/// outer locals: entry `i` of a loop's list is local `n0 + i` in every pass. One entry stands
/// for every run of one hand-over site, and its origins only grow, so the loop's head is stable
/// once a pass adds no entry and no origin (`check_loop`).
struct Carried {
    /// The outer scope holding it, and its name there.
    scope: usize,
    name: String,
    info: LocalInfo,
    /// What it depends on, in the ids of the next pass.
    origins: BTreeSet<usize>,
}

impl Carried {
    /// Declares the runs earlier passes carried, at a pass's start. Where one came to hold
    /// what it depends on is no site of this pass (`Flow::record_stores`): R-Escape names the
    /// scope end, as for a run the back edge carries out of the loop (`carry_deferred`).
    fn declare(ctx: &mut Ctx, flow: &mut Flow, carried: &[Carried]) {
        for c in carried {
            let id = ctx.locals.len();
            ctx.locals.push(c.info.clone());
            flow.set(id, true);
            flow.set_origins(&ctx.locals, id, c.origins.clone());
            ctx.scopes[c.scope].push((c.name.clone(), Binding::Local(id)));
        }
    }

    /// Adds to `carried` the runs that back edge `back` holds in the scopes outside the loop
    /// (`outer_lens`, their lengths at its entry), and returns whether it grew. What a run
    /// depends on is kept in the next pass's ids: an outer node as it is, a carried run by its
    /// entry, and any other node the iteration made by what that node depends on.
    fn collect(
        ctx: &Ctx,
        back: &Flow,
        n0: usize,
        outer_lens: &[usize],
        carried: &mut Vec<Carried>,
    ) -> bool {
        if back.dead {
            return false;
        }
        let mut grew = false;
        let mut entry: BTreeMap<usize, usize> = BTreeMap::new();
        for (s, &len) in outer_lens.iter().enumerate() {
            for (name, b) in &ctx.scopes[s][len..] {
                let &Binding::Local(id) = b else { continue };
                if id < n0 || !back.get(id) {
                    continue;
                }
                let info = &ctx.locals[id];
                let same = |c: &Carried| {
                    (
                        c.scope,
                        &c.name,
                        &c.info.name,
                        c.info.kind,
                        c.info.decl,
                        c.info.ty(),
                    ) == (s, name, &info.name, info.kind, info.decl, info.ty())
                };
                let i = carried.iter().position(same).unwrap_or_else(|| {
                    carried.push(Carried {
                        scope: s,
                        name: name.clone(),
                        info: info.clone(),
                        origins: BTreeSet::new(),
                    });
                    grew = true;
                    carried.len() - 1
                });
                entry.insert(id, i);
            }
        }
        for (&id, &i) in &entry {
            let mut work: Vec<usize> = back.origins(id).iter().copied().collect();
            let mut seen = BTreeSet::new();
            while let Some(o) = work.pop() {
                let at = match entry.get(&o) {
                    _ if o < n0 => o,
                    Some(&j) => n0 + j,
                    None => {
                        if seen.insert(o) {
                            work.extend(back.origins(o).iter().copied());
                        }
                        continue;
                    }
                };
                grew |= carried[i].origins.insert(at);
            }
        }
        grew
    }
}

impl<'p> Checker<'p> {
    /// Joins one path's value `v` into `j`; `what` names the values when their types do not
    /// meet (W-Type at `span`). A closure chosen by a path has no single summary (W-FnValue).
    pub(super) fn join_value(&mut self, j: &mut ValueJoin, v: ExprInfo, what: &str, span: Span) {
        j.eff.join(v.eff);
        j.origins.extend(v.origins);
        j.value_gets.extend(v.value_gets);
        j.owner = Some(match (j.owner, &j.ty, &v.ty) {
            (None, _, _) | (Some(_), Some(Ty::Never), _) => v.owner,
            (Some(prev), _, Ty::Never) => prev,
            (Some(prev), _, _) => prev.join(v.owner),
        });
        j.ty = Some(match j.ty.take() {
            None => v.ty,
            Some(prev) => join_ty(&prev, &v.ty).unwrap_or_else(|| {
                self.answer_meets(&prev, &v.ty, span);
                let drop = match prev == Ty::Unit || v.ty == Ty::Unit {
                    true => ": end the block of the one with a value in `;` to drop it",
                    false => "",
                };
                let msg = format!("{what} have types `{prev}` and `{}`{drop}", v.ty);
                self.err(Rule::Type, span, msg);
                prev
            }),
        });
    }

    /// Checks `e`. Its origins are those its kind sets: a place's, a block's result, or the
    /// union of the operands a call or literal combines (it may hold any borrow it was given).
    pub(super) fn check_expr(&mut self, ctx: &mut Ctx, flow: &mut Flow, e: &Expr) -> ExprInfo {
        self.check_expr_full(ctx, flow, e, None, None)
    }

    pub(super) fn check_expr_expected(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        self.check_expr_full(ctx, flow, e, None, expected)
    }

    /// `check_expr` for an operand that `new` or `alloc_ref` places in region `placed`: a
    /// struct literal there takes that home (R-Home).
    pub(super) fn check_expr_in(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        placed: Option<&str>,
    ) -> ExprInfo {
        self.check_expr_full(ctx, flow, e, placed, None)
    }

    /// A drive `e` in its clause's tail position gives the clause's frame chunk back there, as
    /// the loop driving on needs none (R-FrameAlloc clause 7), when its handler's clause runs
    /// take chunks (clauses 6, 8): a `free` on that Δ_inst `Alloc`, charged where the drive
    /// runs, so a `within` block around it holds it (R-Residual clause 6).
    fn tail_frame_back(&self, ctx: &Ctx, e: &Expr) -> Eff {
        let uid = (ctx.clause.as_ref())
            .filter(|c| !c.finally && self.idx.tail_drive(e))
            .and_then(|c| c.frame_cap);
        let Some((_, c)) = ctx.scoped_caps().find(|(_, c)| Some(c.uid) == uid) else {
            return Eff::default();
        };
        let mut eff = self.op_eff(ctx, c, "free");
        eff.mark_sites(e.span, e.id);
        eff
    }

    pub(super) fn check_expr_full(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        placed: Option<&str>,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        self.poll_cancel();
        // What the enclosing expression evaluates after this operand is live during it.
        Liveness::push(&mut ctx.live, self.live.after_expr(e));
        let outer = self.at.replace(e.id);
        let dead = flow.dead;
        // A block, `if` or `unsafe` block where a `Group` may be passes that on to its tails.
        if self.group_spots.contains(&e.id) {
            let tails: Vec<ExprId> = match &e.kind {
                ExprKind::Block(b) | ExprKind::Unsafe(b) => b.tail.iter().map(|t| t.id).collect(),
                ExprKind::If(_, a, b) => (a.tail.iter().chain(&b.tail)).map(|t| t.id).collect(),
                _ => Vec::new(),
            };
            self.group_spots.extend(tails);
        }
        let mut info = match (&e.kind, placed) {
            (ExprKind::StructLit(n, targs, fields), Some(r)) => {
                self.check_struct_lit(ctx, flow, n, targs, fields, Some(r), None, e.span)
            }
            (ExprKind::Var(n), Some(r)) if self.idx.variant(n).is_some() => {
                self.check_variant_lit(ctx, flow, n, &[], &[], &[], Some(r), None, true, e.span)
            }
            (
                ExprKind::Call {
                    callee,
                    targs,
                    caps,
                    args,
                },
                Some(r),
            ) if self.idx.variant(callee).is_some() => {
                let bare = !targs.is_empty() && caps.is_empty() && args.is_empty();
                let at = Some(r);
                self.check_variant_lit(ctx, flow, callee, targs, caps, args, at, None, bare, e.span)
            }
            _ => self.check_expr_kind(ctx, flow, e, expected),
        };
        self.at = outer;
        // W-Type: a `Group` is only an op's or a handler field's argument, or a clause's result
        // (R-Held clause 11): anywhere else it could outlive the `with` whose `finally` joins it.
        if info.ty == Ty::Group && !self.group_spots.contains(&e.id) {
            self.err(
                Rule::Type,
                e.span,
                "a `Group` is used only as an op argument, a clause's result or a handler constructor's argument for a field of type `Group`: held anywhere else it could outlive the `with` whose `finally` joins its tasks",
            );
        }
        ctx.live.pop();
        // A value of type `!` ends its path where it is produced, before any enclosing
        // expression stores, moves, binds or passes it: nothing after it runs (R-Escape clause
        // 9), so no write an enclosing expression makes lands.
        if info.ty == Ty::Never {
            self.path_dies(ctx, flow, e.span);
        }
        // An owner moved into storage no binder names forgets its brand (R-Owner): only the
        // value's own owner, or one behind a borrow, keeps it.
        if let Cow::Owned(t) = info.ty.stored_brands(true) {
            info.ty = t;
        }
        // Code on a dead path runs no callback.
        if dead {
            info.eff.calls.clear();
        }
        info.eff.mark_sites(e.span, e.id);
        self.keep_origins(ctx, &info.ty, &mut info.origins);
        // Only a struct has fields that facts name.
        if let Ty::Borrow(_, t, _) = &info.ty
            && info.origins.is_empty()
            && matches!(**t, Ty::Named(..))
            && !matches!(e.kind, ExprKind::Const(..))
            && !ctx.unfollowed.contains(t)
        {
            ctx.unfollowed.push((**t).clone());
        }
        if self.mute == 0 {
            let ty = if flow.dead { &Ty::Never } else { &info.ty };
            types::note_literal(&mut self.literals, e, ty);
        }
        if self.probe.is_some() {
            self.probe_expr(ctx, flow, e, &info);
        }
        info
    }

    fn check_expr_kind(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let span = e.span;
        match &e.kind {
            ExprKind::Unit => ExprInfo::of(Ty::Unit),
            ExprKind::Int(n) => self.check_int_lit(*n as u64, None, exp, span),
            ExprKind::IntLit(n, s) => self.check_int_lit(*n, *s, exp, span),
            ExprKind::FloatLit(s, t) => self.check_float_lit(s, *t, exp, span),
            ExprKind::Bool(_) => ExprInfo::of(Ty::Bool),
            ExprKind::Char(_) => ExprInfo::of(Ty::Char),
            ExprKind::Str(_) => ExprInfo::of(Ty::Str),
            // Static bytes: a shared view that borrows nothing, as a `Str` owns nothing (R-Array
            // *Static views*).
            ExprKind::ByteStr(_) => ExprInfo::of(Ty::byte_view(Mutability::Shared)),
            // A fresh copy of a frozen value: it owns no storage and borrows nothing. Without a
            // value the `const` reported why (R-Comptime clause 2).
            ExprKind::Const(_, v) => ExprInfo::of(v.as_ref().map_or(Ty::Error, |v| v.ty.clone())),
            ExprKind::Dyn {
                cap,
                mutability,
                holds,
                closure,
            } => self.check_dyn(ctx, flow, cap, (*mutability, *holds), closure, span),
            ExprKind::WithCanon {
                cap,
                effect,
                effect_span,
                targs,
                caps,
                body,
            } => {
                let info = self.check_with_canon(
                    ctx,
                    flow,
                    cap,
                    (effect, *effect_span),
                    targs,
                    caps,
                    body,
                    span,
                    exp,
                );
                if let Some(b) = self.idx.canon_bound(effect) {
                    self.with_subjects(ctx, e.id, &b.name, body);
                }
                info
            }
            ExprKind::FieldLoop {
                var,
                var_span,
                domain,
                body,
            } => self.check_field_loop(ctx, flow, (var, *var_span), domain, body, span),
            ExprKind::Reflect(q) => self.check_reflect_query(q, span),
            ExprKind::VariantMatch {
                mutability,
                scrutinee,
                variant,
                variant_span,
                binder,
                then,
                otherwise,
            } => self.check_variant_match(
                ctx,
                flow,
                *mutability,
                scrutinee,
                (variant, *variant_span),
                binder.as_ref(),
                (then, otherwise),
                span,
                exp,
            ),
            ExprKind::ReflectLit {
                domain,
                clause: Some(c),
            } => {
                self.check_reflect_lit(ctx, flow, (&c.field, c.field_span), domain, &c.value, span)
            }
            ExprKind::ReflectLit {
                domain,
                clause: None,
            } => self.check_fieldless_lit(domain, span),
            ExprKind::ReflectMatch {
                mutability,
                scrutinee,
                variant,
                variant_span,
                binder,
                arm,
            } => self.check_reflect_match(
                ctx,
                flow,
                *mutability,
                scrutinee,
                (variant, *variant_span),
                binder.as_ref(),
                arm,
                span,
                exp,
            ),
            ExprKind::Var(x) if x == "self" => {
                self.err(Rule::Type, span, STATE_WHOLE);
                ExprInfo::of(Ty::Error)
            }
            ExprKind::Uninit => {
                let msg = "`uninit` is written only as the initialiser of a `let` with a type";
                self.err(Rule::Type, span, msg);
                ExprInfo::of(Ty::Error)
            }
            ExprKind::Var(x) => {
                let mut info = self.check_var(ctx, flow, x, exp, span);
                self.note_mut_read(ctx, flow, e, &info);
                self.value_use_ends_reborrows(ctx, flow, e, &info);
                self.copy_reborrow(ctx, flow, (e, exp), &mut info);
                info
            }
            ExprKind::Field(..) | ExprKind::ReflectField(..) => {
                self.init_read(ctx, flow, e, span);
                let mut temp = BTreeSet::new();
                let (t, eff, _) = self.place_walk(ctx, flow, e, &mut temp);
                if !self.is_copy(&t) {
                    // `finally` and drop glue own `self` and may move its fields out, one at a time.
                    match self_field(e) {
                        Some(f) => {
                            let node = (ctx.self_fields.as_ref()).and_then(|m| m.get(f));
                            if let Some(node) = node {
                                self.move_ends_loans(ctx, flow, (e, node), span);
                            }
                            self.take_self_field(ctx, flow, f, &t, span)
                        }
                        _ if self.passes(ctx, e, is_node) => self.err(Rule::Move, span, NODE_MOVE),
                        _ => {
                            let hint = self.take_apart_hint(ctx, e);
                            let field = match &e.kind {
                                // A tuple struct's `_0` is written `v.0`.
                                ExprKind::Field(_, f) => {
                                    let at = (f.strip_prefix('_'))
                                        .filter(|n| n.starts_with(|c: char| c.is_ascii_digit()));
                                    format!("field `{}`", at.unwrap_or(f))
                                }
                                _ => "a field".to_string(),
                            };
                            let msg = format!("cannot move `{t}` out of {field}; borrow it{hint}");
                            self.err(Rule::Move, span, msg)
                        }
                    }
                }
                self.frozen_copy(ctx, e, &t, span);
                // Read out of a temporary (`mk(&x).f`): what the temporary borrows.
                let mut o = self.read_origins(ctx, flow, e);
                o.extend(temp);
                // An `&mut` read out of `self`'s storage is a reborrow through the path it was
                // reached by (R-Loan clause 14), a borrow of the state as `&mut *self.h` is
                // (clause 23).
                if matches!(t, Ty::Borrow(Mutability::Mut, ..)) && self_rooted(e) {
                    o.extend(self.place_origins(ctx, flow, e));
                }
                let owner = self.place_owner(ctx, flow, e);
                let mut info = ExprInfo::new(t, eff).with_origins(o).with_owner(owner);
                self.note_mut_read(ctx, flow, e, &info);
                self.value_use_ends_reborrows(ctx, flow, e, &info);
                self.copy_reborrow(ctx, flow, (e, exp), &mut info);
                info
            }
            ExprKind::Borrow(m, x) if self.idx.is_static(x) => {
                self.check_static_borrow(ctx, flow, (*m, x), exp, span)
            }
            ExprKind::Borrow(m, place) => {
                if !place.is_place() {
                    self.err(Rule::Type, span, self.unlent(place));
                }
                let arg = ctx.call_args.get(&e.id).copied().unwrap_or_default();
                // An `&out` argument is storage the call sets, never a parameter whose own
                // storage is unset.
                let unset = |id| ctx.unset_out(flow, id).is_some();
                if !arg.out || ctx.var_local(place).is_some_and(unset) {
                    self.init_read(ctx, flow, place, span);
                }
                self.no_node_borrow(ctx, *m, place, span);
                if !ctx.builtin_operands.contains(&e.id) {
                    self.cell_borrow(ctx, place, span);
                }
                let (t, eff, root) = self.place_walk(ctx, flow, place, &mut BTreeSet::new());
                if root == Root::State {
                    self.err(Rule::Type, span, STATE_WHOLE);
                }
                let from_self = root != Root::Value;
                if m.is_mut() {
                    self.invariant_field_borrow(ctx, place, span);
                    self.raw_field_write(ctx, place, span);
                    // A raw-holding struct's field written through it may change its shape.
                    if self.raw_step(ctx, place).is_some() {
                        let t = self.place_storage(ctx, flow, place);
                        self.retire_variants(ctx, flow, &t);
                    }
                    self.write_access(ctx, flow, (place, true), span);
                    self.handle_target_lend(ctx, place, span);
                    let handed = ctx.builtin_operands.contains(&e.id);
                    self.mut_lend(ctx, place, span, handed);
                    self.place_region_writes(ctx, flow, &eff.gets, span);
                    // A write through the borrow may change the place behind any later fact; one
                    // a call cannot keep writes only during it (`transient_mut_arg`).
                    if !arg.transient {
                        let all = (&**place, &Footprint::All);
                        self.forget_writes(ctx, flow, all, facts::WriteSpan::FromNow);
                    }
                    // A call records what it writes through its argument (R-Footprint).
                    // One a `let` names writes where the name is used.
                    if !arg.footed && ctx.named != Some(e.id) {
                        self.note_lent(ctx, flow, place, &Footprint::All);
                    }
                } else if self.idx.synchronised(&t) {
                    self.raw_field_share(ctx, place, span);
                }
                let mut origins = self.place_origins(ctx, flow, place);
                if self.idx.holds_variant(&t)
                    && self.non_unique_place(ctx, flow, place, from_self, &eff)
                {
                    origins.insert(ctx.shared_node());
                }
                // R-Loan: the borrow takes its place's loan, and a shared one what the `&mut`s
                // held in handle storage there point to; a call's `&mut` operand is reserved
                // until the call activates it (`activate_operands`).
                let reserved = arg.footed;
                self.take_loan(ctx, flow, e, place, m.is_mut(), reserved, &mut origins);
                ExprInfo::new(Ty::Borrow(*m, Box::new(t), None), eff).with_origins(origins)
            }
            ExprKind::Deref(..) => {
                self.init_read(ctx, flow, e, span);
                let (inner, eff, _) = self.place_ty(ctx, flow, e);
                if !self.is_copy(&inner) {
                    if self.passes(ctx, e, is_node) {
                        self.err(Rule::Move, span, NODE_MOVE);
                    } else {
                        let msg =
                            format!("cannot move `{inner}` out of a reference or box; borrow it");
                        self.err(Rule::Move, span, msg);
                    }
                }
                self.frozen_copy(ctx, e, &inner, span);
                let o = self.read_origins(ctx, flow, e);
                let mut info = ExprInfo::new(inner, eff).with_origins(o);
                self.note_mut_read(ctx, flow, e, &info);
                self.value_use_ends_reborrows(ctx, flow, e, &info);
                self.copy_reborrow(ctx, flow, (e, exp), &mut info);
                info
            }
            ExprKind::Assign(place, rhs) => self.check_assign(ctx, flow, place, rhs, span),
            ExprKind::StructLit(n, targs, fields) => {
                self.check_struct_lit(ctx, flow, n, targs, fields, None, exp, span)
            }
            ExprKind::ArrayLit(es) => self.check_array_lit(ctx, flow, es, exp, span),
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                let Some(got) = self.alloc_cap(ctx, flow, "new", cap) else {
                    return ExprInfo::of(Ty::Error);
                };
                let region = super::builtins::alloc_region(&got[0]);
                let mut lit = match init {
                    NewInit::Struct(fields) => {
                        let at = Some(region.as_str());
                        self.check_struct_lit(ctx, flow, name, targs, fields, at, None, span)
                    }
                    NewInit::Variant(_) if self.idx.variant(name).is_none() => {
                        self.err(Rule::Name, span, format!("unknown variant `{name}`"));
                        return ExprInfo::of(Ty::Error);
                    }
                    NewInit::Variant(args) => {
                        let given = args.as_deref().unwrap_or(&[]);
                        let bare = args.is_none();
                        let at = Some(region.as_str());
                        self.check_variant_lit(
                            ctx,
                            flow,
                            name,
                            targs,
                            &[],
                            given,
                            at,
                            None,
                            bare,
                            span,
                        )
                    }
                    // `new[c] (e)`: the value is checked where it is, unplaced, at the expected
                    // box's contents.
                    NewInit::Value(x) => {
                        let inner = match exp {
                            Some(Ty::Boxed(_, t)) => Some(&**t),
                            _ => None,
                        };
                        self.check_expr_expected(ctx, flow, x, inner)
                    }
                };
                // A field initialiser may have ended the region's owner (R-Owner).
                if !self.recheck_caps(ctx, flow, std::slice::from_ref(cap), &got) {
                    return ExprInfo::new(Ty::Error, lit.eff);
                }
                let here =
                    self.check_allocation(ctx, flow, &got, &lit, &format!("new[{cap}]"), span);
                lit.eff.join(here);
                lit.ty = Ty::Boxed(region, Box::new(lit.ty));
                lit
            }
            ExprKind::Binary(op, a, b) => {
                let mut info = self.check_binary(ctx, flow, *op, a, b, exp);
                if self.conds.contains(&e.id) {
                    info.cond = self.compared(ctx, flow, e);
                }
                info
            }
            ExprKind::If(c, t, el) => {
                self.mark_cond(c);
                self.note_lead_test(ctx, flow, e);
                let mut ic = self.check_expr(ctx, flow, c);
                self.expect_ty(&Ty::Bool, &ic.ty, c.span);
                // Each branch starts on the path the condition leaves on for it (`Cond`).
                let Branches {
                    when_true: mut ft,
                    when_false: mut fe,
                } = match ic.cond.take() {
                    Some(c) => c.split(std::mem::take(flow)),
                    None => Branches {
                        when_true: flow.clone(),
                        when_false: std::mem::take(flow),
                    },
                };
                let mut it = self.check_block_typed(ctx, &mut ft, t, exp);
                let mut ie = self.check_block_typed(ctx, &mut fe, el, exp);
                // As a condition itself (`&&`, `||`, `!`), it leaves on each branch's paths.
                let as_cond = self.conds.contains(&e.id);
                let cond = match as_cond.then(|| {
                    (
                        ExprInfo::paths(&mut it, &ft, t),
                        ExprInfo::paths(&mut ie, &fe, el),
                    )
                }) {
                    Some((Some(x), Some(y))) => Some(Cond::Split(Box::new(Branches {
                        when_true: self.merge(ctx, x.when_true, y.when_true, span),
                        when_false: self.merge(ctx, x.when_false, y.when_false, span),
                    }))),
                    _ => None,
                };
                *flow = self.merge(ctx, ft, fe, span);
                let mut value = ValueJoin::new(ic.eff);
                self.join_value(&mut value, it, "`if` branches", span);
                self.join_value(&mut value, ie, "`if` branches", span);
                ExprInfo {
                    cond,
                    ..value.finish()
                }
            }
            ExprKind::Block(b) => self.check_block_typed(ctx, flow, b, exp),
            ExprKind::Within(bound, b) => {
                // The type parameters the block destroys values of, whose glue it runs.
                let outer = std::mem::take(&mut ctx.destroyed_tparams);
                let info = self.check_block_typed(ctx, flow, b, exp);
                let inner = std::mem::replace(&mut ctx.destroyed_tparams, outer);
                ctx.destroyed_tparams.extend(inner.iter().cloned());
                if self.check_bound_names(bound, span) {
                    self.within_check((ctx, flow), bound, (&info.eff, &inner), span);
                    self.callback_edges_within(
                        ctx,
                        &info.eff.calls,
                        &self.idx.resolve_bound(bound),
                    );
                }
                info
            }
            ExprKind::Shield(b) => {
                let outer = ctx.shield.replace(ctx.level);
                let r = self.check_block_typed(ctx, flow, b, exp);
                ctx.shield = outer;
                r
            }
            ExprKind::Unsafe(b) => {
                ctx.unsafe_code.get_or_insert(span);
                self.check_unsafe(ctx, flow, b, exp)
            }
            // A `Str`, or a borrow of bytes, traced as its text (decision 4509).
            ExprKind::Event(x) => {
                let ix = self.check_expr(ctx, flow, x);
                let bytes =
                    ix.ty.is_byte_view(Mutability::Shared) || ix.ty.is_byte_view(Mutability::Mut);
                if !bytes && !matches!(ix.ty, Ty::Str | Ty::Error | Ty::Never) {
                    let msg = format!("`event` takes a `Str` or a byte view, found `{}`", ix.ty);
                    // A borrow of a byte array is viewed, as where a call expects a view.
                    let view = match &ix.ty {
                        Ty::Borrow(m, a, _) => {
                            super::viewed_as(&Ty::byte_view(Mutability::Shared), *m, a)
                                .map(|_| m.is_mut())
                        }
                        _ => None,
                    };
                    match view {
                        Some(from_mut) => {
                            let rewrite = Rewrite::View {
                                at: x.span,
                                to_mut: false,
                                from_mut,
                            };
                            self.err_rewrite(Rule::Type, x.span, msg, rewrite)
                        }
                        None => self.err(Rule::Type, x.span, msg),
                    }
                }
                ExprInfo::new(Ty::Unit, ix.eff)
            }
            ExprKind::Loop(l, b) => {
                self.check_loop(ctx, flow, l.as_deref(), b, exp, span, LoopShape::Loop)
            }
            ExprKind::For {
                label,
                var,
                var_span,
                lo,
                hi,
                inclusive,
                body,
            } => {
                let header = (label.as_deref(), var.as_str(), *var_span, *inclusive);
                self.check_for(ctx, flow, header, (lo, hi), body, span)
            }
            ExprKind::Par {
                cap,
                cap_span,
                var,
                n,
                body,
            } => self.check_par(ctx, flow, (cap, *cap_span), var, n, body, span),
            ExprKind::Discard(x) => {
                let Some((id, ty)) = self.owned_value(ctx, flow, x, span) else {
                    return ExprInfo::of(Ty::Unit);
                };
                let lost = self.discard_loses(&ty);
                if lost.any(Owns::CONTS) {
                    self.err(
                        Rule::Linear,
                        span,
                        format!("`discard` would abandon the continuations `{x}: {ty}` may hold; a `Cont` is consumed only by `resume`/`cancel`, a `Queue` only by `drop_empty`"),
                    );
                } else if lost.any(Owns::RUN)
                    && self.is_linear(&ty)
                    // Inside `unsafe`, what a raw-holding struct's storage holds is the
                    // `unsafe` code's to free (R-UnsafeScope clause 5, the `raw` monitor).
                    && !(ctx.unsafe_depth > 0
                        && matches!(&ty, Ty::Named(n, ..) if self.idx.raw_holding(n)))
                {
                    self.err(
                        Rule::Linear,
                        span,
                        format!("`discard` runs nothing, and `{x}: {ty}` owns drop glue, a box or a tracked owner it would abandon without its destructor, storage reclaim or release; consume it with a method that destroys them"),
                    );
                } else if self.destr(&ty) == Destr::Destruct {
                    self.err(
                        Rule::Forget,
                        span,
                        format!("`discard` would skip the destructor of destruct type `{ty}`; use `destroy`"),
                    );
                } else if !self.is_linear(&ty) && !has_error(&ty) {
                    // The linear counterpart of `forget`: a `forget` value is forgotten, and a
                    // box would leave its storage without its free⟨r⟩.
                    self.err(
                        Rule::Forget,
                        span,
                        format!("`discard` consumes only a linear value; `{ty}` is not linear: use `destroy`, or `forget` for a `forget` type"),
                    );
                }
                self.consume_local(ctx, flow, id);
                ExprInfo::of(Ty::Unit)
            }
            ExprKind::Forget(x) => {
                if let Some(Binding::Cap(c)) = ctx.lookup(x) {
                    if c.sig.attrs.destr != Destr::Forget {
                        let why = vec![c.cause(Narrowing::Attr(BoundAttr::Forget))];
                        self.err_blamed(
                            Rule::Forget,
                            span,
                            format!("`{x}` is a `{}` handler instance; forgetting it would skip its join", c.sig.key()),
                            Vec::new(),
                            why,
                        );
                    }
                    return ExprInfo::of(Ty::Unit);
                }
                let Some((id, ty)) = self.owned_value(ctx, flow, x, span) else {
                    return ExprInfo::of(Ty::Unit);
                };
                if self.destr(&ty) != Destr::Forget {
                    self.err(
                        Rule::Forget,
                        span,
                        format!("`forget` requires a `forget` type; `{ty}` must be destroyed or consumed"),
                    );
                }
                self.consume_local(ctx, flow, id);
                ExprInfo::of(Ty::Unit)
            }
            ExprKind::Destroy { caps, var } => {
                let held = match ctx.lookup(var) {
                    Some(&Binding::Local(id)) => {
                        Some((ctx.locals[id].ty().clone(), flow.origins(id).clone()))
                    }
                    _ => None,
                };
                let info = self.check_destroy(ctx, flow, caps.as_deref(), var, span);
                // Drop glue may write through what the value holds.
                match &held {
                    Some((ty, origins)) => self.forget_ended(ctx, flow, ty, origins),
                    None => self.forget_unknown_writes(ctx, flow),
                }
                info
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                // Calling it later may write these locals behind any fact about them.
                self.unsettle_writes(ctx, flow, free_writes_of(e));
                let fty = self.closure_ty(ctx, rparams, caps, params, (ret, span));
                let moved = self.moved_captures(ctx, flow, moves, e.id);
                // The names it takes from here (`free_names_of`): the captures it names, which
                // it depends on, and its `move(…)` list's. That list's guards run in the task
                // too (R-Held clause 9).
                let used = free_names_of(e);
                let sig = self.check_closure(
                    ctx,
                    flow,
                    (rparams, &fty),
                    params,
                    (body, &used),
                    span,
                    e.id.item,
                    false,
                    (e.id, &moved),
                );
                // A captured writer the body writes through or aliases is written wherever the
                // closure runs (R-Footprint clause 2).
                for (n, t) in &sig.captured {
                    if let Some(&Binding::Local(id)) = ctx.lookup(n)
                        && !sig.read_only.contains(&id)
                        && self.idx.writes_through(t)
                    {
                        let reached = flow.reach(flow.origins(id));
                        ctx.note_reaches_all(&reached);
                    }
                }
                for &w in &sig.writes {
                    // What it writes of this closure's own captures, it writes when called here.
                    if !w.local().is_some_and(|id| !ctx.locals[id].captured) {
                        ctx.cap_writes.insert(w);
                    }
                }
                for (g, e) in &sig.callbacks {
                    ctx.restrict_callbacks([g], *e);
                }
                for (g, pin) in &sig.pins {
                    ctx.pin_callbacks([g], pin);
                }
                let ty = Ty::Fn(Box::new(fty));
                // Captures are by reference: the closure depends on every outer local it names.
                let mut captured = BTreeSet::new();
                for n in &used {
                    if moves.iter().any(|m| m.name == *n) {
                        continue;
                    }
                    match ctx.lookup(n) {
                        // Its use in the body is W-Move already.
                        Some(Binding::Local(id)) if self.dead(ctx, flow, *id) => {}
                        Some(Binding::Local(id)) => captured.extend([*id]),
                        // A capability it uses: calling it uses the instance (R-Escape).
                        Some(Binding::Cap(c)) => captured.extend(c.node),
                        _ => {}
                    }
                }
                // And `self`, in a clause, `finally` or drop glue: what borrowing each path it
                // names would depend on, the state included.
                if let Some((fields, whole)) = self_named(body) {
                    captured.extend(ctx.self_state);
                    captured.extend(ctx.self_origins(None, whole));
                    for f in &fields {
                        captured.extend(ctx.self_origins(Some(f), false));
                    }
                }
                for &id in &captured {
                    self.check_deps(ctx, flow, id, span);
                }
                // The tasks its body hands over through a capability it captures are held
                // until that `with`'s `finally` wherever the literal runs: this code holds
                // them from the literal on (R-Held clause 6).
                for t in &sig.held {
                    self.hold_task(ctx, flow, t);
                }
                // A moved capture is the task's own: the closure depends on what it borrows
                // and the regions it does not own, not on its local, which the move ends.
                for &(id, m) in &moved {
                    captured.extend(flow.origins(id).iter().copied());
                    captured.extend(self.region_owners(ctx, flow, ctx.locals[id].ty()));
                    let (o, what) = (flow.origins(id).clone(), ctx.locals[id].label());
                    self.moved_ends_reborrows(ctx, flow, (&o, None), || what, m.span);
                    self.move_out(ctx, flow, id, true, m.span);
                }
                ExprInfo {
                    closure: Some(sig),
                    ..ExprInfo::of(ty).with_origins(captured)
                }
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                let site = (callee.as_str(), Some(e.id));
                let mut info = self.check_call(ctx, flow, site, targs, caps, args, span, exp);
                let lent = info.lent.take();
                // A variant literal holds what it is given, at no path of its own. No built-in
                // is named like a variant (W-Name).
                let variant = ctx.lookup(callee).is_none() && self.idx.variant(callee).is_some();
                // A view reserved by the enclosing call lends that exact place, not a fresh
                // result loan that later arguments could end before activation.
                let reserved_view = callee == ArrayOp::ViewMut.name()
                    && ctx
                        .call_args
                        .get(&loans::reserved_operand(e).id)
                        .is_some_and(|u| u.reserved);
                if !variant && !reserved_view {
                    if self.carries_borrow(&info.ty) {
                        self.result_loan(ctx, flow, (e, &info.ty, lent), &mut info.origins);
                    }
                    // A built-in's operand took its loan where it was written.
                    if Builtin::from_name(callee).is_none() {
                        self.kept_operands(ctx, flow, (e, args), &info);
                    }
                }
                info
            }
            ExprKind::Perform { cap, op, args } => {
                let mut info = self.check_perform(ctx, flow, (cap, op, e.id), args, span);
                if self.carries_borrow(&info.ty) {
                    self.result_loan(ctx, flow, (e, &info.ty, None), &mut info.origins);
                }
                self.kept_operands(ctx, flow, (e, args), &info);
                info
            }
            ExprKind::With {
                cap,
                handler,
                handler_span,
                targs,
                caps,
                args,
                body,
            } => {
                let h = (handler.as_str(), *handler_span);
                let info = self.check_with(ctx, flow, cap, h, targs, caps, args, body, span, exp);
                // `finally` and the clauses ran handler code.
                self.forget_unknown_writes(ctx, flow);
                self.with_subjects(ctx, e.id, handler, body);
                info
            }
            ExprKind::Activate { region, body } => {
                let id = ctx.owner_region(region);
                if id.is_some() {
                    self.live_owner(ctx, flow, region, span);
                } else {
                    let msg = format!("`{region}` is not a region owner in scope");
                    self.err(Rule::Name, span, msg);
                }
                ctx.active.push(id.unwrap_or_else(|| region.clone()));
                let r = self.check_block(ctx, flow, body);
                ctx.active.pop();
                r
            }
            ExprKind::OnAbort(x, guard) => self.check_on_abort(ctx, flow, (x, exp), guard, span),
            ExprKind::Resume(k, v) => {
                let mut info = self.check_resume(ctx, flow, k, v, span);
                info.eff.join(self.tail_frame_back(ctx, e));
                info
            }
            ExprKind::Cancel(k) => {
                let cont = self.consume_cont(ctx, flow, k, span);
                // A `linear` op has no A edge at its perform site: its body cannot unwind.
                if let Some((t, Kind::Linear)) = cont {
                    self.err(
                        Rule::Conform,
                        span,
                        format!("`{k}: Cont[{t}, linear]` was captured by a `linear` clause; it must be resumed, never cancelled"),
                    );
                }
                // The cancelled body's cleanup runs on this frame, as a resumed body does, but
                // cannot abort (R-OnAbort): `resume`'s edges without A (R-Edge, R-Migrate).
                let at = Eff {
                    aborts: VecSet::new(),
                    susp: VecSet::new(),
                    ..ctx.resume_eff.clone()
                };
                let what = ("`cancel`", "the cancelled continuation's cleanup");
                let mut eff = self.drive(ctx, flow, &at, span, what);
                let mut taken = ctx.resume_eff.edges_to(|_| true);
                taken.aborts.clear();
                if ctx.resume_eff.diverge {
                    taken.may_diverge(ctx.resume_eff.diverge_why());
                }
                eff.join(taken);
                eff.join(self.tail_frame_back(ctx, e));
                ExprInfo::new(Ty::Unit, eff)
            }
            ExprKind::Abort(v) => {
                let cl = ctx.clause.clone();
                if cl.as_ref().is_none_or(|c| c.kind != Kind::Fallible) {
                    self.err(
                        Rule::Abort,
                        span,
                        "`abort` is used only in `fallible` clauses",
                    );
                }
                let Some(cl) = cl else {
                    return ExprInfo::of(Ty::Error);
                };
                let mut iv = self.check_expr_expected(ctx, flow, v, Some(&cl.with_ty));
                let what = "the `abort` value, which becomes the `with`'s value,";
                let mut eff = std::mem::take(&mut iv.eff);
                if cl.kind == Kind::Fallible {
                    // The value is the `with`'s, which outlives the handler's state and the
                    // frames and regions the abort ends; what the fields borrow it carries there.
                    let tied = BTreeSet::new();
                    let handed = (&iv.ty, &iv.origins, &tied);
                    let none = (OpResult::default(), false);
                    let (got, bad) = self.handed_value(ctx, flow, handed, none, what, v.span);
                    if bad {
                        iv.ty = Ty::Error;
                    }
                    self.abort_tys.push(iv.ty.clone());
                    self.owned_out(&iv.ty, iv.owner, what, v.span);
                    if let Some(h) = self.handed.last_mut() {
                        h.abort.join(got);
                    }
                    // An A edge to the clause's own `with`: everything the clause holds unwinds,
                    // through the guards in force (R-Edge). A closure carries it as its own.
                    let mut here = Eff::default();
                    here.abort(cl.base.outer(), fixed(), true);
                    self.point_check(ctx, flow, (&here, &[]), span, "`abort`");
                    eff.join(here);
                }
                self.expect_ty(&cl.with_ty, &iv.ty, v.span);
                ExprInfo::new(Ty::Never, eff)
            }
            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => self.check_match(ctx, flow, *mode, (scrutinee, arms), (e.id, span), exp),
            ExprKind::Return(v) => self.check_return(ctx, flow, v.as_deref(), span),
            ExprKind::Break(l, v) => self.check_break(ctx, flow, l.as_deref(), v.as_deref(), span),
            ExprKind::Continue(l) => self.check_continue(ctx, flow, l.as_deref(), span),
            ExprKind::Hole(h, ty) => self.check_hole(ctx, flow, h, ty.as_ref(), span, exp),
        }
    }

    /// Marks `e` as in a condition's position, and so the tail of each branch or block it is
    /// (`Cond`).
    fn mark_cond(&mut self, e: &Expr) {
        if !self.conds.insert(e.id) {
            return;
        }
        let blocks: &[&Block] = match &e.kind {
            ExprKind::If(_, t, f) => &[t, f],
            ExprKind::Block(b)
            | ExprKind::Shield(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b) => &[b],
            _ => &[],
        };
        for b in blocks {
            if let Some(t) = &b.tail {
                self.mark_cond(t);
            }
        }
    }

    /// W-Hole: `?h` types as its written type, or as anything (`Ty::Error`) without one, and
    /// takes no edge. Its notes are what this check holds there, one fact each: the expected
    /// type, Δ, and the live values still owed consumption or destruction, each type and
    /// capability spelled as Core W writes it and as the surface does (`Note::surface`).
    fn check_hole(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        h: &str,
        written: Option<&(Ty, Span)>,
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let ty = (written.and_then(|(t, s)| self.written_ty(ctx, t, *s))).unwrap_or(Ty::Error);
        let note = |span: Span, msg: String, surface: String| Note {
            span,
            msg,
            surface: Some(surface),
        };
        let mut notes = Vec::new();
        let expected = match (&ty, written) {
            (Ty::Error, None) => exp,
            (t, _) => Some(t),
        };
        if let Some(t) = expected.filter(|t| !has_error(t)) {
            let surface = format!("expected type: {}", SurfaceTy(t));
            notes.push(note(span, format!("expected type: {t}"), surface));
        }
        let mut caps: Vec<(&str, &CapInfo)> = Vec::new();
        for (n, b) in ctx.scopes.iter().flatten() {
            if let Binding::Cap(c) = b {
                caps.retain(|(m, _)| m != n);
                caps.push((n, c));
            }
        }
        for (n, c) in caps {
            let region = match c.sig.region.as_deref() {
                None | Some(AMBIENT) => String::new(),
                Some(r) => format!("[{r}]"),
            };
            let msg = format!("capability in scope: {n}: {}{region}", c.sig.key());
            let atom = |args: &[Ty]| {
                SurfaceAtom(&c.sig.effect, args.iter(), c.sig.region.as_deref()).to_string()
            };
            // A trait's capability is the bound the surface writes, `T: Tr<…>`.
            let surface = match c.sig.args.split_first() {
                Some((this, rest)) if self.idx.is_trait_effect(&c.sig.effect) => {
                    format!("capability in scope: {}: {}", SurfaceTy(this), atom(rest))
                }
                _ => format!("capability in scope: {n}: {}", atom(&c.sig.args)),
            };
            notes.push(note(span, msg, surface));
        }
        for id in self.live(ctx, flow) {
            let l = &ctx.locals[id];
            let value = matches!(
                l.kind,
                LocalKind::Var(_) | LocalKind::SelfField { .. } | LocalKind::Pending
            );
            if !value || !self.owes(l) {
                continue;
            }
            let what = if self.local_is_linear(l) {
                "live linear value"
            } else {
                "live value needing drop"
            };
            if let Some(span) = l.decl {
                let (name, ty) = (l.label(), l.ty());
                let surface = format!("{what}: {name}: {}", SurfaceTy(ty));
                notes.push(note(span, format!("{what}: {name}: {ty}"), surface));
            }
        }
        self.err_noted(
            Rule::Hole,
            span,
            format!("`?{h}` is an unfilled hole"),
            notes,
        );
        ExprInfo::of(ty)
    }

    pub(super) fn check_var(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        x: &str,
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        match ctx.lookup(x) {
            Some(&Binding::Local(id)) => {
                let l = &ctx.locals[id];
                self.check_deps(ctx, flow, id, span);
                // An `&out` borrow handed on before `*p` is complete would let its receiver read it.
                if ctx.unset_out(flow, id).is_some() {
                    let msg = format!("`{x}` is read before it is initialised");
                    self.err(Rule::Init, span, msg);
                    return ExprInfo::of(l.ty().clone());
                }
                let holds = self.use_local(ctx, flow, id, true, span);
                if flow.uninit.contains_key(&id) {
                    return ExprInfo::of(l.ty().clone());
                }
                if !self.local_is_copy(l) {
                    self.move_out(ctx, flow, id, holds, span);
                }
                let l = &ctx.locals[id];
                ExprInfo {
                    closure: l.closure.clone(),
                    exposed: l.exposed,
                    owner: match flow.owner(id) {
                        // Naming the binder reads the own continuation, but a value of it is a copy:
                        // only the name `slot_submit` and `resume` take directly is the own one.
                        Owner::OwnCont => Owner::Own,
                        owner => owner,
                    },
                    ..ExprInfo::of(l.ty().clone()).with_origins(flow.origins(id).clone())
                }
            }
            Some(Binding::Cap(c)) => {
                let (rule, msg) = if c.sig.attrs.fix {
                    let e = c.sig.key();
                    let msg =
                        format!("`{x}` is a `fix` `{e}` instance (a nursery); it cannot be moved");
                    (Rule::NoMove, msg)
                } else {
                    let msg = format!(
                        "capability `{x}` is second-class; it is passed only in `[…]` lists"
                    );
                    (Rule::Cap, msg)
                };
                self.err(rule, span, msg);
                ExprInfo::of(Ty::Error)
            }
            Some(Binding::Region(_)) | None if self.idx.variant(x).is_some() => {
                self.check_variant_lit(ctx, flow, x, &[], &[], &[], None, exp, true, span)
            }
            Some(Binding::Region(_)) | None => {
                self.err(Rule::Name, span, format!("`{x}` is not in scope"));
                ExprInfo::of(Ty::Error)
            }
        }
    }

    /// `placed` is the destination region of `new` and `alloc_ref`. Otherwise the first
    /// home-relative field fixes the home, and every other one must agree (R-Home); until one
    /// does, each is expected at the home `exp` expects (clause 10).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_struct_lit(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        n: &str,
        targs: &[(Ty, Span)],
        fields: &[FieldInit],
        placed: Option<&str>,
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        self.raw_struct_lit(ctx, n, span);
        let Some(s) = self.idx.struct_decl(n) else {
            self.err(Rule::Name, span, format!("unknown struct `{n}`"));
            return ExprInfo::of(Ty::Error);
        };
        let mut acc = Payload::default();
        let mut home = placed.map(str::to_string);
        let hint = expected_home(n, exp);
        // A surplus field reports itself (W-Name); only a missing one is W-Arity.
        let given: HashSet<&str> = fields.iter().map(|f| f.name.as_str()).collect();
        if let Some(d) = (s.fields.iter()).find(|d| !given.contains(d.name.as_str())) {
            self.err(
                Rule::Arity,
                span,
                format!("this `{n}` literal does not give field `{}`", d.name),
            );
        }
        let mut seen = HashSet::new();
        for fi in fields {
            if !seen.insert(fi.name.as_str()) {
                self.err(
                    Rule::Name,
                    fi.span,
                    format!("field `{}` is given twice", fi.name),
                );
            }
        }
        // Each declared field's type by name, the first of a name as a search would find it.
        let mut declared: HashMap<&str, &Ty> = HashMap::new();
        for d in &s.fields {
            declared.entry(d.name.as_str()).or_insert(&d.ty);
        }
        if n.starts_with(crate::syntax::CLOSURE_STRUCT) {
            let borrows = fields
                .iter()
                .filter(|f| matches!(f.value.kind, ExprKind::Borrow(..)));
            self.closure_captures.extend(borrows.map(|f| f.value.id));
        }
        let mark = ctx.pending.len();
        let sub = self.literal_subst(ctx, &s.tparams, targs);
        let mut parts = Vec::new();
        for fi in fields {
            let (f, x) = (&fi.name, &fi.value);
            let dty = declared.get(f.as_str()).copied();
            let at = PayloadAt::Field { lit: n, field: f };
            let (from, others) = (ctx.pending.len(), std::mem::take(&mut acc.origins));
            self.check_payload(ctx, flow, x, dty, &sub, (&mut home, hint), &mut acc, at);
            parts.push((f.clone(), from..ctx.pending.len(), acc.origins.clone()));
            acc.origins.extend(others);
            if dty.is_none() {
                self.err(Rule::Name, fi.span, format!("`{n}` has no field `{f}`"));
            }
        }
        // What each field came to hold, once all are evaluated.
        if let Some(first) = fields.first()
            && parts.iter().filter(|(_, _, o)| !o.is_empty()).count() > 1
        {
            let parts = parts.into_iter().map(|(f, held, mut o)| {
                let ids = &ctx.pending[held];
                o.extend(ids.iter().flat_map(|&id| flow.origins(id)));
                let muts = ids
                    .iter()
                    .any(|&id| self.has_mut_borrow(ctx.locals[id].ty()));
                super::factstate::Part {
                    field: f,
                    held: o,
                    muts,
                }
            });
            let parts = parts.collect();
            ctx.literals.insert(first.value.id, parts);
        }
        let lit = (n, &s.tparams[..]);
        self.finish_literal(ctx, flow, mark, acc, lit, targs, home, Some(fields), span)
    }

    /// `[e1, …, en]` (R-Array): each operand moved into its element in order, held while the
    /// later ones run as a struct literal's fields are; the element type is the expected one,
    /// else the first operand's that is not `!`, which every other operand must have. An
    /// expected type naming `home` is a payload's, whose home the first operand may yet fix as
    /// a boxed payload does (R-Home clause 10): it gives the element type up to its regions.
    fn check_array_lit(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        es: &[Expr],
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        if es.is_empty() {
            let msg = "an array literal has at least one element: write `array_empty<T>()`";
            self.err(Rule::Type, span, msg);
            return ExprInfo::of(Ty::Error);
        }
        let mut elem = match exp {
            Some(Ty::Array(_, t)) => Some((**t).clone()),
            _ => None,
        };
        let mark = ctx.pending.len();
        let mut acc = Payload::default();
        let mut fixed = false;
        for (i, x) in es.iter().enumerate() {
            let info = self.check_expr_expected(ctx, flow, x, elem.as_ref());
            ctx.hold(
                flow,
                &info,
                || format!("element {i} of an array literal"),
                x.span,
            );
            acc.eff.join(info.eff);
            acc.origins.extend(info.origins);
            acc.value_gets.extend(info.value_gets);
            if self.owns_cont(&info.ty) {
                acc.owner = acc.owner.join(info.owner);
            }
            // Only the first operand that makes a value may give an open `home` its region.
            let opens = !fixed
                && elem.as_ref().is_some_and(|t| {
                    mentions_home(t)
                        && !admits(t, &info.ty)
                        && t.erase_regions() == info.ty.erase_regions()
                });
            fixed |= info.ty != Ty::Never;
            match &elem {
                Some(t) if !opens => self.expect_ty(t, &info.ty, x.span),
                None if info.ty == Ty::Never => {}
                _ => elem = Some(info.ty),
            }
        }
        let Payload {
            eff,
            mut origins,
            value_gets,
            owner,
        } = acc;
        origins.extend(ctx.held_origins(flow, mark));
        ctx.release(flow, mark);
        let met = self.held_beside(
            (ctx, flow),
            (None, &[]),
            &origins,
            || "this array".into(),
            span,
        );
        origins.retain(|o| !met.contains(o));
        let t = elem.unwrap_or(Ty::Never);
        let ty = Ty::Array(Len::Lit(es.len() as u64), Box::new(t));
        self.check_ty_wf_in(&ty, Some(ctx), span);
        ExprInfo {
            value_gets,
            owner,
            ..ExprInfo::new(ty, eff).with_origins(origins)
        }
    }

    /// The end of a struct or variant literal of type `name` with parameters `tparams`: what
    /// its payload `acc` holds while pending, a struct's invariant over its `fields`, and its
    /// type at `home`.
    #[allow(clippy::too_many_arguments)]
    fn finish_literal(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        mark: usize,
        acc: Payload,
        (name, tparams): (&str, &[TypeParam]),
        targs: &[(Ty, Span)],
        home: Option<String>,
        fields: Option<&[FieldInit]>,
        span: Span,
    ) -> ExprInfo {
        let Payload {
            eff,
            mut origins,
            value_gets,
            owner,
        } = acc;
        origins.extend(ctx.held_origins(flow, mark));
        ctx.release(flow, mark);
        if let Some(fields) = fields {
            self.check_invariant_literal(ctx, flow, name, fields, span);
        }
        let closure = name.starts_with(crate::syntax::CLOSURE_STRUCT);
        let what = || {
            if closure {
                "this closure"
            } else {
                "this value"
            }
            .into()
        };
        let met = self.held_beside((ctx, flow), (None, &[]), &origins, what, span);
        origins.retain(|o| !met.contains(o));
        // An unplaced literal none of whose payloads gave a home, and whose position expects
        // no home of its type, is in the ambient region (R-Home clause 10).
        let home = home.unwrap_or_else(|| self.ambient_reg().to_string());
        let checked_args = self
            .check_type_args(ctx, &format!("`{name}`"), tparams, targs, None, span)
            .unwrap_or_else(|| {
                targs
                    .iter()
                    .map(|(t, _)| self.resolve_regions(ctx, t))
                    .collect()
            });
        ExprInfo {
            value_gets,
            owner,
            ..ExprInfo::new(self.idx.struct_ty_args(name, &home, checked_args), eff)
                .with_origins(origins)
        }
    }

    /// The substitution a literal of a type with parameters `tparams` applies to its declared
    /// payload types: `targs` instantiate the type parameters, regions resolved here.
    fn literal_subst(
        &self,
        ctx: &Ctx,
        tparams: &[TypeParam],
        targs: &[(Ty, Span)],
    ) -> Vec<(String, Ty)> {
        (TypeParam::types(tparams))
            .zip(targs)
            .map(|(tp, (ta, _))| (tp.name.clone(), self.resolve_regions(ctx, ta)))
            .collect()
    }

    /// One payload value `x` of a struct or variant literal, against its declared type `dty`
    /// (`None` when the type has no such payload) under `sub`. A home-relative payload places
    /// its value in the literal's `home` (R-Home 9), and the first one's region becomes that
    /// home when none is given; until then it is expected at `hint`, the home the literal's
    /// position expects (clause 10). What the value does and holds joins `acc`.
    #[allow(clippy::too_many_arguments)]
    fn check_payload(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        x: &Expr,
        dty: Option<&Ty>,
        sub: &[(String, Ty)],
        (home, hint): (&mut Option<String>, Option<&str>),
        acc: &mut Payload,
        at: PayloadAt<'_>,
    ) {
        let homed = dty.is_some_and(mentions_home);
        let declared = dty.map(|d| d.subst_ty(sub));
        let in_home = |t: &Ty, home: Option<&str>| match home {
            Some(h) => t.subst_region(HOME, h),
            None => t.clone(),
        };
        let expected = (declared.as_ref()).map(|d| in_home(d, home.as_deref().or(hint)));
        let place_in = home.as_deref().filter(|_| homed);
        let info = self.check_expr_full(ctx, flow, x, place_in, expected.as_ref());
        ctx.hold(flow, &info, || at.hold(), x.span);
        acc.eff.join(info.eff);
        acc.origins.extend(info.origins);
        acc.value_gets.extend(info.value_gets);
        let t = info.ty;
        if self.owns_cont(&t) {
            acc.owner = acc.owner.join(info.owner);
        }
        if matches!(t, Ty::Fn(..)) && info.closure.is_none() {
            let site = match at {
                PayloadAt::Field { lit, field } => (self.idx.struct_decl(lit))
                    .and_then(|s| s.fields.iter().find(|d| d.name == field))
                    .map(|d| d.ty_span),
                PayloadAt::Arg { .. } => None,
            };
            self.err_dyn(Rule::FnValue, x.span, at.fn_value(), site);
        }
        // A stored callback's capture set is part of what the value's drop glue may reach.
        if let Some(c) = info.closure {
            acc.value_gets.extend(c.eff.gets.iter().cloned());
        }
        let Some(declared) = declared else { return };
        // An owned struct's owner field owns the literal's home (R-Home clause 15): an owner
        // local brings its region, its brand, and a new owner opens a fresh one.
        if let (Some(Ty::Owner(..)), PayloadAt::Field { lit, .. }) = (dty, at)
            && self.idx.owned(lit)
        {
            let r = match &x.kind {
                ExprKind::Var(_) => t.owner_brand().map(str::to_string),
                _ if owner_new(x) => Some(self.fresh_region_id(at.name()).name().to_string()),
                _ => None,
            };
            match (r, home.as_deref()) {
                (None, _) => {
                    let msg = format!(
                        "owner field `{}` takes an owner local or a new owner (`pool[c]()`), whose region becomes the value's home",
                        at.name()
                    );
                    self.err(Rule::Home, x.span, msg);
                }
                (Some(r), Some(h)) if h != r => {
                    let h = h.to_string();
                    self.home_mismatch(at.name(), &t, &r, &h, x.span);
                    return;
                }
                (Some(r), _) => *home = Some(r),
            }
            let want = in_home(&declared, home.as_deref());
            self.expect_ty(&want, &super::opened(&want, &t), x.span);
            return;
        }
        let mut regions = Vec::new();
        t.regions(&mut regions);
        if homed && let Some(r) = regions.first() {
            if let Some(h) = home.as_deref()
                && h != r
            {
                let h = h.to_string();
                self.home_mismatch(at.name(), &t, r, &h, x.span);
                return;
            }
            home.get_or_insert_with(|| r.clone());
        }
        let want = in_home(&declared, home.as_deref());
        self.expect_ty(&want, &t, x.span);
    }

    /// The value operands `args` of built-in `name`, the one way a built-in checks them: each
    /// against the type `hint` gives it from those before, held while the later ones run, as a
    /// call holds its arguments; then what each reaches once all have run is checked at the
    /// built-in, `span` (R-Escape: a later operand may have moved, destroyed or reshaped what an
    /// earlier one depends on, decision 3887). Each operand comes back with those origins and
    /// the type it was expected to have, and every one's effects joined, the first's included
    /// (hole 3902).
    pub(super) fn check_operands(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (name, args): (impl std::fmt::Display, &[Expr]),
        mut hint: impl FnMut(&mut Self, usize, &[ExprInfo]) -> Option<Ty>,
        span: Span,
    ) -> Operands {
        let mark = ctx.pending.len();
        let mut ops = Operands {
            infos: Vec::with_capacity(args.len()),
            exps: Vec::with_capacity(args.len()),
            eff: Eff::default(),
        };
        let mut held = Vec::with_capacity(args.len());
        let marks = ctx.reserve_operands(args);
        for (i, a) in args.iter().enumerate() {
            let exp = hint(self, i, &ops.infos);
            let info = self.check_expr_expected(ctx, flow, a, exp.as_ref());
            let at = ctx.pending.len();
            ctx.hold(
                flow,
                &info,
                || format!("argument {} of {name}", i + 1),
                a.span,
            );
            held.push(ctx.pending.get(at).copied());
            ops.infos.push(info);
            ops.exps.push(exp);
        }
        ctx.unreserve(marks);
        for (info, p) in ops.infos.iter_mut().zip(&held) {
            if let Some(p) = p {
                info.origins.clone_from(flow.origins(*p));
            }
            ops.eff.join(std::mem::take(&mut info.eff));
        }
        ctx.release(flow, mark);
        for (i, info) in ops.infos.iter().enumerate() {
            self.check_value_deps(ctx, flow, &info.ty, &info.origins, i + 1, span);
            self.note_operand(ctx, flow, (&args[i], &info.ty, &info.origins));
        }
        ops
    }

    /// The allocation `new`, `rc`, `alloc_raw` or `dyn` makes through `got[0]`, a perform of its
    /// `alloc` (`op_eff`, `enter_op`), for the evaluated value `v` (`()` for `alloc_raw`'s
    /// slots), which is its own operand (`own_operand`).
    pub(super) fn check_allocation(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        got: &[CapInfo],
        v: &ExprInfo,
        what: &str,
        span: Span,
    ) -> Eff {
        let mut here = self.enter_op(ctx, flow, &got[0], "alloc", span);
        let held = format!("the value {what} allocates for");
        self.owning_point(
            ctx,
            flow,
            &mut here,
            (Some((v, &held)), &[]),
            span,
            &format!("`{what}`"),
        );
        here
    }

    /// An op whose A edge follows its operands, at its point `here`: it owns the value `owned`
    /// makes (`own_operand`), held until the op takes it, and is handed `handed` besides; its
    /// run-order effects are one point's (`run_point`), and its destruction of the value where it
    /// aborts joins `here`.
    pub(super) fn owning_point(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        here: &mut Eff,
        (owned, handed): (Option<(&ExprInfo, &str)>, &[BTreeSet<usize>]),
        span: Span,
        what: &str,
    ) {
        let (mark, destroy) = match owned {
            Some((v, held)) => self.own_operand(ctx, flow, here, v, held, span),
            None => (ctx.pending.len(), Eff::default()),
        };
        // A value held pending is no argument: the op takes it from the pending set.
        let with_v: Vec<_>;
        let handed = match owned.filter(|_| mark == ctx.pending.len()) {
            Some((v, _)) => {
                with_v = handed.iter().chain([&v.origins]).cloned().collect();
                &with_v[..]
            }
            None => handed,
        };
        let u = Use {
            entry: Some(&*here),
            handed,
            met: Met::Untyped,
        };
        let loans = self.run_point(ctx, flow, (&*here, u), span, what);
        here.loans.join(loans);
        ctx.release(flow, mark);
        here.join(destroy);
    }

    /// The value `v` an op owns at its own A edge `here` (R-Edge clause 11), as a callee owns its
    /// arguments: where the op aborts it destroys `v`, so the destruction is checked there and
    /// each failure also needs that edge (R-Bound), as `destroy` is: releasing an owner `v` is or
    /// holds runs its backings at the op (`enter_backings`, R-Owner clause 5). A linear value has
    /// no destructor: it is held pending, unguardable. Returns the mark `release` takes and the
    /// destruction's effect.
    pub(super) fn own_operand(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        here: &Eff,
        v: &ExprInfo,
        held: &str,
        span: Span,
    ) -> (usize, Eff) {
        if self.is_linear(&v.ty) {
            return (ctx.hold(flow, v, || held.into(), span), Eff::default());
        }
        let mut destroy = Eff::default();
        if here.edges().a && self.must_destroy(&v.ty) {
            let why = here.aborts_why(|_| true);
            let var = format!("<{held}>");
            let how = format!("the abort's destruction of {held}");
            let (ty, origins) = (v.ty.clone(), v.origins.clone());
            // The destruction runs on the abort's path, which carries its value (R-Edge
            // clause 2): it is pending there, and may not move unless it is portable.
            let mut carried = InFlight::default();
            for &t in &here.aborts {
                let at = here.aborts_why(|l| l == t);
                carried.join(self.in_flight(ctx, flow, (here, t), &at, span));
            }
            let mark = self.hold_carried(ctx, flow, &carried);
            destroy = self.under(why, |me| {
                (me.destroy_here(ctx, flow, None, (&ty, origins), (&var, &how), span)).eff
            });
            ctx.release(flow, mark);
            self.carried_unknown(ctx, &carried, &destroy, (&how, span), span);
        }
        (ctx.pending.len(), destroy)
    }

    /// A local a whole-value assignment may re-initialise after a move: a non-copy variable, or
    /// a non-copy field of an owned `self`.
    pub(super) fn reinitialisable(&self, ctx: &Ctx, id: usize) -> bool {
        let l = &ctx.locals[id];
        matches!(l.kind, LocalKind::Var(_) | LocalKind::SelfField { .. }) && !self.local_is_copy(l)
    }

    /// A moved-from local or `self` field gets a new value, not its old one back: what depended
    /// on the old one (a borrow, a task holding it) stays dead
    /// (R-Escape).
    fn renew(&mut self, ctx: &mut Ctx, flow: &mut Flow, id: usize) {
        if flow.get(id) || !self.reinitialisable(ctx, id) {
            return;
        }
        self.renew_node(ctx, flow, id);
    }

    /// The site of a run of the loop with body `b` (`LoopSite`), counted in the enclosing
    /// loop's current pass.
    fn loop_site(&mut self, b: &Block) -> LoopSite {
        let body = b.id;
        match self.loop_frames.last_mut() {
            Some(f) => {
                let n = f.entered.entry(body).or_default();
                let mut site = f.site.clone();
                site.push((body, *n));
                *n += 1;
                site
            }
            None => vec![(body, 0)],
        }
    }

    /// One more pass of the loop fixpoint at `span`, which fails loudly past `LOOP_PASSES`.
    fn loop_pass(&mut self, span: Span) {
        self.loop_passes += 1;
        assert!(
            within_passes(self.loop_passes, LOOP_PASSES),
            "internal checker error: the loop at {span:?} reaches no fixpoint in {LOOP_PASSES} passes of its outermost loop (an analysis is not monotone)"
        );
    }

    /// A `loop` runs its body from the state it is entered in, with the origins of every
    /// iteration's back edge joined in until they are stable; only that last run reports. The
    /// iteration may start higher, from the fixpoint of this loop's run in the previous pass
    /// of an enclosing loop (`HeadState::warm`), and reaches the same fixpoint. An
    /// outer value the body consumes, or owes again at the back edge, is reported at the loop:
    /// the next iteration would use it again (W-Move) or overwrite or leak it (R-Linear,
    /// W-ExplicitDrop). A `bounded` loop (a field loop, W-FieldLoop clause 3) also ends after
    /// any iteration, on the back edge's flow, and does not diverge.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_loop(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        label: Option<&str>,
        b: &Block,
        exp: Option<&Ty>,
        span: Span,
        shape: LoopShape<'_>,
    ) -> ExprInfo {
        let bounded = !matches!(shape, LoopShape::Loop);
        // An outer local the body re-initialises, and outer storage it may borrow into the
        // payload of, get their generation nodes before the loop, so the back edge can carry
        // them. `outer` is the locals in scope at the entry: no local the body declares, nor a
        // run it hands over in an outer scope (`Carried`), is among them.
        let outer: Vec<usize> = ctx.in_scope().collect();
        for &id in &outer {
            if self.reinitialisable(ctx, id) {
                ctx.generation(id);
            }
        }
        self.shape_nodes(ctx);
        let binder = match &shape {
            LoopShape::Counted(c) => Some(c.var.as_str()),
            _ => None,
        };
        self.loan_nodes(ctx, b, binder);
        let mut exprs = HashSet::new();
        walk::walk_block(b, &mut |e| _ = exprs.insert(e.id));
        let my_level = ctx.level;
        // No exit targets a reflected literal (W-FieldLoop clause 3).
        let lit = matches!(shape, LoopShape::Lit { .. });
        if !lit {
            ctx.loops.push(LoopTarget {
                label: label.map(str::to_string),
                level: my_level,
                scope_depth: ctx.scopes.len(),
                par: ctx.beside.par.clone(),
                expected: exp.cloned(),
            });
        }
        ctx.level = ctx.level.inner();
        let body_level = ctx.level;
        let mut n0 = ctx.locals.len();
        // A pass that is not the last is undone (`Ctx::undo_pass`), but the deferred runs it
        // declared in an outer scope run beside every later iteration: the next pass starts
        // holding them (`Carried`).
        let mut pass = ctx.pass_mark(n0);
        let outer_lens: Vec<usize> = ctx.scopes.iter().map(|s| s.len()).collect();
        let mut carried: Vec<Carried> = Vec::new();
        let region_names = self.region_names.clone();
        let mut head = flow.clone();
        // Inner capabilities get fresh uids per iteration, so only outer ones reach a fixpoint.
        let outer_caps: BTreeSet<usize> = (ctx.scopes.iter().flatten())
            .filter_map(|(_, b)| match b {
                Binding::Cap(c) => Some(c.uid),
                _ => None,
            })
            .collect();
        // The run of this loop in the previous pass of an enclosing loop, entered in a state at
        // or below this one, reached a fixpoint at or below this run's: iterating from it skips
        // the passes that would reach it again (decision 564), so nested loops cost
        // passes polynomial in their depth, not exponential. An outermost loop is run by no
        // enclosing pass, so it keeps no run.
        let site = self.loop_site(b);
        if self.loop_frames.is_empty() {
            self.loop_passes = 0;
        }
        let nested = !self.loop_frames.is_empty();
        let entry_of = |ctx: &Ctx, head: &Flow, n0: usize| {
            nested.then(|| {
                let locals: Vec<(String, LocalKind, Ty)> = (ctx.locals.iter().take(n0))
                    .map(|l| (l.name.clone(), l.kind, l.ty().clone()))
                    .collect();
                (locals, HeadState::of(ctx, head, n0))
            })
        };
        let mut kept = entry_of(ctx, &head, n0);
        let mut warm = match (&kept, self.loop_runs.get(&site)) {
            (Some((locals, entry)), Some(run))
                if run.locals == *locals && run.entry.below(entry) =>
            {
                run.head.warm(ctx, &mut head, n0, &outer_caps)
            }
            _ => false,
        };
        // What the head's facts are drawn from (`Facts::widen_from`): the entry's, or, where no
        // run enters the loop, those of the first head a run reaches.
        let mut drawn = flow.facts.clone();
        self.loop_frames.push(LoopFrame {
            site,
            entered: HashMap::new(),
        });
        // The loan nodes a pass found the loop to need besides, which it makes before it and
        // runs again from its entry.
        let mut made = Vec::new();
        loop {
            // What the passes before this one took it holds apart from what it takes
            // (`Ctx::last_pass`).
            let sites = ctx.body_loans(&exprs);
            made.extend(ctx.last_pass_wanted(&head, &sites));
            if !made.is_empty() {
                ctx.level = my_level;
                self.made_loan_nodes(ctx, std::mem::take(&mut made));
                ctx.level = body_level;
                n0 = ctx.locals.len();
                pass = ctx.pass_mark(n0);
                carried.clear();
                head = flow.clone();
                drawn = flow.facts.clone();
                kept = entry_of(ctx, &head, n0);
                warm = false;
                continue;
            }
            self.loop_pass(span);
            if drawn.is_infeasible() {
                drawn = head.facts.clone();
            }
            if let Some(f) = self.loop_frames.last_mut() {
                f.entered.clear();
            }
            let mark = self.diags.len();
            let trial_mark = self.trial;
            let probe_mark = self.probe.as_ref().map(|p| p.mark());
            let mut back = head.clone();
            // Entry `i` is local `n0 + i`: a pass starts on the loop's outer locals alone.
            debug_assert_eq!(ctx.locals.len(), n0);
            ctx.last_pass(&mut back, &sites);
            Carried::declare(ctx, &mut back, &carried);
            // The loans of the nodes before the loop are head state no pass undoes (decision
            // 688): a pass that grows them is not stable, or the reporting pass would read
            // loans that depend on how many passes ran.
            let loans_in = HeadState::loans(ctx, n0);
            let mut body = match &shape {
                LoopShape::Counted(c) => self.counted_pass(ctx, &mut back, c, b),
                _ => self.check_block(ctx, &mut back, b),
            };
            // Each iteration drops the body's value: it is a statement value, dropped at the
            // back edge, where the body's names are live for the next iteration. A literal's
            // field value joins its ghost instead: the literal holds it.
            if let (false, LoopShape::Lit { ghost, want }) = (back.dead, &shape) {
                let at = b.tail.as_ref().map_or(b.end, |t| t.span);
                if body.ty != Ty::Never {
                    self.expect_ty(want, &body.ty, at);
                }
                let mut held = back.origins(*ghost).clone();
                held.extend(body.origins.iter().copied());
                back.set_origins(&ctx.locals, *ghost, held);
            } else if !back.dead {
                let at = match &b.tail {
                    Some(t) => (Some(Point::At(t.id)), t.span),
                    None => (Some(Point::End(b.id)), b.end),
                };
                let held = (&body.ty, &body.origins);
                Liveness::push(&mut ctx.live, self.live.after_block(b));
                let released = self.dropped_value(ctx, &mut back, held, at);
                ctx.live.pop();
                body.eff.join(released);
            }
            if let Some((cont_flow, _)) = back.exits.remove(&(my_level, true)) {
                self.absorb(ctx, &mut back, cont_flow, span);
            }
            let carried_grew = Carried::collect(ctx, &back, n0, &outer_lens, &mut carried);
            ctx.widen_iteration_elements(&mut back, n0);
            let mut eff = body.eff;
            let field = matches!(shape, LoopShape::Field);
            let (next, grew) =
                self.head_join(ctx, (&drawn, &head), &back, (n0, &outer_caps, field), span);
            let grew = grew || HeadState::loans(ctx, n0) != loans_in || carried_grew;
            let stable = !grew;
            // A read the pass found copying an `&mut` whose loan node `loan_nodes` did not make
            // made it in the pass: the loop makes it with the others and runs again from its
            // entry, so the back edge can carry that loan as every other.
            made = ctx.loan_sites_made(b, n0);
            // A pass that leaves on every path ends the loop on the head it ran from: one from a
            // previous run's fixpoint is redone from the entry state.
            let restart = warm && back.dead;
            if made.is_empty() && (back.dead || stable) && !restart {
                let frame = self.loop_frames.pop().expect("the loop's frame");
                match kept {
                    Some((locals, entry)) => {
                        let head = HeadState::of(ctx, &head, n0);
                        let run = LoopRun {
                            locals,
                            entry,
                            head,
                        };
                        self.loop_runs.insert(frame.site, run);
                    }
                    None => self.loop_runs.clear(),
                }
                if !back.dead {
                    self.loop_head_owned(ctx, flow, &back, n0, span);
                    self.iteration_end(ctx, &back, n0, b.end);
                    ctx.carry_deferred(&mut back, n0);
                }
                ctx.level = my_level;
                if !lit {
                    ctx.loops.pop();
                }
                if !bounded && walk::comes_round(label, b) {
                    eff.may_diverge(fixed());
                }
                let mut value = ValueJoin::new(eff);
                let broken = back.exits.remove(&(my_level, false));
                // A bounded loop may run no iteration: it ends on its entry's flow joined with its
                // back edge's, with what the iterations recorded leaving, and every component
                // joins as at any join (R-Init clause 3): a local an iteration initialises whole
                // or field by field, or owns again after a move, is uninitialised or moved out on
                // the path that ran none. Ownership `loop_head_owned` already reported differing
                // where the loop owes the local is the back edge's, so the join reports it once.
                *flow = match bounded {
                    true => {
                        let mut none = Flow {
                            aborted: Shared::default(),
                            unwinding: Shared::default(),
                            exits: Shared::default(),
                            ..std::mem::take(flow)
                        };
                        if !back.dead {
                            for &id in &outer {
                                if self.owes(&ctx.locals[id]) {
                                    none.set(id, back.get(id));
                                }
                            }
                        }
                        // A counted loop runs no iteration where its range is empty.
                        if let LoopShape::Counted(c) = &shape {
                            let (lo, hi) = (
                                factstate::Affine::local(c.lo),
                                factstate::Affine::local(c.hi),
                            );
                            none.facts.assume(match c.inclusive {
                                true => factstate::Atom::Lt(hi, lo),
                                false => factstate::Atom::Le(hi, lo),
                            });
                        }
                        self.merge(ctx, none, back, span)
                    }
                    false => back,
                };
                // A `loop` no `break` leaves ends its path there (R-Escape clause 13); one a
                // `break` leaves goes on from the `break`s.
                if !bounded && broken.is_none() {
                    self.path_dies(ctx, flow, span);
                }
                flow.dead = !bounded || flow.dead;
                if let Some((mut brk_flow, vals)) = broken {
                    brk_flow.aborted = std::mem::take(&mut flow.aborted);
                    brk_flow.unwinding = std::mem::take(&mut flow.unwinding);
                    brk_flow.exits = std::mem::take(&mut flow.exits);
                    (brk_flow.facts).retain_locals(&ctx.fields.borrow(), |id| id < n0);
                    *flow = match flow.dead {
                        true => brk_flow,
                        false => {
                            let ended = std::mem::take(flow);
                            self.merge(ctx, ended, brk_flow, span)
                        }
                    };
                    for v in vals {
                        let info = ExprInfo {
                            origins: v.origins,
                            value_gets: v.value_gets,
                            owner: v.owner,
                            ..ExprInfo::of(v.ty)
                        };
                        self.join_value(&mut value, info, "`break` values", v.val_span);
                    }
                }
                return value.finish();
            }
            // Not the last run: what it reported and declared does not count.
            for d in self.diags.drain(mark..) {
                self.seen.remove(&(d.rule, d.span, d.msg));
            }
            self.loan_reports.retain(|_, r| r.diag < mark);
            self.trial = trial_mark;
            if let (Some(p), Some(m)) = (&mut self.probe, probe_mark) {
                p.rollback(m);
            }
            ctx.undo_pass(&pass);
            self.region_names.clone_from(&region_names);
            if !made.is_empty() {
                continue;
            }
            if restart {
                head = flow.clone();
                drawn = flow.facts.clone();
                warm = false;
                continue;
            }
            head = next;
        }
    }

    /// A pass's back edge `back` joined into loop head `head`, whose facts are drawn from
    /// `drawn` (`Facts::widen_from`), over the locals declared before the loop (the first `n0`;
    /// the body's are rolled back with each pass and their ids reused), and whether the head
    /// grew. It names every field of `Flow`, so a component added there needs its head join here
    /// (decision 688's class: a head missing a component).
    fn head_join(
        &mut self,
        ctx: &Ctx,
        (drawn, head): (&factstate::Facts, &Flow),
        back: &Flow,
        (n0, outer_caps, fields): (usize, &BTreeSet<usize>, bool),
        span: Span,
    ) -> (Flow, bool) {
        let Flow {
            // Ownership must agree at entry and back edge (decision 59): `loop_head_owned`
            // checks the last pass. An owner the body stored may be left there for the next
            // iteration to release, which is no disagreement (below).
            owned,
            maybe: _,
            origins,
            dead,
            stores,
            elided_gains,
            // The paths a pass leaves by: the last pass's are the loop's.
            aborted: _,
            unwinding: _,
            exits: _,
            abort_why: _,
            stale,
            owners: _,
            facts,
            uninit,
            routes,
        } = back;
        let mut next = head.clone();
        // A pass that leaves on every path adds nothing to the head.
        if *dead {
            return (next, false);
        }
        let joined: Vec<BTreeSet<usize>> = (0..n0)
            .map(|id| {
                let both = head.origins(id).union(origins.get(id));
                both.copied().filter(|&o| o < n0).collect()
            })
            .collect();
        let mut grew = (0..n0).any(|id| joined[id] != *head.origins(id));
        next.routes.retain(|l, r| routes.get(l) == Some(r));
        grew |= next.routes.len() != head.routes.len();
        next.origins.reset(&ctx.locals, joined);
        for id in (0..n0).filter(|&id| back.may_own(id) && !head.may_own(id)) {
            if self.local_releases(&ctx.locals[id]) {
                next.maybe.insert(id);
                grew = true;
            }
        }
        // A cause, not a component of the fixpoint: the back edge's pairs join the head's.
        let gains = elided_gains.iter().filter(|&&(h, x)| h < n0 && x < n0);
        next.elided_gains.extend(gains);
        // Where a pair first arose: the entry's sites stand. The next iteration reads the pairs:
        // what a store left in storage that outlives the code (`Checker::borrowers`).
        for (&(h, x), &at) in stores.iter().filter(|&(&(h, x), _)| h < n0 && x < n0) {
            next.stores.entry((h, x)).or_insert_with(|| {
                grew = true;
                at
            });
        }
        // Only outer capabilities reach a fixpoint: inner ones get fresh uids per iteration.
        let back_stale = (stale.iter())
            .filter(|(uid, _)| outer_caps.contains(uid))
            .map(|(&uid, s)| (uid, s.clone()))
            .collect();
        grew |= join_stale(&mut next.stale, &back_stale);
        // An outer local's owner at the back edge joins its owner at the head.
        next.owners = (head.owners.iter())
            .map(|(&id, &o)| (id, o.join(back.owner(id))))
            .filter(|&(_, o)| o != Owner::Foreign)
            .collect();
        grew |= next.owners != head.owners;
        // Of the facts it is drawn from, the head keeps ever fewer, so this ends.
        next.facts = factstate::Facts::widen_from(drawn, &head.facts, facts);
        (next.facts).retain_locals(&ctx.fields.borrow(), |id| id < n0);
        grew |= next.facts != head.facts;
        // Storage the back edge initialised differently from the head is R-Init, as at any
        // join: the next iteration would write it again over a live value, or leak it. A field
        // loop writes a different field each iteration (W-FieldLoop clause 3): its head keeps
        // the entry's.
        if !fields {
            let outer = |u: &BTreeMap<usize, BTreeSet<String>>| {
                (u.range(..n0)).map(|(&id, s)| (id, s.clone())).collect()
            };
            let (at_head, at_back) = (outer(&head.uninit), outer(uninit));
            next.uninit = self.join_uninit(ctx, (at_head, &head.owned), (at_back, owned), span);
            grew |= next.uninit != outer(&head.uninit);
        }
        (next, grew)
    }

    /// A counted `for` (R-NoAmbient clause 1): `lo` and `hi` are evaluated once into locals no code
    /// names, of one integer type, and the body is checked as a bounded loop's, with `var` bound
    /// fresh per iteration to a value the facts place in `lo..hi` (`lo..=hi`). The loop's type is
    /// `Unit`, and it performs no `diverge`: nothing the body does changes its trip count.
    pub(super) fn check_for(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (label, var, var_span, inclusive): (Option<&str>, &str, Span, bool),
        (lo, hi): (&Expr, &Expr),
        body: &Block,
        span: Span,
    ) -> ExprInfo {
        let int = |t: &Ty| matches!(t, Ty::Int | Ty::Fixed(_));
        let lit = |e: &Expr| matches!(e.kind, ExprKind::Int(_) | ExprKind::IntLit(_, None));
        // Each bound is bound where it is read, so what evaluating the other one writes forgets
        // the terms it was read from, not the bound.
        ctx.scopes.push(Scope::default());
        let bound =
            |me: &mut Self, ctx: &mut Ctx, flow: &mut Flow, name: &str, e: &Expr, t: &Ty| {
                let t = if int(t) { t.clone() } else { Ty::Error };
                let fact = me.affine_of(ctx, flow, e);
                let id = me.declare(ctx, flow, name, t, None, e.span);
                ctx.bind_fact(flow, id, fact);
                id
            };
        // An untyped literal bound takes the other bound's type, as a binary operand does.
        let (il, ih, lo_id, hi_id) = if lit(lo) && !lit(hi) {
            let ih = self.check_expr(ctx, flow, hi);
            let hi_id = bound(self, ctx, flow, "<for hi>", hi, &ih.ty);
            let exp = Some(&ih.ty).filter(|t| int(t));
            let il = self.check_expr_expected(ctx, flow, lo, exp);
            let lo_id = bound(self, ctx, flow, "<for lo>", lo, &il.ty);
            (il, ih, lo_id, hi_id)
        } else {
            let il = self.check_expr(ctx, flow, lo);
            let lo_id = bound(self, ctx, flow, "<for lo>", lo, &il.ty);
            let exp = Some(&il.ty).filter(|t| int(t));
            let ih = self.check_expr_expected(ctx, flow, hi, exp);
            let hi_id = bound(self, ctx, flow, "<for hi>", hi, &ih.ty);
            (il, ih, lo_id, hi_id)
        };
        // A lower bound that never returns leaves the variable's type to the upper one, and two
        // leave it any integer type, the body never running.
        let (first, at) = match il.ty {
            Ty::Never => (&ih.ty, hi.span),
            _ => (&il.ty, lo.span),
        };
        let ty = match first {
            _ if il.ty == Ty::Error || ih.ty == Ty::Error => Ty::Error,
            Ty::Never => Ty::Int,
            t if int(t) => {
                self.expect_ty(t, &ih.ty, hi.span);
                t.clone()
            }
            t => {
                let msg = format!("a `for` bound is an integer, found `{t}`");
                self.err(Rule::Type, at, msg);
                Ty::Error
            }
        };
        let mut eff = il.eff;
        eff.join(ih.eff);
        let counter = Counter {
            var: var.to_string(),
            span: var_span,
            ty: ty.clone(),
            lo: lo_id,
            hi: hi_id,
            inclusive,
        };
        let shape = LoopShape::Counted(&counter);
        let mut info = self.check_loop(ctx, flow, label, body, Some(&Ty::Unit), span, shape);
        eff.join(self.end_scope(ctx, flow, (Point::End(body.id), body.end)));
        if info.ty != Ty::Never && info.ty != Ty::Error {
            self.expect_ty(&Ty::Unit, &info.ty, span);
        }
        info.ty = Ty::Unit;
        eff.join(std::mem::take(&mut info.eff));
        info.eff = eff;
        info
    }

    /// One pass over a counted `for`'s body: the binder declared in a scope of its own, between
    /// the bounds by the facts. That scope ends with a block end's obligations (R-Escape), on
    /// the normal path and on each exit leaving it, as the body block's own scope does: the
    /// binder ends there.
    fn counted_pass(&mut self, ctx: &mut Ctx, flow: &mut Flow, c: &Counter, b: &Block) -> ExprInfo {
        ctx.scopes.push(Scope::default());
        let depth = ctx.scopes.len();
        ctx.block_ends.push((depth, Point::End(b.id), b.end));
        let id = self.declare(ctx, flow, &c.var, c.ty.clone(), None, c.span);
        ctx.bind_fact(flow, id, None);
        let (lo, hi, x) = (
            factstate::Affine::local(c.lo),
            factstate::Affine::local(c.hi),
            factstate::Affine::local(id),
        );
        flow.facts.assume(factstate::Atom::Le(lo, x));
        flow.facts.assume(match c.inclusive {
            true => factstate::Atom::Le(x, hi),
            false => factstate::Atom::Lt(x, hi),
        });
        let mut info = self.check_block(ctx, flow, b);
        ctx.block_ends.pop();
        let end = (Point::End(b.id), b.end);
        // A path dead at the end reaches no scope end (R-Escape clause 13): each exit that
        // left the body judged the binder where it left (`close_exit_scopes`).
        if !flow.dead {
            let tail_at = b.tail.as_ref().map_or(b.end, |t| t.span);
            let value = (info.ty.clone(), std::mem::take(&mut info.origins));
            (info.ty, info.origins) =
                self.leave_block(ctx, flow, depth, end.0, end.1, tail_at, value);
        }
        info.eff.join(self.end_scope(ctx, flow, end));
        info
    }

    /// R-Escape at a loop's back edge, where every node the iteration made ends: the head's
    /// origins cannot name one, so an outer local or an `&mut` parameter's referent may not
    /// depend on one there (`scope_end_escape`). The iteration's block ends reported what holds
    /// its locals (`escaped`), but a node derived from one (an earlier value of a re-initialised
    /// local, the variant of storage it declared) has no scope of its own. A deferred run
    /// declared in an outer scope does not end (`carry_deferred`).
    fn iteration_end(&mut self, ctx: &Ctx, back: &Flow, n0: usize, end: Span) {
        // A holder node is a mutex's payload, which ends with the mutex, not with the iteration
        // that made it (R-Store clause 14).
        let nodes: BTreeSet<usize> = (n0..ctx.locals.len())
            .filter(|&x| !ctx.locals[x].kind.deferred() && ctx.locals[x].kind != LocalKind::Holder)
            .collect();
        let holders: Vec<usize> = (ctx.in_scope().chain(ctx.out_referents.keys().copied()))
            .filter(|&h| h < n0 && !ctx.escaped.iter().any(|&(e, _)| e == h))
            .collect();
        let ends = ScopeEnd {
            nodes: &nodes,
            what: "this loop iteration",
            end,
        };
        let _ = self.scope_end_escape(ctx, back, &ends, None, holders);
    }

    /// Ownership must be the same at a loop's entry and at its back edge, a `held` parameter's
    /// too, owed though its `fn` type is a copy's (R-Held clause 1). Drop glue's field, which the
    /// field glue after the body destroys, is owed here all the same: the next iteration's store
    /// comes before that.
    fn loop_head_owned(&mut self, ctx: &Ctx, entry: &Flow, back: &Flow, n0: usize, span: Span) {
        for id in ctx.in_scope().filter(|&id| id < n0) {
            let l = &ctx.locals[id];
            let (before, after) = (entry.get(id), back.get(id));
            let refilled = || {
                matches!(l.kind, LocalKind::SelfField { glue: true, .. })
                    && !entry.may_own(id)
                    && back.may_own(id)
                    && self.local_must_destroy(l)
            };
            let (rule, what) = if before && !after && (l.held_param || !self.local_is_copy(l)) {
                let what = "declared outside the loop and moved inside it: the next iteration would use it again";
                (Rule::Move, what)
            } else if !before && after && self.owes(l) || refilled() {
                let what =
                    "owned again when the loop repeats: the next iteration overwrites or leaks it";
                let linear = self.local_is_linear(l);
                (
                    if linear {
                        Rule::Linear
                    } else {
                        Rule::ExplicitDrop
                    },
                    what,
                )
            } else {
                continue;
            };
            let msg = format!("`{}: {}` is {what}", l.label(), l.ty());
            let notes = l.decl.map(|span| Note {
                span,
                msg: format!("`{}` is bound here, outside the loop", l.label()),
                surface: None,
            });
            self.err_noted(rule, span, msg, notes.into_iter().collect());
        }
    }

    /// A home-relative field that refers outside the value's home region.
    fn home_mismatch(&mut self, f: &str, t: &Ty, r: &str, home: &str, span: Span) {
        self.err(
            Rule::Home,
            span,
            format!("field `{f}: {t}` is in region `{r}`, but the value's home is `{home}`"),
        );
    }

    pub(super) fn check_assign(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        place: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> ExprInfo {
        // A literal stored into a field or through a borrow takes the place's width.
        let place_exp = self.pure_place(ctx, place).map(|p| p.ty.into_owned());
        let takes = matches!(rhs.kind, ExprKind::Borrow(Mutability::Mut, _));
        let replaced = takes.then(|| self.replaced_holders(ctx, flow, place));
        self.replacing = replaced.flatten().map(|hs| (rhs.id, hs));
        let info = self.check_expr_expected(ctx, flow, rhs, place_exp.as_ref());
        self.replacing = None;
        // A store into a `Gen` node checks the handle once the value is evaluated: the value
        // is pending until then, and the store's own operand at that panic site (R-Edge 11).
        let node = self.passes(ctx, place, is_node);
        let mark = node.then(|| {
            let what = || "the value stored into a `Gen` node".to_string();
            ctx.hold(flow, &info, what, rhs.span)
        });
        let ExprInfo {
            ty: rt,
            mut eff,
            mut origins,
            owner,
            ..
        } = info;
        if matches!(rt, Ty::Fn(..)) {
            self.err(
                Rule::FnValue,
                span,
                "a fn value cannot be assigned: its summary is fixed where it is bound",
            );
        }
        self.write_access(ctx, flow, (place, false), span);
        // R-Loan: the write ends every loan of an overlapping place but those it is made through,
        // the stored value's among them (`s = S { b: &s.a }`): pending across the write, the
        // value holds them ended, as any other holder would.
        let what = || "the value stored".to_string();
        let pend = ExprInfo::of(rt.clone()).with_origins(origins.clone());
        let pend = ctx.hold(flow, &pend, what, rhs.span);
        self.write_ends_loans(ctx, flow, place, span);
        if ctx.pending.len() > pend {
            origins = ctx.held_origins(flow, pend);
        }
        ctx.release(flow, pend);
        match &place.kind {
            ExprKind::Var(x) => {
                let Some(&Binding::Local(id)) = ctx.lookup(x) else {
                    self.err(Rule::Name, span, format!("`{x}` is not a local"));
                    return ExprInfo::new(Ty::Unit, eff);
                };
                // A closure refills no capture the enclosing code moved out (W-Move).
                if ctx.locals[id].captured && !self.use_local(ctx, flow, id, false, span) {
                    return ExprInfo::new(Ty::Unit, eff);
                }
                let ty = ctx.locals[id].ty().clone();
                if !self.field_escape(&rt, &ty, span) {
                    self.expect_ty(&ty, &rt, rhs.span);
                }
                if self.holds_owed(ctx, flow, id) == Some(init::Held::Whole) {
                    let msg = format!("assigning over `{x}: {ty}` drops it implicitly");
                    let rewrite = Rewrite::Replace {
                        assign: span,
                        place: place.span,
                        value: rhs.span,
                        linear: self.is_linear(&ty),
                    };
                    self.err_rewrite(Rule::ExplicitDrop, span, msg, rewrite);
                }
                // The old value, on each path that still owns it, is dropped here.
                if self.may_release(ctx, flow, id) {
                    let old = flow.origins(id).clone();
                    let held = (&ty, &old);
                    let at = (self.at.map(Point::At), span);
                    eff.join(self.release_value(ctx, flow, held, Released::Local(id), at));
                }
                self.renew(ctx, flow, id);
                if self.idx.holds_variant(&ty) {
                    self.retire_variants(ctx, flow, &BTreeSet::from([id]));
                }
                let init = self.init_target(ctx, flow, place);
                self.init_write(ctx, flow, place, init, span);
                flow.set(id, true);
                if factstate::int_range(&ty).is_none() {
                    // A new value for every field read through the local, and through any
                    // borrow of it.
                    self.assign_local_fact(ctx, flow, (id, place), rhs);
                }
                let fact = self.affine_of(ctx, flow, rhs);
                let bounds = self.result_bounds(ctx, flow, rhs);
                let picked = self.picked(ctx, flow, rhs);
                ctx.bind_fact(flow, id, fact);
                flow.bind_result_bounds(id, bounds);
                ctx.bind_picked(flow, id, picked);
                if ctx.locals[id].captured && !origins.is_empty() {
                    self.err(
                        Rule::ClosureBorrow,
                        span,
                        format!("the closure may store a borrow into `{x}`, which it does not own"),
                    );
                }
                // A whole-value store replaces what the local borrows from.
                flow.record_stores(id, &origins, span, true);
                flow.set_origins(&ctx.locals, id, origins);
                flow.set_owner(id, owner);
            }
            ExprKind::Field(base, _)
            | ExprKind::ReflectField(base, _)
            | ExprKind::Deref(base, _)
                if place.is_place() =>
            {
                self.raw_field_write(ctx, place, span);
                self.note_write(ctx, flow, place, &Footprint::All);
                // Initialising uninitialised storage overwrites nothing (R-Init).
                let init = self.init_target(ctx, flow, place);
                // Storage a path initialised whole may hold an owner in the field all the same.
                let initialising = init.as_ref().is_some_and(|i| {
                    let held = &ctx.locals[i.target()];
                    i.initialises(flow)
                        && !(flow.may_own(i.target()) && self.releases(init::storage_ty(held)))
                });
                // Storing into a moved-out field of an owned `self` re-initialises it.
                let refill =
                    self_field(place).and_then(|f| ctx.self_fields.as_ref().and_then(|m| m.get(f)));
                let may_hold = !initialising && refill.is_none_or(|id| flow.may_own(id));
                if let Some(id) = refill {
                    self.renew(ctx, flow, id);
                    flow.set(id, true);
                }
                if let Some(m) = mark {
                    ctx.release(flow, m);
                    let v = ExprInfo::of(rt.clone()).with_origins(origins.clone());
                    self.site_owns = Some((v, "the value stored into a `Gen` node".into()));
                }
                // A store over all a local holds a borrow in uses none it held: an ended one is
                // replaced, not read (R-Loan clause 28).
                if let Some(id) = (self.sole_slot_holder(ctx, place))
                    .or_else(|| self.slot_pointed_at(ctx, flow, place))
                    && flow
                        .origins(id)
                        .iter()
                        .any(|&o| ctx.ended_loan(o).is_some())
                {
                    let mut held = flow.origins(id).clone();
                    held.retain(|&o| ctx.ended_loan(o).is_none());
                    flow.set_origins(&ctx.locals, id, held);
                }
                let (pt, pe, _) = self.place_ty(ctx, flow, place);
                self.site_owns = None;
                if ctx.unsafe_depth > 0 && origins.is_empty() && self.carries_borrow(&pt) {
                    ctx.unsafe_store.get_or_insert(span);
                }
                self.place_region_writes(ctx, flow, &pe.gets, span);
                eff.join(pe);
                if !self.field_escape(&rt, &pt, span) && !self.home_store(ctx, place, &rt, rhs.span)
                {
                    self.expect_ty(&pt, &rt, rhs.span);
                }
                let refused = init.as_ref().is_some_and(init::InitTarget::refused);
                if may_hold && !refused && self.must_destroy(&pt) {
                    let msg = format!(
                        "assigning over a place of type `{pt}` drops its old value implicitly"
                    );
                    let rewrite = Rewrite::Replace {
                        assign: span,
                        place: place.span,
                        value: rhs.span,
                        linear: self.is_linear(&pt),
                    };
                    self.err_rewrite(Rule::ExplicitDrop, span, msg, rewrite);
                }
                // The old value, wherever a path still holds one, is dropped here.
                if may_hold {
                    let old = self.read_origins(ctx, flow, place);
                    let what = Released::Value(format!("the old value of a place of type `{pt}`"));
                    let at = (self.at.map(Point::At), span);
                    eff.join(self.release_value(ctx, flow, (&pt, &old), what, at));
                }
                // A store lands in the innermost storage its place passes: a region's, whose
                // binder holds it, or an `Rc` cell, which takes no borrow (R-Store 2, 3); else
                // a local's, its root or what a borrow on the way points to (R-Store 1).
                let cell = self.store_cell(ctx, place);
                if let Some(Landing::Region(binder, into)) = &cell {
                    let binder = binder.as_ref().copied().map_err(String::as_str);
                    let stored = (&pt, &origins);
                    let into = RegionStore::Overwrite(into.as_ref());
                    self.region_store(ctx, flow, binder, stored, into, span);
                } else if matches!(cell, Some(Landing::Rc)) {
                    if !origins.is_empty() && self.carries_borrow(&pt) {
                        let msg = "a borrow is stored outside local storage, where its origin cannot be confined";
                        self.err(Rule::Store, span, msg);
                    }
                } else if let Some(id) = self.sole_slot_holder(ctx, place) {
                    // The place covers all the local can hold a borrow in: the store re-points
                    // it, so it holds what the stored value holds and nothing its old one did,
                    // as a whole-value store (R-Store clause 1). A value reborrowed through the
                    // local's own `&mut` depends on the local, which no value of it does; one
                    // holding a loan of the local's own storage (`s.b = &s.a`) does, and keeps it.
                    let lends_own =
                        |o: &usize| ctx.nodes.loans.get(o).is_some_and(|l| l.base.contains(&id));
                    let held: BTreeSet<usize> = if origins.iter().any(lends_own) {
                        origins
                    } else {
                        origins.into_iter().filter(|&o| o != id).collect()
                    };
                    flow.record_stores(id, &held, span, true);
                    flow.set_origins(&ctx.locals, id, held);
                } else if !origins.is_empty() {
                    self.store_origins(ctx, flow, place, origins, &pt, span);
                }
                // A raw-holding struct's fields say together where its elements live and which
                // are initialised: writing any of them may change its shape (R-ShapeStable).
                let raw = self.raw_step(ctx, place).is_some();
                if self.idx.holds_variant(&pt) || raw {
                    let t = self.place_storage(ctx, flow, place);
                    // A write through `w` lands inside `*w` (R-ShapeStable clause 9), and an
                    // enum place written whole changes its own shapes only (clause 11).
                    let writer = self.place_writer(ctx, place);
                    let written = (!raw).then_some(&pt);
                    let lp = self.loan_place(ctx, flow, place);
                    let at = lp.map_or_else(Vec::new, |lp| ctx.place_spots(&lp));
                    let by = (written, (&at[..], &BTreeSet::new()));
                    self.retire_variants_by(ctx, flow, &t, writer.as_slice(), by);
                }
                // `*p = v` replaces a whole referent or payload, through a borrow (`&T` is
                // `shared_write`'s, in `write_access`), a `Box` or a handle, whose payload is
                // written in place through any copy (W-Type clause 18). `p` is walked again after
                // the store: a use that the store's retired variants may have ended
                // (R-ShapeStable).
                if let ExprKind::Deref(..) = place.kind {
                    let (bt, _, root) = self.place_walk(ctx, flow, base, &mut BTreeSet::new());
                    if root == Root::State {
                        self.err(Rule::Type, span, "cannot assign through `self`");
                    } else if !matches!(
                        bt,
                        Ty::Borrow(..)
                            | Ty::Gen(..)
                            | Ty::Boxed(..)
                            | Ty::RRef(..)
                            | Ty::Rc(..)
                            | Ty::Error
                    ) {
                        self.err(Rule::Type, span, format!("cannot assign through `{bt}`"));
                    }
                }
                // A store into the handler's state must be its own; one into a local's field
                // adds to what the local holds (R-ContCapture, R-Store).
                if self.owns_cont(&rt) {
                    if self_rooted(place) && ctx.clause.is_some() {
                        self.own_check(ctx, owner, "the stored value", rhs.span);
                    } else if let Some(id) = ctx.place_root_local(place) {
                        flow.set_owner(id, flow.owner(id).join(owner));
                    }
                }
                // A struct whose storage is still being initialised has its invariant checked
                // when it is complete (`init_write`).
                let invariant = (!initialising)
                    .then(|| self.invariant_before_write(ctx, flow, place, rhs))
                    .flatten();
                self.assign_place_fact(ctx, flow, place, rhs);
                self.init_write(ctx, flow, place, init, span);
                if let Some(before) = invariant {
                    self.check_invariant_after(ctx, before, span);
                }
            }
            _ => self.err(Rule::Type, span, "the left side of `=` must be a place"),
        }
        if let Some(mark) = mark {
            ctx.release(flow, mark);
        }
        ExprInfo::new(Ty::Unit, eff)
    }

    /// A write to `place`: an assignment, or an `&mut` borrow that may write later (`lends`). It
    /// may not go through `&T` (W-Type). A closure that writes a capture is not portable
    /// (R-Spawn), and nothing running beside this code may reach what it writes
    /// (`write_beside`): through a borrow, what that points at; for an `&mut` borrow, also what
    /// the `&mut`s the place holds point to, which the code holding it (a callee, glue it runs
    /// on a value it replaces there) writes on through (R-Spawn clause 13).
    pub(super) fn write_access(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (place, lends): (&Expr, bool),
        span: Span,
    ) {
        self.shared_write(ctx, place, span);
        if self_rooted(place) {
            // `self`'s storage is in no scope: a closure's write of it is recorded, like a
            // capture's, for its calls to write (`value_writes`). Its node is the state's.
            ctx.cap_writes.insert(CapWrite::SelfState);
            if let Some(s) = ctx.self_state {
                let msg = || "this writes `self`, which a cross-thread child captures".to_string();
                self.write_beside(ctx, flow, (&BTreeSet::from([s]), None), span, msg);
            }
        }
        let Some(root) = ctx.place_root_local(place) else {
            return;
        };
        let past = self.passes(ctx, place, |c| is_node(c) || is_handle_target(c));
        let l = &ctx.locals[root];
        // Through a borrow, the write lands on what the root points at.
        let through = ctx.through_root_borrow(place, root);
        // A write through a captured borrow, or an `&mut` the capture holds, leaves the capture
        // itself alone: the closure's exclusive borrow carries it (R-Spawn's capture rule,
        // `value_writes_in`).
        let through_held = through
            || !past
                && self.passes(ctx, place, |c| {
                    matches!(c, super::places::StorageCell::Referent(Mutability::Mut))
                });
        if l.captured && matches!(l.kind, LocalKind::Var(_)) && !through_held {
            ctx.cap_writes.insert(match past {
                true => CapWrite::Region(root),
                false => CapWrite::Local(root),
            });
        }
        // Through a borrow a field holds (`*s.r`, `s.r.v`), it lands on what that borrow points
        // at, which the root's origins name, or in a box the root holds.
        let targets = if through {
            ctx.reach_atoms(flow, flow.origins(root))
        } else if self.passes(ctx, place, |_| true) {
            let mut t = ctx.reach_atoms(flow, flow.origins(root));
            t.insert(root);
            t
        } else if lends {
            self.mut_reach(ctx, flow, BTreeSet::from([root]))
        } else {
            BTreeSet::from([root])
        };
        // Who writes it, where that says the way: an `&mut` of a lock needs none to what it guards.
        let l = &ctx.locals[root];
        let leads = || self.has_mut_borrow(l.ty()) && !self.holder_positions(l.ty()).holds_lock();
        let by = (through || leads()).then(|| BTreeSet::from([root]));
        self.write_beside(ctx, flow, (&targets, by.as_ref()), span, ctx.via(root));
    }

    /// The writes of drop glue a destruction (or a hand-on by value) of a value of type `ty`
    /// with drop row `dr` and origins `origins` may run here, the one comparison of a glue's
    /// footprint with what runs beside it (R-Spawn clause 13): the region storage its handles
    /// reach; and where the glue sees the borrows the value holds (`glue_sees_borrows`), what
    /// its `&mut`s point to, which it returns for the loans that write ends (R-Loan clause 15).
    pub(super) fn glue_writes(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (dr, ty, origins): (&super::droprow::DropRow, &Ty, &BTreeSet<usize>),
        span: Span,
    ) -> BTreeSet<usize> {
        for r in &dr.puts {
            self.region_write(ctx, flow, r.clone(), span);
        }
        self.note_opaque_glue(ctx, flow, dr);
        if !self.glue_sees_borrows(dr) {
            return BTreeSet::new();
        }
        // A tracked or pool owner's release runs the glue of the values it stores, of the
        // types it lists, whose borrows its origins hold.
        let ws = (Grain::Atoms, Writes::Places);
        let mut written = self.value_writes(ctx, flow, (&None, ty, origins), ws);
        if let Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) = ty {
            for t in ts {
                written.join(self.value_writes(ctx, flow, (&None, t, origins), ws));
            }
        }
        let written = written.named();
        if !written.is_empty() {
            // Its body is not followed here: it may write whatever a parameter lent the value.
            ctx.note_reaches_all(&flow.reach(origins));
            let msg = || {
                "this runs drop glue that writes, through the `&mut`s the destroyed value holds, what a cross-thread child captures".to_string()
            };
            self.write_beside(ctx, flow, (&written, None), span, msg);
        }
        written
    }

    /// Glue run at a type parameter writes what the handles its values hold reach, which only
    /// the code instantiating it sees (`note_beside_tasks`).
    fn note_opaque_glue(&mut self, ctx: &Ctx, flow: &Flow, dr: &super::droprow::DropRow) {
        let at = |t: &String| PutBy::Own(Storage::Param(t.clone()));
        let by: Vec<PutBy> = dr.params.iter().map(at).collect();
        self.note_beside_tasks(ctx, flow, &by, None);
    }

    /// The region storage a callee writes through the glue of values it destroys, at a type
    /// parameter of `destroys`, behind its `&mut` parameters of declared types `lent`: the
    /// glue runs in the callee, which sees none of it. Per such parameter instantiated (`sub`)
    /// at a type whose glue writes region storage, that storage behind the parameter's values,
    /// for the call's `puts`. What that glue writes through the `&mut`s those values hold, the
    /// `&mut` argument writes already (`write_access`).
    pub(super) fn lent_glue_puts(
        &mut self,
        at: (&Ctx, &Flow),
        lent: &[&Ty],
        (destroys, sub): (&BTreeSet<String>, &[(String, Ty)]),
    ) -> Vec<(Storage, BTreeSet<Storage>)> {
        let behind: BTreeSet<String> = (destroys.iter())
            .filter(|n| {
                let one = BTreeSet::from([(*n).clone()]);
                lent.iter().any(|p| super::tywalk::names_destroyed(p, &one))
            })
            .cloned()
            .collect();
        self.glue_puts(at, (&behind, sub))
    }

    /// The region storage the glue of values at a type parameter of `destroys` writes, per such
    /// parameter instantiated (`sub`) at a type whose glue writes some.
    pub(super) fn glue_puts(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        (destroys, sub): (&BTreeSet<String>, &[(String, Ty)]),
    ) -> Vec<(Storage, BTreeSet<Storage>)> {
        let mut puts = Vec::new();
        for (n, t) in sub.iter().filter(|(n, _)| destroys.contains(n)) {
            let dr = self.drop_row(t);
            self.note_opaque_glue(ctx, flow, &dr);
            if !dr.puts.is_empty() {
                puts.push((Storage::Param(n.clone()), dr.puts));
            }
        }
        puts
    }

    /// `region_write` for each region whose `Ref` a written place crosses (its `gets`).
    pub(super) fn place_region_writes(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        crossed: &BTreeSet<String>,
        span: Span,
    ) {
        for r in crossed {
            self.region_write(ctx, flow, Storage::Region(r.clone()), span);
        }
    }

    /// What code written earlier and run here may write via local `id` (closure, child, `&mut`,
    /// capability instance): it races a cross-thread child (R-Spawn), and may change a variant
    /// (R-ShapeStable) unless `shapes` is `None` (an `&mut` handed to a callee that changes no
    /// shape behind it, R-Footprint clause 4); the holders `shapes` names write through the
    /// `&mut` and keep the shapes enclosing it (`retire_variants_by`), and of a type it names
    /// alone the shapes change (`callee_shapes`). The region storage it writes is written here
    /// too.
    pub(super) fn run_writes(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        id: usize,
        shapes: Option<(&[usize], Option<&Ty>)>,
        span: Span,
    ) {
        let t = (self.held_writes(ctx, flow, id, (Grain::Nodes, Writes::All))).named();
        if !t.is_empty() {
            let atoms = (self.held_writes(ctx, flow, id, (Grain::Atoms, Writes::All))).named();
            let by = BTreeSet::from([id]);
            self.write_beside(ctx, flow, (&atoms, Some(&by)), span, ctx.via(id));
            let l = &ctx.locals[id];
            // Writing elements through an `Element` node keeps the storage's shape.
            if let Some((writers, written)) = shapes
                && (l.closure.is_some() || l.kind.is_node() || self.idx.writes_variant(l.ty()))
            {
                self.retire_variants_by(
                    ctx,
                    flow,
                    &atoms,
                    writers,
                    (written, (&[], &BTreeSet::new())),
                );
            }
        }
        for r in ctx.held_puts(id).all {
            self.region_write(ctx, flow, r, span);
        }
    }

    /// The regions whose storage a value reaches through handles: those its type names, and
    /// those of the storage its origins reach (a closure's captures, a borrow's referent). In a
    /// generic handler's clause, a value naming a type parameter that lends one loan's place
    /// (`handed_place`, or past a local its `content_place`) reaches of that loan's storage
    /// only the place's type. `*self` (`ctx.self_deps`) is the one received node with no type:
    /// it stands for `self`'s fields, so it reaches the region storage their types name (R-Loan
    /// clause 11, decision 8266); untyped, a borrow into a handle held in state reached nothing.
    pub(super) fn reached_regions(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        ty: &Ty,
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        self.storage_regions(ty, &mut out);
        self.origin_regions(ctx, flow, (ty, origins), false, &mut out);
        out
    }

    /// `reached_regions` through the value's origins alone: the region storage its borrows
    /// and captures reach, not what its type names. `hidden` (R-Spawn clause 15) leaves out
    /// an `Element` node's own type, its callee's with regions uninstantiated (what it lends
    /// from is reached), and counts a received node other than `*self` by its borrow
    /// positions alone: its by-value parts are what its type shows, which the caller judged.
    pub(super) fn origin_regions(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        hidden: bool,
        out: &mut BTreeSet<Storage>,
    ) {
        let all = (hidden, &NO_NODES);
        self.origin_types(ctx, flow, (ty, origins), all, &mut |t, _| {
            self.storage_regions(t, out)
        });
    }

    /// The types through which `origin_regions` reaches storage, each given to `out` with
    /// whether its storage is a value's of that type (`false` for `*self`'s fields, which
    /// stand for whatever its fields hold). Nothing is reached through a node of `past`.
    pub(super) fn origin_types(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        (hidden, past): (bool, &BTreeSet<usize>),
        out: &mut dyn FnMut(&Ty, bool),
    ) {
        let place = (ctx.clause.is_some() && super::index::lends_its_place(ty))
            .then(|| ctx.handed_place(flow, ty, origins))
            .flatten();
        let content = place
            .as_ref()
            .and_then(|p| self.content_place(ctx, flow, p));
        for x in flow.reach_but(origins, past) {
            let node = &ctx.locals[x];
            if hidden && node.kind == LocalKind::Element {
                continue;
            }
            let at = (place.iter().chain(&content))
                .find(|p| p.base.contains(&x))
                .and_then(|p| match (&node.kind, node.ty()) {
                    (LocalKind::Referent, Ty::Borrow(_, t, _)) => self.ty_at_path(t, &p.path),
                    _ => self.ty_at_path(node.ty(), &p.path),
                });
            match at {
                Some(at) => out(&at, true),
                None if hidden && node.kind == LocalKind::Referent && Some(x) != ctx.self_deps => {
                    let mut positions = Vec::new();
                    self.borrow_positions(node.ty(), &mut positions);
                    positions.iter().for_each(|p| out(p, true));
                }
                None => out(node.ty(), true),
            }
            if Some(x) == ctx.self_deps {
                self.self_types(ctx, out);
            }
        }
    }

    /// The types whose regions `*self` reaches: its fields' types, the clause's state fields in
    /// a clause, `finally` or a closure inside them, the struct's type in a `drop` body.
    fn self_types(&self, ctx: &Ctx, out: &mut dyn FnMut(&Ty, bool)) {
        if let Some(c) = &ctx.clause {
            for p in c.fields.iter() {
                out(&p.ty, false);
            }
        } else if let Some(t) = &ctx.self_ty {
            out(t, false);
        }
    }

    /// A store of a borrow-carrying value of type `into` into part of a place. The holders
    /// gain the stored origins (a weak update: other parts keep theirs). Storage outside locals
    /// (a `Ref`, an `Rc`, handler state) outlives what M0's origins can follow, so such a store
    /// is rejected.
    fn store_origins(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        place: &Expr,
        origins: BTreeSet<usize>,
        into: &Ty,
        span: Span,
    ) {
        let holder = ctx.place_root_local(place).filter(|&r| {
            matches!(
                ctx.locals[r].ty(),
                Ty::Param(_) | Ty::Borrow(..) | Ty::Named(..) | Ty::Boxed(..)
            )
        });
        match holder {
            Some(_) => {
                let nodes = self.lands(ctx, flow, place, into);
                let written: Vec<Spot> = (self.loan_place(ctx, flow, place).into_iter())
                    .map(|lp| Spot {
                        base: lp.base,
                        path: lp.path,
                    })
                    .collect();
                for (h, kept) in self.gains(ctx, flow, &nodes, &origins, None) {
                    self.glue_store(ctx, flow, h, &kept, span);
                    self.gain_origins(ctx, flow, (h, &written), &kept, span);
                }
            }
            None => self.err(
                Rule::Store,
                span,
                "a borrow is stored outside local storage, where its origin cannot be confined",
            ),
        }
    }

    /// The local a store into `place` replaces whole, for what it holds: `place` is a path of
    /// fields from a named local of this code (`LocalKind::Var`: no capture, and no handler
    /// storage, whose `self` and `*self` are nodes of their own kinds), and every field beside
    /// the path holds no borrow and needs no destruction, so no origin of the local lies outside
    /// the place (R-Store clause 1).
    fn sole_slot_holder(&self, ctx: &Ctx, place: &Expr) -> Option<usize> {
        let mut fields = Vec::new();
        let mut root = place;
        while let ExprKind::Field(b, f) = &root.kind {
            fields.push(f.as_str());
            root = b;
        }
        let id = ctx.var_local(root)?;
        let l = &ctx.locals[id];
        if fields.is_empty() || l.captured || !matches!(l.kind, LocalKind::Var(_)) {
            return None;
        }
        (self.sole_slot(l.ty(), fields.into_iter().rev())).then_some(id)
    }

    /// The local a store into field `place`, through `&mut`s, replaces all it holds of: the one
    /// storage `place` lies in, at a known path beside which no field holds a borrow (`r.m`,
    /// `r = &mut h`).
    fn slot_pointed_at(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<usize> {
        if !matches!(place.kind, ExprKind::Field(..)) {
            return None;
        }
        let lp = self.loan_place(ctx, flow, place)?;
        let mut base = lp.base.iter();
        let (&id, None) = (base.next()?, base.next()) else {
            return None;
        };
        let l = &ctx.locals[id];
        if !lp.may.is_empty() || l.captured || !matches!(l.kind, LocalKind::Var(_)) {
            return None;
        }
        let fields: Option<Vec<&str>> = (lp.path.iter())
            .map(|s| match s {
                Step::Field(f) => Some(&**f),
                _ => None,
            })
            .collect();
        (self.sole_slot(l.ty(), fields?.into_iter())).then_some(id)
    }

    /// Whether every field of a `ty` beside the path `fields` holds no borrow and needs no
    /// destruction.
    fn sole_slot<'f>(&self, ty: &Ty, fields: impl Iterator<Item = &'f str>) -> bool {
        let mut ty = Cow::Borrowed(ty);
        for f in fields {
            let Ty::Named(s, home, args) = &*ty else {
                return false;
            };
            let home = home.as_deref();
            let Some(decl) = self.idx.struct_decl(s) else {
                return false;
            };
            for g in decl.fields.iter().filter(|g| g.name != f) {
                match self.idx.field_ty_at(s, home, args, &g.name) {
                    Some(t) if !self.carries_borrow(&t) && !self.must_destroy(&t) => {}
                    _ => return false,
                }
            }
            let Some(t) = self.idx.field_ty_at(s, home, args, f) else {
                return false;
            };
            ty = Cow::Owned(t);
        }
        true
    }

    /// What holds the value a store into `place` replaces, and no other borrow: the local the
    /// place is a path of (`sole_slot_holder`), or a local `&mut` it goes through (`*pr`,
    /// `(*q).m`), with the one storage that points to, by the types, where no field beside the
    /// path to the place holds a borrow. Where the store may land in a third (`lands`), that one
    /// comes to hold the value too, so none.
    fn replaced_holders(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<BTreeSet<usize>> {
        if let Some(id) = self.sole_slot_holder(ctx, place) {
            return Some(BTreeSet::from([id]));
        }
        let mut below = Vec::new();
        let mut p = place;
        while let ExprKind::Field(b, f) = &p.kind {
            below.push(f.as_str());
            p = b;
        }
        if let ExprKind::Deref(b, _) = &p.kind {
            p = b;
        }
        let root = ctx.var_local(p).filter(|&r| !ctx.locals[r].captured)?;
        let ptr = ctx.locals[root].ty();
        if !matches!(ptr, Ty::Borrow(Mutability::Mut, ..)) {
            return None;
        }
        let into = |x: usize| (ctx.stood_ty(x)).is_none_or(|t| self.idx.may_write_into(ptr, t));
        let held = flow.origins(root);
        let mut lent = (held.iter())
            .filter_map(|o| ctx.nodes.loans.get(o))
            .flat_map(|l| l.base.iter().map(move |&x| (x, &l.path)))
            .filter(|&(x, _)| into(x));
        let (at, path) = match lent.next() {
            Some((x, path)) if lent.all(|(y, p)| (y, p) == (x, path)) => (x, &path[..]),
            Some(_) => return None,
            None => {
                let mut nodes = (held.iter().copied())
                    .filter(|&o| ctx.locals[o].kind != LocalKind::Loan && into(o));
                let x = nodes.next().filter(|_| nodes.next().is_none())?;
                (x, &[][..])
            }
        };
        let fields: Option<Vec<&str>> = (path.iter())
            .map(|s| match s {
                Step::Field(f) => Some(&**f),
                _ => None,
            })
            .chain(below.into_iter().rev().map(Some))
            .collect();
        let holders = BTreeSet::from([root, at]);
        // A loan, an old value's node and a variant's are no storage a store lands in.
        let holds = |x: &usize| match ctx.locals[*x].kind {
            LocalKind::Loan | LocalKind::Generation | LocalKind::Replaced | LocalKind::Variant => {
                false
            }
            _ => ctx.stood_ty(*x).is_none_or(|t| self.carries_borrow(t)),
        };
        let into = self.pure_place(ctx, place)?.ty;
        let lands = self.lands(ctx, flow, place, &into);
        (self.sole_slot(ctx.stood_ty(at)?, fields?.into_iter())
            && lands.iter().all(|(x, _)| holders.contains(x) || !holds(x)))
        .then_some(holders)
    }

    /// The type of a place expression, without moving its root; whether it is rooted at a
    /// handler's `self`. Handler state used whole is W-Type, typed `Ty::Error`.
    pub(super) fn place_ty(&mut self, ctx: &mut Ctx, flow: &mut Flow, e: &Expr) -> (Ty, Eff, bool) {
        let (t, eff, root) = self.place_walk(ctx, flow, e, &mut BTreeSet::new());
        if root == Root::State {
            self.err(Rule::Type, e.span, STATE_WHOLE);
        }
        (t, eff, root != Root::Value)
    }

    /// In `finally` and drop glue `self` is decomposed (`own_self_fields`): a read of field `f`
    /// of type `t` in place is a use of what a local of that type depends on (R-Escape clause
    /// 7), so after the owner of a region `t` names was released (the field owning `home`, or
    /// the instance's `_`; `lost_dep` counts a non-`copy` type parameter's) it reads a dead
    /// region. A clause's `self` is not decomposed: its regions outlive it.
    fn decomposed_read(&mut self, ctx: &Ctx, flow: &Flow, f: &str, t: &Ty, span: Span) {
        if ctx.self_fields.is_some() {
            self.value_deps(
                ctx,
                flow,
                (t, &BTreeSet::new()),
                &format!("`self.{f}`"),
                span,
            );
        }
    }

    /// A use of `self` checks what its storage holds, as a parameter's use checks its own: what
    /// its fields hold lies under `*self`, which a handler's state does not hold (decision
    /// 1460), so `*self` is checked too, and every depth with it (decision 7315).
    fn self_held(&mut self, ctx: &Ctx, flow: &Flow, span: Span) {
        for n in [ctx.self_state, ctx.self_deps].into_iter().flatten() {
            self.local_deps(ctx, flow, (n, By::Use), span, Vec::new());
        }
    }

    /// `place_ty`, where a field path may be rooted at a temporary (`mk().f`): `temp` gains
    /// what the temporary borrows, which a field read out of it may carry (R-Escape).
    pub(super) fn place_walk(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        temp: &mut BTreeSet<usize>,
    ) -> (Ty, Eff, Root) {
        match &e.kind {
            ExprKind::Var(x) if x == "self" => {
                // `self` whole, in `finally` or drop glue: every field must still be there.
                let fields = (ctx.self_fields.iter().flat_map(SelfFields::iter)).map(|(_, id)| id);
                for id in fields.collect::<Vec<_>>() {
                    if !self.use_local(ctx, flow, id, false, e.span) {
                        break;
                    }
                }
                self.self_held(ctx, flow, e.span);
                self.self_place_ty(ctx, e.span)
            }
            ExprKind::Var(x) => match ctx.lookup(x) {
                Some(&Binding::Local(id)) => {
                    // Uninitialised storage is R-Init's: reads are checked where they read.
                    self.use_local(ctx, flow, id, false, e.span);
                    self.check_deps(ctx, flow, id, e.span);
                    (ctx.locals[id].ty().clone(), Eff::default(), Root::Value)
                }
                _ => {
                    self.err(Rule::Name, e.span, format!("`{x}` is not a value in scope"));
                    (Ty::Error, Eff::default(), Root::Value)
                }
            },
            ExprKind::Field(base, f) => {
                let of_self = self_field(e).is_some();
                let (bt, mut eff, root) = if of_self {
                    self.self_place_ty(ctx, base.span)
                } else {
                    self.place_walk(ctx, flow, base, temp)
                };
                if of_self {
                    self.self_held(ctx, flow, e.span);
                }
                if of_self && let Some(id) = ctx.self_fields.as_ref().and_then(|m| m.get(f)) {
                    self.use_local(ctx, flow, id, false, e.span);
                }
                if root == Root::State {
                    let field = (ctx.clause.iter())
                        .flat_map(|c| c.fields.iter())
                        .find(|p| p.name == *f);
                    if let Some(p) = field {
                        let t = p.ty.clone();
                        self.decomposed_read(ctx, flow, f, &t, e.span);
                        return (t, eff, Root::InState);
                    }
                    let msg = format!("the handler has no field `{f}`");
                    self.err(Rule::Name, e.span, msg);
                    return (Ty::Error, eff, Root::InState);
                }
                // An already-reported value (typed `!`) projects silently.
                if matches!(bt, Ty::Never | Ty::Error) {
                    return (bt, eff, root);
                }
                if !base.is_place() {
                    // The rest of the temporary is dropped here: an owner in it is released.
                    for t in self.project_temporary(&bt, f, e.span) {
                        let what = Released::Value(format!("the rest of the temporary `{bt}`"));
                        let held = temp.clone();
                        let at = (Some(Point::At(e.id)), e.span);
                        eff.join(self.release_value(ctx, flow, (&t, &held), what, at));
                    }
                }
                // A slice's length is part of its fat borrow, not of storage (decision 429).
                if let Ty::Slice(..) = strip_pointers(&bt) {
                    if f != "len" {
                        self.err(Rule::Name, e.span, format!("`{bt}` has no field `{f}`"));
                        return (Ty::Error, eff, root);
                    }
                    return (USIZE, eff, root);
                }
                let Some((sname, home, args)) = self.deref_struct(&bt, &mut eff) else {
                    self.err(Rule::Type, e.span, format!("`{bt}` has no fields"));
                    return (Ty::Error, eff, root);
                };
                match self.idx.field_ty_at(sname, home, args, f) {
                    Some(t) => {
                        if of_self {
                            self.decomposed_read(ctx, flow, f, &t, e.span);
                        }
                        (t, eff, root)
                    }
                    None => {
                        let msg = format!("`{sname}` has no field `{f}`");
                        self.err(Rule::Name, e.span, msg);
                        (Ty::Error, eff, root)
                    }
                }
            }
            // A field loop's field of a value of the reflected type (W-FieldLoop clause 4).
            ExprKind::ReflectField(base, f) => {
                let (bt, mut eff, root) = self.place_walk(ctx, flow, base, temp);
                if root == Root::State {
                    self.err(Rule::Type, e.span, STATE_WHOLE);
                    return (Ty::Error, eff, Root::Value);
                }
                if matches!(bt, Ty::Never | Ty::Error) {
                    return (bt, eff, root);
                }
                let t = self.reflect_field_ty(ctx, base, bt, f, &mut eff, e.span);
                (t, eff, root)
            }
            ExprKind::Deref(x, caps) => {
                if !x.is_place() {
                    self.err(Rule::Type, e.span, "only places can be dereferenced");
                }
                let (t, mut eff, root) = self.place_walk(ctx, flow, x, temp);
                if root == Root::State {
                    self.err(Rule::Type, e.span, "`self` cannot be dereferenced");
                    return (Ty::Error, eff, Root::Value);
                }
                // `*[pa] g`: the node in place, under the generation check (R-GenCheck).
                if let Ty::Gen(r, inner) = &t {
                    self.gen_node_site(ctx, flow, caps, &mut eff, e.span);
                    eff.gets.insert(r.clone());
                    return ((**inner).clone(), eff, Root::Value);
                }
                if !caps.is_empty() {
                    let msg = format!(
                        "only a `Gen` handle's dereference names a `Panic` capability; `{t}` is not one"
                    );
                    self.err(Rule::Cap, e.span, msg);
                }
                // A box's contents are its owner's storage, as a field through it is.
                let root = if matches!(t, Ty::Boxed(..)) {
                    root
                } else {
                    Root::Value
                };
                let inner = self.deref_ty(&t, &mut eff, e.span);
                (inner, eff, root)
            }
            _ => {
                let ExprInfo {
                    ty: t,
                    eff,
                    origins,
                    ..
                } = self.check_expr(ctx, flow, e);
                temp.extend(origins);
                (t, eff, Root::Value)
            }
        }
    }

    /// The type of `self` as a place: drop glue's `self` type, or a clause's handler state.
    fn self_place_ty(&mut self, ctx: &Ctx, span: Span) -> (Ty, Eff, Root) {
        match (&ctx.clause, &ctx.self_ty) {
            (_, Some(t)) => (t.clone(), Eff::default(), Root::Value),
            (Some(_), None) => (Ty::Error, Eff::default(), Root::State),
            (None, None) => {
                self.err(Rule::Name, span, "`self` is not in scope");
                (Ty::Error, Eff::default(), Root::Value)
            }
        }
    }

    /// `e.f` on a temporary moves `f` out and drops the rest where no `destroy` can reach it:
    /// the types of the fields it drops. The projection auto-dereferences every box on the way
    /// (`deref_struct`), and each is the temporary's own, dropped with it.
    fn project_temporary(&mut self, bt: &Ty, f: &str, span: Span) -> Vec<Ty> {
        let mut inner = bt;
        let mut boxed = false;
        while let Ty::Boxed(_, t) = inner {
            (boxed, inner) = (true, &**t);
        }
        let (n, args) = match inner {
            Ty::Named(n, _, a) => (n, a.as_slice()),
            Ty::Borrow(..) | Ty::Rc(..) | Ty::RRef(..) | Ty::Gen(..) => {
                let msg =
                    format!("only places can be dereferenced; bind the `{bt}` to project `{f}`");
                self.err(Rule::Type, span, msg);
                return Vec::new();
            }
            _ => return Vec::new(),
        };
        let Some(s) = self.idx.struct_decl(n.as_str()) else {
            return Vec::new();
        };
        let sub = subst_for(&s.tparams, args);
        let rest: Vec<Ty> = (s.fields.iter())
            .filter(|d| d.name != f)
            .map(|d| d.ty.subst_ty(&sub))
            .collect();
        if s.destr == Destr::Linear || rest.iter().any(|t| self.is_linear(t)) {
            let msg =
                format!("projecting `{f}` out of a temporary `{bt}` consumes it only in part");
            self.err(Rule::Linear, span, msg);
        } else if boxed || s.drop.is_some() || rest.iter().any(|t| self.must_destroy(t)) {
            let msg = format!(
                "projecting `{f}` out of a temporary `{bt}` drops the rest without `destroy`; bind it first"
            );
            // A surface program may not have written the projection: `for x in &make()` reads
            // the temporary's `len`. Name what it wrote, and the fix.
            let surface = format!(
                "`{HERE}` reads `{f}` out of a temporary `{bt}` it never binds, which drops the rest without `destroy`: bind the value first (`let v = …;`), use `v` (`for x in &v`, `v.len()`), then destroy it"
            );
            self.err_surface(Rule::ExplicitDrop, span, msg, Some(surface));
        }
        rest
    }

    /// The queue operand of `push`/`pop`: a place of type `Queue[T, k]` or `&mut Queue[T, k]`;
    /// `(T, k)`, or `None` when an error was already reported.
    pub(super) fn queue_place(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        what: Builtin,
        q: &Expr,
        span: Span,
    ) -> (Eff, Option<(Ty, Kind)>) {
        if !q.is_place() {
            let msg = format!("`{what}` takes a queue place, not an expression");
            self.err(Rule::Type, q.span, msg);
        }
        let (qt, eff, _) = self.place_ty(ctx, flow, q);
        self.shared_write(ctx, q, span);
        let elem = match &qt {
            Ty::Queue(t, k) => Some(((**t).clone(), *k)),
            Ty::Borrow(Mutability::Mut, b, _) if let Ty::Queue(t, k) = &**b => {
                Some(((**t).clone(), *k))
            }
            Ty::Error | Ty::NewQueue => None,
            _ => {
                let msg = format!("`{what}` needs a queue, found `{qt}`");
                self.err(Rule::Type, span, msg);
                None
            }
        };
        (eff, elem)
    }

    /// A type written in the code `ctx` checks, well-formed (W-Type) and resolved there; `None`
    /// when it is not, reported.
    pub(super) fn written_ty(&mut self, ctx: &Ctx, ty: &Ty, span: Span) -> Option<Ty> {
        let site = Site::code(ctx);
        (self.check_ty_wf_in(ty, Some(ctx), span))
            .then(|| self.resolve_written(Some(ctx), site, ty, span))
            .flatten()
    }
}

/// What R-Store says of a borrow stored where nothing here sees it end.
pub(super) const UNCONFINED: &str =
    "a borrow is stored outside local storage, where its origin cannot be confined";

/// Origins a store hands storage that already holds them, and only through that storage: a
/// callee given `&mut r` that stores into `r` what `r` points at stores nothing new there
/// (`write_back`), so `holders` gain none of `origins` from it.
#[derive(Clone, Copy)]
pub(super) struct Again<'a> {
    pub(super) holders: &'a BTreeSet<usize>,
    pub(super) origins: &'a BTreeSet<usize>,
    /// What the callee may store in one storage the value reaches out of another: each is asked
    /// what it holds or lends itself.
    pub(super) within: &'a BTreeSet<usize>,
}

impl<'p> Checker<'p> {
    /// Where a callee handed `holders` may store, there and past them (`store_reach`), gains
    /// `origins` (a weak update; `gains`), but none of what `again` says is held already.
    pub(super) fn add_origins(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        holders: &Landed,
        origins: &BTreeSet<usize>,
        again: Option<Again<'_>>,
        span: Span,
    ) {
        let nodes = self.store_reach(ctx, flow, holders);
        for (h, kept) in self.gains(ctx, flow, &nodes, origins, again) {
            self.gain_origins(ctx, flow, (h, &[]), &kept, span);
        }
    }

    /// Where a store of type `into` at `place` lands: where the walk of the place ends
    /// (`landing`), and nowhere past a handle, where no `&mut` is written (W-Type clause 15).
    fn lands(&self, ctx: &Ctx, flow: &Flow, place: &Expr, into: &Ty) -> Landed {
        (self.loan_place(ctx, flow, place))
            .map_or_else(Landed::new, |lp| self.landing(ctx, flow, &lp, into))
    }

    /// What each of `nodes` gains of `origins` stored there: only what the place's type may
    /// hold (`may_hold`), or the node's where the place has none, and none of what `again` says
    /// it holds already. Handler storage has no type of its own: with no place's, it may carry
    /// any borrow. A place that carries no borrow gains the region binders among them only where
    /// it may hold their storage unnamed (`keep_origins`).
    pub(super) fn gains(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        nodes: &Landed,
        origins: &BTreeSet<usize>,
        again: Option<Again<'_>>,
    ) -> BTreeMap<usize, BTreeSet<usize>> {
        let mut gains: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (h, at) in nodes.iter().filter(|(h, _)| ctx.stored_into(*h)) {
            // A parameter's referent stands for what the argument points at, typed as the
            // pointee: behind an `&mut Int` no borrow can be stored.
            let (h, at) = (*h, at.as_ref());
            let l = &ctx.locals[h];
            let held = match (&l.kind, l.ty()) {
                (LocalKind::State, _) if !self.state_holds(ctx, h) => Some(&Ty::Unit),
                _ if at.is_some() => at,
                _ if ctx.handler_storage(h) || l.kind == LocalKind::State => None,
                (LocalKind::Referent, Ty::Borrow(_, t, _)) => Some(&**t),
                (_, t) => Some(t),
            };
            let held_here = |o: usize| {
                let own = flow.origins(h);
                o == h
                    || own.contains(&o)
                    || (ctx.gone_past(&Vec::from_iter(own.iter().copied()))).contains(&o)
                    // A loan what it holds already holds ends for it too.
                    || ctx.loan_marker(o) && flow.reach(own).contains(&o)
                    // None moves into storage the `&mut` that reaches it.
                    || (ctx.nodes.loans.get(&o))
                        .is_some_and(|l| {
                            let lies = l.base.iter().flat_map(|&b| ctx.element_storage(b));
                            l.excl && flow.reach(&lies.chain(l.base.iter().copied()).collect()).contains(&h)
                        })
            };
            // Reached by the type of a borrow, or not, it holds none its own type does not.
            let holds = ctx.stood_ty(h).is_none_or(|t| self.carries_borrow(t));
            // Held again only where this very storage holds it: an array and what its element's
            // `&mut` points to are both the argument's own.
            let held_again = |a: &Again<'_>, o: usize| {
                a.holders.contains(&h) && a.origins.contains(&o) && flow.origins(h).contains(&o)
                    || a.within.contains(&o) && (!holds || held_here(o))
            };
            let mut kept: BTreeSet<usize> = (origins.iter().copied())
                .filter(|&o| {
                    !again.as_ref().is_some_and(|a| held_again(a, o))
                        || self.never_held(ctx, flow, h, o)
                })
                .collect();
            match held {
                Some(t) if !self.carries_borrow(t) => {
                    self.keep_origins(ctx, t, &mut kept);
                    if kept.is_empty() {
                        continue;
                    }
                }
                _ => {
                    let typed = at.or(ctx.stood_ty(h));
                    // A range of elements stands for all reached through them alone (R-Disjoint):
                    // where no borrow of an element can be held, what is held is one of that.
                    let (mut held, past): (BTreeSet<usize>, BTreeSet<usize>) =
                        (kept.into_iter()).partition(|&o| self.may_hold(ctx, flow, typed, o));
                    let ranges = past.into_iter().filter(|&o| ctx.is_element(o)).collect();
                    let below = ctx.contents(flow, &ranges).into_iter();
                    held.extend(
                        below
                            .filter(|&o| !ctx.loan_marker(o) && self.may_hold(ctx, flow, typed, o)),
                    );
                    ctx.keep_starts(origins, &mut held);
                    kept = held;
                }
            }
            gains.entry(h).or_default().extend(kept);
        }
        gains
    }

    /// Whether node `h` may hold no borrow of `o`, which a store into it is told of
    /// (`gain_origins`). A loop's body is checked on what its last pass left, where `h` holds
    /// `o` by the store that is to be refused: it is none that `h` holds already.
    fn never_held(&self, ctx: &Ctx, flow: &Flow, h: usize, o: usize) -> bool {
        if ctx.loan_marker(o) || !ctx.locals[h].captured && !ctx.only_gains(h) {
            return false;
        }
        let mut reached = flow.reach(&BTreeSet::from([o])).into_iter();
        if ctx.locals[h].captured {
            // A variant or a range of storage outside the closure is no storage of its own.
            return reached.any(|x| {
                let l = &ctx.locals[x];
                !l.captured && matches!(l.kind, LocalKind::Var(_) | LocalKind::Pending)
            });
        }
        // What the state lends of itself is told of by another rule, where at all.
        let own = OpResult {
            state: true,
            ..OpResult::default()
        };
        ctx.left_behind(flow, reached, own).is_some()
    }

    /// Whether capability state `s` stands for holder positions: its capability's
    /// (`cap_holds`). A state no capability in scope names is any capability's.
    pub(super) fn state_holds(&self, ctx: &Ctx, s: usize) -> bool {
        let mut caps = ctx.scoped_caps().map(|(_, c)| c);
        caps.find(|c| c.state == Some(s))
            .is_none_or(|c| self.cap_holds(c))
    }

    /// Whether storage of type `held` may come to hold a borrow of node `o`, by the type of the
    /// storage `o` stands for (`stood_ty`, `may_borrow_into`); where either has none, it may. A
    /// loan is held where a borrow of its base, or of what lies behind the `&mut`s there
    /// (`Loan::behind`), can be, and a variant node where one of the storage it is of can. A
    /// stand-in is held with any below it: a unit's exits read what came from a parameter off
    /// its referent (`clause_escape`, `param_foots`).
    pub(super) fn may_hold(&self, ctx: &Ctx, flow: &Flow, held: Option<&Ty>, o: usize) -> bool {
        let Some(ht) = held else {
            return true;
        };
        let into = |x: usize| (ctx.stood_ty(x)).is_none_or(|xt| self.idx.may_borrow_into(ht, xt));
        if let Some(loan) = ctx.nodes.loans.get(&o) {
            return loan.base.union(&loan.behind).any(|&b| into(b));
        }
        let stands = |x: &usize| ctx.locals[*x].kind == LocalKind::Referent;
        let x = ctx.variant_of(o).unwrap_or(o);
        into(x)
            || stands(&x)
                && (flow.reach(&BTreeSet::from([x])).into_iter()).any(|y| stands(&y) && into(y))
    }

    /// A store at `span` of a borrow of `origins` in `h`, made by drop glue: none is made in what
    /// outlives the glue, whatever it borrows (what ends with the glue is `gain_origins`'s to
    /// report): that is the caller's storage, who sees no call that says so (R-Store clause 19).
    /// It may be into a payload that a write ends, which the exit tells of (`leave_self`), so it
    /// is told after that (`check_drop_body`).
    pub(super) fn glue_store(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        h: usize,
        origins: &BTreeSet<usize>,
        span: Span,
    ) {
        if ctx.self_ty.is_none()
            || !ctx.only_gains(h)
            || ctx.locals[h].captured
            || origins.iter().all(|&o| ctx.shape_node(o))
        {
            return;
        }
        let reached = flow.reach(origins);
        if ctx
            .left_behind(flow, reached.iter().copied(), OpResult::default())
            .is_none()
        {
            self.glue_stores.insert(span);
        }
    }

    /// Node `h` comes to depend on `origins` by a store at `span`: a borrow stored into it, or
    /// a value stored into the region it owns whose release runs glue reading them. Inside a
    /// closure literal, storage it does not own (captures, parameters' referents) gains only
    /// what lies outside it, and such a store makes the literal one that cannot be handed on
    /// (W-ClosureBorrow). Handler storage outlives the code storing into it (R-Store,
    /// `left_behind`); what a `resume` value borrows lies outside the `with`, beside storage
    /// this code cannot see, so it may gain only loans and shapes (`Ctx::answer`).
    pub(super) fn gain_origins(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        (h, written): (usize, &[Spot]),
        origins: &BTreeSet<usize>,
        span: Span,
    ) {
        if ctx.locals[h].captured && !origins.is_empty() {
            // A borrow of the closure's own locals would outlive them; its loans are no storage.
            let outside = (origins.iter()).all(|&o| ctx.loan_marker(o) || ctx.locals[o].captured);
            match &ctx.closure_stores {
                Some(stores) if outside => stores.set(stores.get() + 1),
                _ => {
                    let msg = format!(
                        "the closure may store a borrow of its own storage into `{}`, which it does not own",
                        ctx.locals[h].label()
                    );
                    self.err(Rule::ClosureBorrow, span, msg);
                }
            }
        }
        let answer = Some(h) == ctx.answer;
        let outer = ctx.only_gains(h);
        let cap_state = outer && ctx.locals[h].kind == LocalKind::State;
        if (answer || outer) && !ctx.locals[h].captured && !origins.is_empty() {
            let bad = if answer {
                (origins.iter().copied()).find(|&o| !ctx.loan_marker(o) && !ctx.shape_node(o))
            } else {
                let reached = flow.reach(origins);
                let none = OpResult::default();
                ctx.left_behind(flow, reached.iter().copied(), none)
            };
            if let Some(o) = bad {
                let it = ctx.storage_label(o);
                let into = if answer {
                    "what a `resume` value borrows, storage outside the `with` that may outlive it"
                } else if cap_state {
                    "what an op of a capability this code was handed lends, which outlives it"
                } else {
                    "`self` or what its fields borrow, which outlive this code"
                };
                let msg = format!("this may store a borrow of {it} into {into}");
                self.err(Rule::Store, span, msg);
            }
        }
        let what = || format!("`{}`", ctx.locals[h].label());
        let refused = self.held_beside((ctx, flow), (Some(h), written), origins, what, span);
        if !refused.is_empty() {
            return;
        }
        flow.record_stores(h, origins, span, false);
        flow.add_origins(&ctx.locals, h, origins.iter().copied());
    }

    /// R-Home at `b.f = v` for a home-relative field `f`: `v` must live in `b`'s home region.
    /// The owner field owns that home rather than living in it: its brand is checked by type
    /// (R-Owner).
    pub(super) fn home_store(&mut self, ctx: &Ctx, place: &Expr, v: &Ty, span: Span) -> bool {
        let ExprKind::Field(b, f) = &place.kind else {
            return false;
        };
        let Some(base) = self.pure_place(ctx, b) else {
            return false;
        };
        let Some((s, Some(home), args)) = self.deref_struct(&base.ty, &mut Eff::default()) else {
            return false;
        };
        let Some(declared) = self.idx.field_ty(s, args, f) else {
            return false;
        };
        if !mentions_home(&declared) || matches!(declared, Ty::Owner(..)) {
            return false;
        }
        let mut got = Vec::new();
        v.regions(&mut got);
        match got.first() {
            Some(r) if r != home => {
                self.home_mismatch(f, v, r, home, span);
                true
            }
            _ => false,
        }
    }

    pub(super) fn owned_value(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        x: &str,
        span: Span,
    ) -> Option<(usize, Ty)> {
        let got = self.owned_local(ctx, flow, x, span)?;
        self.check_deps(ctx, flow, got.0, span);
        Some(got)
    }

    /// Local `x`, which this code owns and may consume here, with its type; what it depends on
    /// is the caller's to check (`check_deps`, or `release_deps` at a release).
    pub(super) fn owned_local(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        x: &str,
        span: Span,
    ) -> Option<(usize, Ty)> {
        let Some(&Binding::Local(id)) = ctx.lookup(x) else {
            self.err(Rule::Name, span, format!("`{x}` is not a value in scope"));
            return None;
        };
        let ty = ctx.locals[id].ty().clone();
        if !self.use_local(ctx, flow, id, true, span) || !self.may_consume(ctx, id, x, span) {
            return None;
        }
        Some((id, ty))
    }

    /// R-Held clause 4: the locals a closure literal's `move(…)` list moves into its task, each
    /// owned here and consumable by this code. A list is written only on a closure literal
    /// handed directly as a `held` argument of a perform (`held_lits`).
    pub(super) fn moved_captures<'m>(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        moves: &'m [Moved],
        lit: ExprId,
    ) -> Vec<(usize, &'m Moved)> {
        let Some(first) = moves.first() else {
            return Vec::new();
        };
        if !self.held_lits.contains(&lit) {
            self.err(
                Rule::Held,
                first.span,
                "a `move(…)` list is written only on a closure literal handed directly as a `held` argument of a `cross` capability's op: only its clause makes a task, which outlives the code that makes it",
            );
        }
        let mut out = Vec::new();
        for (i, m) in moves.iter().enumerate() {
            if moves[..i].iter().any(|n| n.name == m.name) {
                let msg = format!("`{}` is moved twice by this `move(…)` list", m.name);
                self.err(Rule::Move, m.span, msg);
                continue;
            }
            let Some(&Binding::Local(id)) = ctx.lookup(&m.name) else {
                let msg = format!("`{}` in a `move(…)` list names no local", m.name);
                self.err(Rule::Name, m.span, msg);
                continue;
            };
            if self.use_local(ctx, flow, id, true, m.span)
                && self.may_consume(ctx, id, &m.name, m.span)
            {
                out.push((id, m));
            }
        }
        out
    }

    /// W-Move, R-Init at a use of local or `self` field `id`: whether it still holds its value
    /// here. One read (`read`) before it is initialised is R-Init; one moved out on some path
    /// into this point is W-Move (`dead`: a copy value never is, decision 124), and a run-once
    /// callback started on another thread R-Spawn (clause 19).
    pub(super) fn use_local(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        read: bool,
        span: Span,
    ) -> bool {
        let l = &ctx.locals[id];
        if read && flow.uninit.contains_key(&id) {
            let msg = format!("`{}` is read before it is initialised", l.label());
            self.err(Rule::Init, span, msg);
            return false;
        }
        if self.dead(ctx, flow, id) {
            self.moved_use(span, &l.label(), l.ty(), l.moved_at.get());
            return false;
        }
        true
    }

    /// W-Move, R-NoMove: moving the non-copy value of local or `self` field `id` out ends its
    /// node, whether or not it still `held` one (a second move was reported by `use_local`).
    pub(super) fn move_out(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        id: usize,
        held: bool,
        span: Span,
    ) {
        let l = &ctx.locals[id];
        if held && self.may_consume(ctx, id, &l.label(), span) && self.is_fix(l.ty()) {
            let msg = format!(
                "`{}: {}` is `fix`; it cannot be moved after construction",
                l.label(),
                l.ty()
            );
            self.err(Rule::NoMove, span, msg);
        }
        l.moved_at.set(Some(span));
        flow.set(id, false);
    }

    /// W-Move, R-Par: whether code may move or consume local `id` (`x`), which it owns. Not
    /// a closure's capture, which it holds by reference, nor a local the branches of an
    /// enclosing `par` share: each branch would consume it. A copy is not consumed (a `par`
    /// branch takes a copy); a closure takes none. Reports why not.
    fn may_consume(&mut self, ctx: &Ctx, id: usize, x: &str, span: Span) -> bool {
        let l = &ctx.locals[id];
        let (rule, msg) = if l.captured {
            let msg = format!(
                "`{x}` is captured by reference and cannot be moved or consumed in the closure"
            );
            (Rule::Move, msg)
        } else if ctx.beside.shares(id) && !self.local_is_copy(l) {
            let msg = format!(
                "`{x}` is shared by the branches of `par`, which may not move or consume it"
            );
            (Rule::Par, msg)
        } else {
            return true;
        };
        self.err(rule, span, msg);
        false
    }

    /// A consuming form takes local `id`'s value. Of a copy value it takes a copy: the local
    /// stays readable, and keeps what it borrows, until its scope ends (decision 124).
    pub(super) fn consume_local(&self, ctx: &Ctx, flow: &mut Flow, id: usize) {
        if !self.local_is_copy(&ctx.locals[id]) {
            ctx.locals[id].moved_at.set(None);
            flow.set(id, false);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_variant_lit(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        vname: &str,
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        args: &[Expr],
        placed: Option<&str>,
        exp: Option<&Ty>,
        bare: bool,
        span: Span,
    ) -> ExprInfo {
        let (en, v) = self.idx.variant(vname).expect("variant");
        if !caps.is_empty() {
            self.err(
                Rule::Arity,
                span,
                format!("variant `{vname}` takes no capabilities"),
            );
        }
        let bare_nullary = v.fields.is_empty() && args.is_empty();
        if bare && !v.fields.is_empty() {
            self.err(
                Rule::Arity,
                span,
                format!("variant `{vname}` takes {} arguments", v.fields.len()),
            );
            let amb = self.ambient_reg();
            let checked_args = self
                .check_type_args(
                    ctx,
                    &format!("`{}`", en.name),
                    &en.tparams,
                    targs,
                    None,
                    span,
                )
                .unwrap_or_default();
            return ExprInfo::of(self.idx.struct_ty_args(&en.name, amb, checked_args));
        }
        if !bare_nullary && args.len() != v.fields.len() {
            self.err(
                Rule::Arity,
                span,
                format!(
                    "variant `{vname}` takes {} arguments, {} given",
                    v.fields.len(),
                    args.len()
                ),
            );
        }
        let mut acc = Payload::default();
        let mut home = placed.map(str::to_string);
        let hint = expected_home(&en.name, exp);
        let mark = ctx.pending.len();
        let sub = self.literal_subst(ctx, &en.tparams, targs);
        for (i, x) in args.iter().enumerate() {
            let dty = v.fields.get(i).map(|(t, _)| t);
            let at = PayloadAt::Arg { variant: vname, i };
            self.check_payload(ctx, flow, x, dty, &sub, (&mut home, hint), &mut acc, at);
        }
        let lit = (en.name.as_str(), &en.tparams[..]);
        let home = home.or(hint.map(str::to_string));
        self.finish_literal(ctx, flow, mark, acc, lit, targs, home, None, span)
    }

    /// Why `&e` of `e`, no place, has nothing to borrow: a constant with no static says so
    /// (W-Const clause 8).
    fn unlent(&self, e: &Expr) -> &'static str {
        match e.is_constant(&|n| self.idx.variant(n).is_some()) {
            true => {
                "only places can be borrowed, and constants: an `array_repeat` is one only of a literal length, with no `const` in its element, making at most 65536 elements; declare the array as a `const` and borrow that"
            }
            false => "only places can be borrowed",
        }
    }

    /// The borrow `&p` or `&mut p` of by-borrow `match` scrutinee `p`, a payload binder's or a
    /// variant view's (W-FieldLoop clause 6), owing what the borrow expression does: nothing
    /// borrows into a `Gen` node or a `shared` clause's cell (R-GenCheck clause 6, R-SharedState
    /// clause 8), `&mut p` writes `p`, and the borrow takes `p`'s loan (R-Loan clause 14). A
    /// binder borrowing `p` holds its origins, that loan, and the shape of the storage `p` lies
    /// in (R-ShapeStable clause 3).
    pub(super) fn borrow_scrutinee(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        m: Mutability,
        scrutinee: &Expr,
    ) -> Scrutinee {
        if !scrutinee.is_place() {
            let msg = match self.idx.is_static(scrutinee) {
                true => {
                    "`match &p` borrows a place, and a constant is none: bind its borrow first (`let r = &c; match &*r { … }`)"
                }
                false => "only places can be borrowed",
            };
            self.err(Rule::Type, scrutinee.span, msg);
        }
        self.init_read(ctx, flow, scrutinee, scrutinee.span);
        self.no_node_borrow(ctx, m, scrutinee, scrutinee.span);
        self.cell_borrow(ctx, scrutinee, scrutinee.span);
        let (ty, eff, from_self) = self.place_ty(ctx, flow, scrutinee);
        // A place of type `!` is not read through `check_expr`: its path dies here.
        if ty == Ty::Never {
            self.path_dies(ctx, flow, scrutinee.span);
        }
        if m.is_mut() {
            self.write_access(ctx, flow, (scrutinee, true), scrutinee.span);
            self.mut_lend(ctx, scrutinee, scrutinee.span, false);
            self.place_region_writes(ctx, flow, &eff.gets, scrutinee.span);
        }
        let mut o = self.place_origins(ctx, flow, scrutinee);
        // `match &mut p` is an `&mut` of `p`, ending every other loan of it.
        let loan = self.take_loan(ctx, flow, scrutinee, scrutinee, m.is_mut(), false, &mut o);
        let non_unique = self.non_unique_place(ctx, flow, scrutinee, from_self, &eff);
        let storage = self.place_storage(ctx, flow, scrutinee);
        o.extend(self.shape_of(ctx, storage, non_unique));
        Scrutinee {
            ty,
            eff,
            origins: o,
            loan,
            non_unique,
        }
    }

    pub(super) fn check_match(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        mode: MatchMode,
        (scrutinee, arms): (&Expr, &[MatchArm]),
        (id, span): (ExprId, Span),
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let (sty, eff, s_origins, s_owner, non_unique, s_loan) = match mode {
            MatchMode::Borrow(m) => {
                let s = self.borrow_scrutinee(ctx, flow, m, scrutinee);
                (s.ty, s.eff, s.origins, Owner::Foreign, s.non_unique, s.loan)
            }
            MatchMode::Value => {
                let info = self.check_expr(ctx, flow, scrutinee);
                (info.ty, info.eff, info.origins, info.owner, false, None)
            }
        };
        let (named, home, en_args) = match &sty {
            Ty::Named(n, h, a) => (Some(n.as_str()), h.clone(), a.as_slice()),
            _ => (None, None, &[][..]),
        };
        // A by-value `match` on a struct takes it apart (W-Match clause 3): the struct is seen as
        // an enum of one variant named as it is, whose payloads are its fields.
        let strukt =
            (named.filter(|_| mode == MatchMode::Value)).and_then(|n| self.idx.struct_decl(n));
        let view = strukt.map(|s| self.struct_view(s, scrutinee.span));
        let en_opt = match &view {
            Some(v) => Some(v),
            None => named.and_then(|n| self.idx.enum_decl(n)),
        };
        if en_opt.is_none() && !matches!(sty, Ty::Never | Ty::Error) {
            let msg = match named.and_then(|n| self.idx.struct_decl(n)) {
                Some(s) => format!(
                    "a borrowing `match` cannot take struct `{0}` apart: a struct is taken apart by value only (`match e {{ {0}(…) => … }}`); borrow its fields instead",
                    s.name
                ),
                None => format!("`match` scrutinee has type `{sty}`, which is not an enum"),
            };
            self.err(Rule::Type, scrutinee.span, msg);
        }
        let en_sub = en_opt
            .map(|en| subst_for(&en.tparams, en_args))
            .unwrap_or_default();
        let subst = |ty: &Ty| {
            let t = ty.subst_ty(&en_sub);
            match &home {
                Some(h) => t.subst_region(HOME, h),
                None => t,
            }
        };
        let mut seen_variants = HashSet::new();
        for (i, v) in arms.iter().flat_map(|a| &a.pats).enumerate() {
            if let Some(s) = strukt {
                if i > 0 {
                    let msg = format!(
                        "a `match` taking struct `{}` apart has exactly one arm with one pattern",
                        s.name
                    );
                    self.err(Rule::Match, v.variant_span, msg);
                }
            } else if !seen_variants.insert(v.variant.as_str()) {
                self.err(
                    Rule::Match,
                    v.variant_span,
                    format!("variant `{}` is matched more than once", v.variant),
                );
            }
        }
        if let Some(s) = strukt
            && arms.is_empty()
        {
            let msg = format!(
                "a `match` taking struct `{0}` apart has one arm, `{0}(…) => …`",
                s.name
            );
            self.err(Rule::Match, span, msg);
        } else if let Some(en) = en_opt.filter(|_| strukt.is_none()) {
            for v in &en.variants {
                if !seen_variants.contains(v.name.as_str()) {
                    self.err(
                        Rule::Match,
                        span,
                        format!(
                            "`match` on `{}` does not cover variant `{}`",
                            en.name, v.name
                        ),
                    );
                }
            }
        }
        // Taking apart a raw-holding struct with drop glue skips the glue that destroys what its
        // raw storage holds, which no binder owns: only `unsafe` code may (W-Move clause 3).
        if let Some(s) = strukt.filter(|s| s.drop.is_some())
            && ctx.unsafe_depth == 0
            && self.idx.raw_holding(&s.name)
        {
            let msg = format!(
                "cannot take `{sty}` apart outside `unsafe`: `{}` holds a raw pointer and declares `drop`, whose glue alone destroys what its storage holds; consume it through its functions",
                s.name
            );
            self.err(Rule::Move, scrutinee.span, msg);
        }
        if arms.is_empty() {
            self.path_dies(ctx, flow, span);
            return ExprInfo::new(Ty::Never, eff);
        }
        let mut joined_flow: Option<Flow> = None;
        let mut value = ValueJoin::new(eff);
        // Each variant of the scrutinee's enum by name, the first of a name as a search finds.
        let mut variants: HashMap<&str, &VariantDecl> = HashMap::new();
        for v in en_opt.iter().flat_map(|en| &en.variants) {
            variants.entry(v.name.as_str()).or_insert(v);
        }
        // Per arm that does not diverge, the payload ghosts it bound (R-EnsureFact clause 5).
        let mut live = Vec::new();
        for (arm, a) in arms.iter().enumerate() {
            // The declaration of each variant the arm tests; an arm with several binds only `_`.
            let mut vdecl = None;
            let mut wild = Vec::new();
            for p in &a.pats {
                let decl = match en_opt {
                    Some(en) => match variants.get(p.variant.as_str()).copied() {
                        Some(v) => Some(v),
                        None => {
                            let msg = match strukt {
                                Some(s) => format!(
                                    "struct `{0}` is taken apart by the pattern `{0}(…)`, not `{1}`",
                                    s.name, p.variant
                                ),
                                None => format!("`{}` has no variant `{}`", en.name, p.variant),
                            };
                            self.err(Rule::Name, p.variant_span, msg);
                            None
                        }
                    },
                    None => match self.idx.variant(&p.variant) {
                        Some((_, v)) => Some(v),
                        // A dead scrutinee still names its variants, or the struct it takes
                        // apart: well-formedness is not flow.
                        None if sty == Ty::Never && self.idx.struct_decl(&p.variant).is_none() => {
                            self.err(
                                Rule::Name,
                                p.variant_span,
                                format!("no enum declares a variant `{}`", p.variant),
                            );
                            None
                        }
                        None => None,
                    },
                };
                if let Some(v) = decl {
                    let strukt = strukt.is_some();
                    wild.extend(self.check_variant_pat(p, v, mode, non_unique, strukt, &subst));
                }
                vdecl = decl;
            }
            // The last arm takes the incoming flow; `flow` is the arms' join after the loop.
            let mut arm_flow = if arm + 1 == arms.len() {
                std::mem::take(flow)
            } else {
                flow.clone()
            };
            ctx.scopes.push(Scope::default());
            let scope_depth = ctx.scopes.len();
            let mut seen_binders = HashSet::new();
            let binders = match &a.pats[..] {
                [p] => &p.binders[..],
                _ => &[],
            };
            let mut bound_ids = Vec::new();
            let mut parts = Vec::new();
            for (i, (b, bspan)) in binders.iter().enumerate() {
                if b == "_" {
                    continue;
                }
                if !seen_binders.insert(b.as_str()) {
                    self.err(Rule::Name, *bspan, format!("pattern binds `{b}` twice"));
                }
                let raw_ft = vdecl
                    .and_then(|v| v.fields.get(i))
                    .map_or(Ty::Error, |(ft, _)| subst(ft));
                let bty = match mode {
                    MatchMode::Borrow(m) => Ty::Borrow(m, Box::new(raw_ft), None),
                    MatchMode::Value => raw_ft,
                };
                let id = self.declare(ctx, &mut arm_flow, b, bty.clone(), None, *bspan);
                self.bind_home(ctx, id);
                bound_ids.push(id);
                let mut b_origins = s_origins.clone();
                // Nor what another field of the literal taken apart was given.
                if let (MatchMode::Value, Some(s)) = (mode, strukt)
                    && let Some(f) = s.fields.get(i)
                {
                    ctx.only_part(scrutinee, &f.name, &mut b_origins);
                }
                self.keep_origins(ctx, &bty, &mut b_origins);
                // R-Loan: a payload binder borrows the payload's field of the scrutinee's place.
                if let (Some(of), Some(v)) = (s_loan, vdecl) {
                    let expr = scrutinee.id;
                    let at = super::loanstate::LoanAt::Binder {
                        expr,
                        arm,
                        binder: i,
                    };
                    let l = self.binder_loan(ctx, (at, b), &v.name, of);
                    b_origins.insert(l);
                }
                arm_flow.record_stores(id, &b_origins, *bspan, true);
                arm_flow.set_origins(&ctx.locals, id, b_origins);
                arm_flow.set_owner(id, s_owner);
                parts.push((id, i));
            }
            // Each value moved out is what lay at its field: of the place taken apart, or, of a
            // value no name has, of one that stands under the first of them.
            if let (MatchMode::Value, Some(v), Some(&(first, _))) = (mode, vdecl, parts.first())
                && parts
                    .iter()
                    .any(|&(id, _)| self.has_mut_borrow(ctx.locals[id].ty()))
            {
                let whole = (self.route(ctx, &arm_flow, scrutinee))
                    .unwrap_or_else(|| super::loanstate::Route::to(first));
                for (id, i) in parts {
                    let mut r = whole.clone();
                    r.at.push(match strukt.and_then(|s| s.fields.get(i)) {
                        Some(f) => Step::field(&f.name),
                        None => Step::Payload(v.name.as_str().into(), i),
                    });
                    arm_flow.routes.insert(id, r);
                }
            }
            // A by-value arm binding a payload is where its callee's facts on that payload hold
            // (R-EnsureFact clause 5); a payload fact is only of a variant of one payload.
            let ghosts = match (mode, &a.pats[..], &bound_ids[..]) {
                (MatchMode::Value, [p], &[b]) => {
                    self.bind_payload(ctx, &mut arm_flow, scrutinee, (&p.variant, b))
                }
                _ => None,
            };
            // A payload `_` drops is dropped as the arm is entered: an owner in it is released
            // there, with the arms and what follows the `match` live.
            let mut wild_eff = Eff::default();
            if !wild.is_empty() {
                Liveness::push(&mut ctx.live, self.live.after_expr(scrutinee));
                for (t, at) in &wild {
                    let what = Released::Value(format!("the payload of type `{t}` a `_` drops"));
                    let held = (t, &s_origins);
                    let at = (self.at.map(Point::At), *at);
                    wild_eff.join(self.release_value(ctx, &mut arm_flow, held, what, at));
                }
                ctx.live.pop();
            }
            let mut body_info = self.check_arm_body(ctx, &mut arm_flow, &a.body, scope_depth, exp);
            body_info.eff.join(wild_eff);
            self.join_value(&mut value, body_info, "`match` arms", span);
            if !arm_flow.dead {
                live.push((arm, ghosts));
            }
            joined_flow = Some(match joined_flow {
                None => arm_flow,
                Some(prev) => self.merge(ctx, prev, arm_flow, span),
            });
        }
        // The surface's `?`: a `match` whose one arm that does not diverge returns its payload
        // binder stands for the payload's ghosts, as its result (R-EnsureFact clause 5).
        let payload = match &live[..] {
            [(k, Some(gs))] if returns_binder(&arms[*k]) => Some(gs.clone()),
            _ => None,
        };
        match payload {
            Some(ghosts) => {
                let s = super::factstate::Subject {
                    variant: None,
                    ghosts,
                    atoms: Vec::new(),
                };
                ctx.subjects.insert(id, [s].into())
            }
            None => ctx.subjects.remove(&id),
        };
        if let Some(f) = joined_flow {
            *flow = f;
        }
        let mut info = value.finish();
        if flow.dead {
            info.ty = Ty::Never;
        }
        info
    }

    /// One variant of a `match` arm against its declaration (or, `strukt`, the struct it takes
    /// apart, `struct_view`): its arity, a payload borrow through a non-unique path
    /// (R-ShapeStable), and each payload a by-value `_` drops, whose types and spans it returns
    /// (an owner among them is released, `release_value`).
    fn check_variant_pat(
        &mut self,
        p: &VariantPat,
        v: &VariantDecl,
        mode: MatchMode,
        non_unique: bool,
        strukt: bool,
        subst: &dyn Fn(&Ty) -> Ty,
    ) -> Vec<(Ty, Span)> {
        let (what, part) = match strukt {
            true => ("struct", "field"),
            false => ("variant", "payload"),
        };
        if p.binders.len() != v.fields.len() {
            self.err(
                Rule::Arity,
                p.variant_span,
                format!(
                    "{what} `{}` has {} {part}(s), pattern binds {}",
                    v.name,
                    v.fields.len(),
                    p.binders.len()
                ),
            );
        }
        if mode != MatchMode::Value && non_unique && p.binders.iter().any(|(b, _)| b != "_") {
            self.err_shape_stable(p.variant_span);
        }
        if mode != MatchMode::Value {
            return Vec::new();
        }
        let mut out = Vec::new();
        let dropped =
            (p.binders.iter().zip(&v.fields).enumerate()).filter(|(_, ((b, _), _))| b == "_");
        for (i, ((_, bspan), (ft, _))) in dropped {
            let ft = subst(ft);
            if self.is_linear(&ft) {
                self.err(
                    Rule::Linear,
                    *bspan,
                    // Written `_`, left to a `..`, or replaced beside a surface `..base`.
                    match v.names.get(i) {
                        Some(f) => format!(
                            "linear {part} `{f}` of type `{ft}` in `{}` is dropped here",
                            v.name
                        ),
                        None => format!(
                            "linear {part} of type `{ft}` in `{}` is dropped here",
                            v.name
                        ),
                    },
                );
            } else if self.must_destroy(&ft) {
                let instead = match strukt {
                    true => "bind it to a name and `destroy` it",
                    false => {
                        "bind it to a name instead (`Some(x) =>`, or `other =>` for a whole arm), which a surface program destroys where the arm ends, or bind it and `destroy` it"
                    }
                };
                self.err(
                    Rule::ExplicitDrop,
                    *bspan,
                    format!("wildcard `_` drops {part} of type `{ft}`, which must be destroyed, and `_` destroys nothing: {instead}"),
                );
            }
            out.push((ft, *bspan));
        }
        out
    }

    /// Struct `s` seen as an enum of one variant named as it is, whose payloads are its fields in
    /// declaration order: what a by-value `match` taking it apart binds (W-Match clause 3).
    fn struct_view(&self, s: &StructDecl, span: Span) -> EnumDecl {
        let fields = (s.fields.iter()).map(|f| (f.ty.clone(), f.span)).collect();
        EnumDecl {
            exported: s.exported,
            name: s.name.clone(),
            shown: s.shown.clone(),
            destr: s.destr,
            fix: s.fix,
            affine: s.affine,
            copy: s.copy,
            align: s.align,
            variants: vec![VariantDecl {
                name: s.name.clone(),
                shown: s.shown.clone(),
                fields,
                names: s.fields.iter().map(|f| f.name.clone()).collect(),
                span,
            }],
            span,
            tparams: s.tparams.clone(),
        }
    }

    /// The W-Move hint for moving field `e` out of a struct local: take the struct apart
    /// (W-Match clause 3), as a surface program writes it. Empty where the base is no owned
    /// struct local, or one with glue, which only its module takes apart (surface.md §5).
    fn take_apart_hint(&self, ctx: &Ctx, e: &Expr) -> String {
        let ExprKind::Field(base, f) = &e.kind else {
            return String::new();
        };
        let ExprKind::Var(x) = &base.kind else {
            return String::new();
        };
        let Some(&Binding::Local(id)) = ctx.lookup(x) else {
            return String::new();
        };
        let l = &ctx.locals[id];
        let s = match l.ty() {
            Ty::Named(n, ..) if !l.captured => self.idx.struct_decl(n),
            _ => None,
        };
        match s {
            // A tuple struct, fields `_0`, `_1`, …: the surface's tuple struct pattern, or for
            // `std::tuple`'s structs, told by their path, its tuple pattern.
            Some(s)
                if s.drop.is_none()
                    && (s.fields.iter().enumerate()).all(|(i, g)| g.name == format!("_{i}")) =>
            {
                let pat: Vec<&str> = (s.fields.iter())
                    .map(|g| if g.name == *f { "v" } else { "_" })
                    .collect();
                let tuple = (2..=6).any(|n| s.name == format!("Tuple{n}__std__tuple"));
                let (what, head) = match tuple {
                    true => ("tuple", ""),
                    false => ("struct", s.name.as_str()),
                };
                format!(
                    ", or take the {what} apart: `let {head}({}) = {x};`",
                    pat.join(", ")
                )
            }
            Some(s) if s.drop.is_none() => {
                let rest = if s.fields.len() > 1 { ", .." } else { "" };
                format!(
                    ", or take the struct apart: `let {} {{ {f}{rest} }} = {x};`",
                    s.name
                )
            }
            _ => String::new(),
        }
    }

    /// R-ShapeStable diagnostic when a borrow into an enum payload is taken through `scrutinee`.
    pub(super) fn err_shape_stable(&mut self, span: Span) {
        let msg = |r: &str| {
            format!(
                "cannot borrow into an enum payload through a non-unique path (a `{r}`, or `shared` handler state): another alias could change the variant"
            )
        };
        let surface = Some(msg("Ref<T>"));
        self.err_surface(Rule::ShapeStable, span, msg("Ref[r]"), surface);
    }

    /// Checks a `match` arm's body in the scope of its pattern binders and ends that scope with
    /// a block end's obligations (R-Escape): its binders and the regions they own end there.
    pub(super) fn check_arm_body(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        body: &Expr,
        scope_depth: usize,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        // A span's position is where it starts: the arm's end is reported at its body.
        let end = body.span;
        ctx.block_ends
            .push((scope_depth, Point::ArmEnd(body.id), end));
        // A tail `match`'s arm is a return (R-EnsureFact clause 2).
        let returned = ctx.ensures.returns_arm(body.id);
        let delegated = returned && ctx.ensures.delegate(body);
        let info = self.check_expr_expected(ctx, flow, body, expected);
        if returned && !delegated {
            self.check_ensures(ctx, flow, body, body.span);
        }
        ctx.block_ends.pop();
        let ExprInfo {
            ty,
            mut eff,
            origins,
            closure,
            value_gets,
            owner,
            ..
        } = info;
        let (ty, origins) = self.leave_block(
            ctx,
            flow,
            scope_depth,
            Point::ArmEnd(body.id),
            end,
            body.span,
            (ty, origins),
        );
        eff.join(self.end_scope(ctx, flow, (Point::ArmEnd(body.id), end)));
        ExprInfo {
            ty,
            eff,
            origins,
            closure,
            value_gets,
            owner,
            cond: None,
            lent: None,
            exposed: false,
        }
    }

    fn check_return(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        val: Option<&Expr>,
        span: Span,
    ) -> ExprInfo {
        let ret_exp = ctx.ret_ty.clone();
        let (info, val_span) = match val {
            Some(v) => (
                self.check_expr_expected(ctx, flow, v, ret_exp.as_ref()),
                v.span,
            ),
            None => (ExprInfo::of(Ty::Unit), span),
        };
        if ctx.returns_out_of_par() {
            self.err(
                Rule::Par,
                span,
                "`return` cannot exit a `par` branch; the branch is a thread, not a function or clause",
            );
            flow.dead = true;
            return ExprInfo::new(Ty::Never, info.eff);
        }
        if let Some(cl) = &ctx.clause
            && ctx.resume_site
            && !cl.finally
            && cl.kind == Kind::Terminal
        {
            self.err(
                Rule::Conform,
                span,
                "a `terminal` clause cannot `return`; every path must end in an outer terminal op",
            );
        } else if let Some(want) = &ret_exp {
            self.expect_ty(want, &info.ty, val_span);
        }
        if let Some(v) = val {
            self.check_ensures(ctx, flow, v, val_span);
        }
        let target = ((OUTER, false), ctx.body_scope);
        self.check_exit_path(ctx, flow, target, info, span, val_span, "`return`")
    }

    fn check_break(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        label: Option<&str>,
        val: Option<&Expr>,
        span: Span,
    ) -> ExprInfo {
        let Some(target) = self.resolve_loop_target(ctx, label, "break", span) else {
            if let Some(v) = val {
                let _ = self.check_expr(ctx, flow, v);
            }
            flow.dead = true;
            return ExprInfo::of(Ty::Never);
        };
        let (info, val_span) = match val {
            Some(v) => (
                self.check_expr_expected(ctx, flow, v, target.expected.as_ref()),
                v.span,
            ),
            None => (ExprInfo::of(Ty::Unit), span),
        };
        let to = ((target.level, false), target.scope_depth);
        self.check_exit_path(ctx, flow, to, info, span, val_span, "`break`")
    }

    fn check_continue(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        label: Option<&str>,
        span: Span,
    ) -> ExprInfo {
        let Some(target) = self.resolve_loop_target(ctx, label, "continue", span) else {
            flow.dead = true;
            return ExprInfo::of(Ty::Never);
        };
        let to = ((target.level, true), target.scope_depth);
        let unit = ExprInfo::of(Ty::Unit);
        self.check_exit_path(ctx, flow, to, unit, span, span, "`continue`")
    }

    fn resolve_loop_target(
        &mut self,
        ctx: &Ctx,
        label: Option<&str>,
        what: &str,
        span: Span,
    ) -> Option<LoopTarget> {
        let found = match label {
            Some(l) => ctx
                .loops
                .iter()
                .rev()
                .find(|t| t.label.as_deref() == Some(l))
                .cloned(),
            None => ctx.loops.last().cloned(),
        };
        let Some(target) = found else {
            let msg = match label {
                Some(l) => format!("`{what} '{l}` has no enclosing loop `'l` in this body"),
                None => format!("`{what}` is outside any `loop` in this body"),
            };
            self.err(Rule::Exit, span, msg);
            return None;
        };
        if target.par != ctx.beside.par {
            self.err(
                Rule::Par,
                span,
                format!("`{what}` cannot exit a `par` branch"),
            );
            return None;
        }
        Some(target)
    }

    /// Checks a structured exit (`return`, `break`, `continue`) with value `info`, targeting
    /// `(level, is_continue)` and leaving scopes down to `target_scope`. Its value is `!`.
    #[allow(clippy::too_many_arguments)]
    fn check_exit_path(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (target, target_scope): ((Level, bool), usize),
        info: ExprInfo,
        span: Span,
        val_span: Span,
        what: &str,
    ) -> ExprInfo {
        if let Some(gs) = ctx.guard_scope
            && target_scope <= gs
        {
            self.err(
                Rule::OnAbort,
                span,
                format!(
                    "{what} cannot leave an `on_abort` block: it would drop the pending unwind"
                ),
            );
        }
        let ExprInfo {
            ty: val_ty,
            mut eff,
            origins: val_origins,
            value_gets,
            owner,
            ..
        } = info;
        // Pending operands in flight (and in `finally`/drop glue when returning, `self_fields`)
        // are abandoned by the jump without running guards.
        if flow.dead {
            return ExprInfo::new(Ty::Never, eff);
        }
        // A reflected literal's ghost is destroyed by the exit (W-FieldLoop clause 5) unless
        // it is linear.
        for &id in &ctx.pending {
            let l = &ctx.locals[id];
            let (rule, kind) = if self.local_is_linear(l) {
                (Rule::Linear, "linear")
            } else if !l.literal && self.local_must_destroy(l) {
                (Rule::ExplicitDrop, "needs-drop")
            } else {
                continue;
            };
            let msg = format!(
                "{what} abandons pending {kind} value `{}: {}`",
                l.label(),
                l.ty()
            );
            self.err_noted(rule, span, msg, LocalInfo::held_note(l));
        }
        self.crossed_withs_use(ctx, flow, (what, target_scope), span);
        let mut state = flow.fork();
        // A jump to a loop that crosses no `with` runs only the scope ends a block
        // end runs with its facts, so the target keeps what held at the jump (R-OverflowFact
        // clause 6); the loop forgets the body's locals when it takes the exit. So does the
        // `return` of a closure whose body runs where it is called (`run_closure_here`).
        let len = ctx.scopes.len();
        let crosses_with = (ctx.with_scopes.iter()).any(|&d| target_scope < d && d <= len);
        if (target.0 != OUTER || !ctx.layers.is_empty()) && !crosses_with {
            state.facts = flow.facts.clone();
        }
        // A pending operand that holds an owner is released by the jump (R-Owner clause 5).
        for id in ctx.pending.clone() {
            if self.released_owner(ctx, &state, id) {
                let (ty, origins) = (ctx.locals[id].ty().clone(), state.origins(id).clone());
                let held = (&ty, &origins);
                let at = (self.at.map(Point::At), span);
                eff.join(self.release_value(ctx, &mut state, held, Released::Local(id), at));
            }
        }
        // The scopes inside the innermost `with` the exit crosses end here, with a block end's
        // checks for a block's or a `match` arm's scope; the rest end as it crosses each `with`,
        // after its exit ran (`close_exit_scopes`): a child pending in one may start in the
        // cleanup the exit runs first. An exit already recorded to the target past a `with`
        // this one is inside leaves it with the scopes it ended, so this one ends them too.
        let mut closed = ctx.exit_stop(target_scope, ctx.scopes.len());
        if let Some((_, vals)) = flow.exits.get(&target) {
            closed = (vals.iter().map(|v| v.closed)).fold(closed, usize::min);
        }
        let mut vals = ExitVals::one(ExitVal {
            ty: val_ty,
            origins: val_origins,
            owner,
            value_gets,
            span,
            val_span,
            at: self.at,
            closed: ctx.scopes.len() + 1,
        });
        eff.join(self.close_exit_scopes(ctx, &mut state, &mut vals, closed));
        self.join_exit(ctx, &mut flow.exits, target, state, vals, span);
        flow.dead = true;
        ExprInfo::new(Ty::Never, eff)
    }

    /// Ends, on exit path `state` leaving with `vals`, the scopes from just outside those it
    /// ended so far out to depth `to`: a block end's checks for a block's, a `match` arm's or a
    /// counted `for` binder's scope, with the values held, then the owners released at the exit
    /// and the locals ended. Returns the effect of what that runs.
    pub(super) fn close_exit_scopes(
        &mut self,
        ctx: &mut Ctx,
        state: &mut Flow,
        vals: &mut ExitVals,
        to: usize,
    ) -> Eff {
        let mut eff = Eff::default();
        let Some(first) = vals.first() else {
            return eff;
        };
        let (at, span, val_span) = (first.at, first.span, first.val_span);
        let from = vals.iter().map(|v| v.closed).min().unwrap_or(to);
        for depth in (to..from).rev() {
            let block_end = (ctx.block_ends.iter().rev()).find(|&&(d, _, _)| d == depth);
            if let Some(&(_, bid, end)) = block_end {
                let ty = (vals.iter().map(|v| v.ty.clone()))
                    .reduce(|a, b| join_ty(&a, &b).unwrap_or(a))
                    .expect("an exit value");
                let origins = vals
                    .iter()
                    .flat_map(|v| v.origins.iter().copied())
                    .collect();
                let value = (ty, origins);
                let (t, kept) = self.leave_block(ctx, state, depth, bid, end, val_span, value);
                let error = has_error(&t);
                // At its exit a value is no other path's yet: `make_mut` copies none there.
                for v in vals.values_mut() {
                    let v = Rc::make_mut(v);
                    v.origins.retain(|o| kept.contains(o));
                    if error {
                        v.ty = Ty::Error;
                    }
                }
            }
            // Exits joined to one target each release at their own point: the others' points
            // take the same releases on a copy, which reports nothing a first one does not.
            for v in vals.iter().skip(1) {
                if v.at != at {
                    let (vat, vspan) = (v.at.map(Point::At), v.span);
                    let mut copy = state.fork();
                    let _ = self.trial(|c| c.release_owners(ctx, &mut copy, depth, (vat, vspan)));
                }
            }
            eff.join(self.release_owners(ctx, state, depth, (at.map(Point::At), span)));
            self.close_scope(ctx, state, &ctx.scopes[depth - 1], span);
        }
        for v in vals.values_mut().filter(|v| v.closed > to) {
            Rc::make_mut(v).closed = to;
        }
        eff
    }

    /// Ends, on each exit in `flow` that crossed the `with` whose own scope was just
    /// left, the scopes out to the next one it crosses, after that one's exit ran on it.
    pub(super) fn close_crossing_exits(&mut self, ctx: &mut Ctx, flow: &mut Flow) -> Eff {
        let mut eff = Eff::default();
        for t in ctx.crossing_exits(flow) {
            let (mut ef, mut vals) = flow.exits.remove(&t).expect("a crossing exit");
            let to = ctx.exit_stop(ctx.exit_target_scope(t), ctx.scopes.len());
            eff.join(self.close_exit_scopes(ctx, &mut ef, &mut vals, to));
            flow.exits.insert(t, (ef, vals));
        }
        eff
    }

    /// R-IntLit: a literal takes its expected fixed-width type when unsuffixed, or its suffix's
    /// type; out of range is R-IntLit (W-Type on mismatch with expected type).
    fn check_int_lit(
        &mut self,
        n: u64,
        suffix: Option<IntTy>,
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        let target = match (suffix, exp) {
            (Some(it), _) => Some(it),
            (None, Some(Ty::Fixed(it))) => Some(*it),
            (None, _) => None,
        };
        if let Some(it) = target {
            let v = n as i128;
            if !(it.min_val()..=it.max_val()).contains(&v) {
                self.err(
                    Rule::IntLit,
                    span,
                    format!(
                        "integer literal `{n}` is out of range for `{it}` ({}..={})",
                        it.min_val(),
                        it.max_val()
                    ),
                );
            }
            return ExprInfo::of(Ty::Fixed(it));
        }
        if i64::try_from(n).is_err() {
            self.err(
                Rule::IntLit,
                span,
                format!("integer literal `{n}` is out of range for `Int`"),
            );
        }
        ExprInfo::of(Ty::Int)
    }

    /// A float literal takes its suffix's type, else the float type expected, else `f64`; one
    /// that rounds to infinity there is W-Type (systems.md §1.7).
    fn check_float_lit(
        &mut self,
        s: &str,
        suffix: Option<FloatTy>,
        exp: Option<&Ty>,
        span: Span,
    ) -> ExprInfo {
        let ft = match (suffix, exp) {
            (Some(ft), _) => ft,
            (None, Some(Ty::Float(ft))) => *ft,
            (None, _) => FloatTy::F64,
        };
        if ft.lit_bits(s).is_none() {
            let msg = format!("float literal `{s}` rounds to infinity in `{ft}`");
            self.err(Rule::Type, span, msg);
        }
        ExprInfo::of(Ty::Float(ft))
    }

    fn check_binary(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: BinOp,
        a: &Expr,
        b: &Expr,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let arith_exp = exp
            .filter(|t| matches!(t, Ty::Int | Ty::Fixed(_) | Ty::Simd(_, Lane::Int(_))))
            .filter(|_| matches!(op, BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul));
        let ia = self.check_expr_expected(ctx, flow, a, arith_exp);
        let b_exp = if matches!(ia.ty, Ty::Int | Ty::Fixed(_) | Ty::Float(_) | Ty::Simd(..)) {
            Some(&ia.ty)
        } else {
            arith_exp
        };
        let ib = self.check_expr_expected(ctx, flow, b, b_exp);
        let mut eff = ia.eff;
        eff.join(ib.eff);
        match op {
            BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul => {
                let ty = match &ia.ty {
                    Ty::Fixed(_) | Ty::Simd(_, Lane::Int(_)) => {
                        self.expect_ty(&ia.ty, &ib.ty, b.span);
                        ia.ty.clone()
                    }
                    _ => {
                        self.expect_ty(&Ty::Int, &ia.ty, a.span);
                        self.expect_ty(&Ty::Int, &ib.ty, b.span);
                        Ty::Int
                    }
                };
                ExprInfo::new(ty, eff)
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq => {
                match &ia.ty {
                    Ty::Fixed(ta) => self.expect_ty(&Ty::Fixed(*ta), &ib.ty, b.span),
                    // IEEE comparison: NaN is unordered (systems.md §1.7).
                    Ty::Float(ta) => self.expect_ty(&Ty::Float(*ta), &ib.ty, b.span),
                    // By scalar value, which for UTF-8 text is its bytes' order (R-Char).
                    Ty::Char => self.expect_ty(&Ty::Char, &ib.ty, b.span),
                    _ => {
                        self.expect_ty(&Ty::Int, &ia.ty, a.span);
                        self.expect_ty(&Ty::Int, &ib.ty, b.span);
                    }
                }
                ExprInfo::new(Ty::Bool, eff)
            }
        }
    }
}

/// What `check_loop` iterates: a `loop`, which diverges where it may come round
/// (`walk::comes_round`), or a bounded loop, which may run no iteration and does not diverge: a
/// field loop, a reflected literal's field expression, or a
/// counted `for` with its binder.
pub(super) enum LoopShape<'a> {
    Loop,
    Field,
    /// A reflected literal's field expression (W-FieldLoop clauses 3, 5): no exit targets it,
    /// and each iteration's value joins the ghost `ghost` holding the evaluated fields, of
    /// field type `want`, instead of being dropped.
    Lit {
        ghost: usize,
        want: &'a Ty,
    },
    Counted(&'a Counter),
}

/// A by-borrow `match` scrutinee as borrowed (`borrow_scrutinee`): its type and effect, what a
/// binder borrowing it holds, the loan among those, and whether its path is non-unique.
pub(super) struct Scrutinee {
    pub(super) ty: Ty,
    pub(super) eff: Eff,
    pub(super) origins: BTreeSet<usize>,
    pub(super) loan: Option<usize>,
    pub(super) non_unique: bool,
}

/// A counted `for`'s binder, its type, the locals holding its bounds, and whether the upper one
/// is included.
pub(super) struct Counter {
    var: String,
    span: Span,
    ty: Ty,
    lo: usize,
    hi: usize,
    inclusive: bool,
}

/// `arena[c]()`, `tracked_arena[c]()` or `pool[c]()`: a new owner.
fn owner_new(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. }
        if matches!(Builtin::from_name(callee), Some(Builtin::Arena | Builtin::TrackedArena | Builtin::Pool)))
}

/// The home a literal of struct or enum `name` takes from `exp`, the type its position expects,
/// when none of its payloads gives one (R-Home clause 10): `exp`'s own, when it is `name` at
/// a home. A declared payload type's `home`, not yet given its holder's, names no region.
fn expected_home<'t>(name: &str, exp: Option<&'t Ty>) -> Option<&'t str> {
    match exp {
        Some(Ty::Named(n, Some(h), _)) if n == name && h != HOME => Some(h),
        _ => None,
    }
}

impl Ctx {
    /// What the values held since `mark` reach now: a later operand may have retired a variant
    /// node an earlier one depends on (R-ShapeStable).
    pub(super) fn held_origins(&self, flow: &Flow, mark: usize) -> BTreeSet<usize> {
        (self.pending[mark..].iter())
            .flat_map(|&id| flow.origins(id).iter().copied())
            .collect()
    }

    /// Leaves of `origins`, what the literal held by local `e` holds, out what only fields other
    /// than `field` were given. A node that came since stays, but for the loan of a copy of the
    /// literal (`holder_copy`) where `field` holds no `&mut`.
    fn only_part(&self, e: &Expr, field: &str, origins: &mut BTreeSet<usize>) {
        let Some(parts) = self.var_local(e).and_then(|id| self.literal_lets.get(&id)) else {
            return;
        };
        let given = |own: bool, o: &usize| {
            (parts.iter()).any(|p| (p.field == field) == own && p.held.contains(o))
        };
        let muts = parts.iter().any(|p| p.field == field && p.muts);
        let copied = |o: &usize| self.nodes.loans.get(o).is_some_and(|l| l.excl);
        origins.retain(|o| given(true, o) || !given(false, o) && (muts || !copied(o)));
    }

    /// A deferred run an iteration declared in an outer scope (a `held` task)
    /// is still ahead on every way out of the loop that a later iteration takes: each exit
    /// path of the final pass, and each abort path not unwound past its scope, holds what the
    /// back edge `back` holds.
    fn carry_deferred(&self, back: &mut Flow, n0: usize) {
        let carried: Vec<(usize, BTreeSet<usize>)> = (n0..self.locals.len())
            .filter(|&id| self.locals[id].kind.deferred() && back.get(id))
            .map(|id| (id, back.origins(id).clone()))
            .collect();
        let exits = back.exits.values_mut().map(|(f, _)| (None, f));
        let aborts = back.aborted.iter_mut().map(|(&t, f)| (Some(t), f));
        for (target, f) in exits.chain(aborts) {
            if f.dead {
                continue;
            }
            for (id, origins) in &carried {
                if target.is_some_and(|t| self.locals[*id].level > t) {
                    continue;
                }
                f.set(*id, true);
                f.add_origins(&self.locals, *id, origins.iter().copied());
            }
        }
    }

    /// An `Element` node a pass made stands for a range of the storage it lends from and holds
    /// no value (R-Disjoint clause 1), so it ends with the iteration only as a name: on the back
    /// edge, what is declared before the loop and depends on one depends on what the node
    /// depends on (the storage and its shape node) instead, its range forgotten, which a loan
    /// without a place says (`ElementRange::site`). So does the
    /// shared loan a range took (`element_loan`): what depends on it depends on the shared loans
    /// it refines, each of storage the range lies in, which every write that would end it ends.
    /// Not one refining an `&mut`'s loan, which a write through that `&mut` leaves, nor one
    /// refining none. What holds an exclusive one, or a reborrow through it, holds the loans that
    /// refines, of the whole that the call was lent: no name holds those besides, and one that a
    /// range beside this one ended is held again, as this one was not. Where it was, what holds
    /// it ends with the iteration.
    fn widen_iteration_elements(&self, back: &mut Flow, n0: usize) {
        let element = |x: usize| x >= n0 && self.locals[x].kind == LocalKind::Element;
        if back.dead || !(n0..self.locals.len()).any(element) {
            return;
        }
        let shared = |x: usize| (self.nodes.loans.get(&x)).filter(|l| !l.excl);
        let refined = |x: usize| {
            shared(x)
                .filter(|l| x >= n0 && !l.base.is_empty() && l.base.iter().all(|&b| element(b)))
                .map(|l| &l.via)
                .filter(|via| !via.is_empty() && via.iter().all(|&v| shared(v).is_some()))
                .or_else(|| {
                    (self.nodes.loans.get(&x))
                        .filter(|l| l.excl && !l.base.is_empty() && !l.via.is_empty())
                        .filter(|l| l.base.iter().all(|&b| element(b)))
                        .map(|l| &l.via)
                })
        };
        for h in 0..n0 {
            let of = back.origins(h);
            let ended = |&x: &usize| self.ended_loan(x).is_some_and(|l| refined(l).is_some());
            if !of.iter().any(|&x| element(x) || refined(x).is_some()) || of.iter().any(ended) {
                continue;
            }
            let (mut out, mut seen) = (BTreeSet::new(), BTreeSet::new());
            let mut work: Vec<usize> = back.origins(h).iter().copied().collect();
            while let Some(x) = work.pop() {
                if element(x) {
                    if seen.insert(x) {
                        work.extend(back.origins(x).iter().copied());
                        out.extend(self.nodes.elements[&x].site);
                    }
                } else if let Some(via) = refined(x) {
                    if seen.insert(x) {
                        work.extend(back.origins(x).iter().chain(via).copied());
                    }
                } else {
                    out.insert(x);
                }
            }
            back.set_origins(&self.locals, h, out);
        }
    }

    /// What `write_beside` says writes, for a write through local `id`.
    pub(super) fn via(&self, id: usize) -> impl Fn() -> String {
        let by = self.locals[id].label();
        move || format!("this writes, via `{by}`, what a cross-thread child captures")
    }

    /// How a diagnostic names storage node `x` that a value leaving this code reaches.
    pub(super) fn storage_label(&self, x: usize) -> String {
        if Some(x) == self.self_state {
            "the handler's state".to_string()
        } else if self.is_frame(x) {
            "the perform site's frame".to_string()
        } else if Some(x) == self.answer {
            "what a `resume` value borrows".to_string()
        } else {
            format!("`{}`", self.locals[x].label())
        }
    }

    /// Where an exit to a target whose scope is `target_scope`, with scopes up to `from` open,
    /// stops ending them: at the innermost `with` scope it crosses, which it ends
    /// too, else just inside the target.
    pub(super) fn exit_stop(&self, target_scope: usize, from: usize) -> usize {
        (self.with_scopes.iter().rev())
            .find(|&&d| target_scope < d && d <= from)
            .copied()
            .unwrap_or(target_scope + 1)
    }

    /// The scope depth of exit target `t`: the code unit's body for `return`, else the
    /// innermost enclosing loop at its level, which takes the exits to that level first.
    pub(super) fn exit_target_scope(&self, t: (Level, bool)) -> usize {
        if t.0 == OUTER {
            return self.body_scope;
        }
        (self.loops.iter().rev())
            .find(|l| l.level == t.0)
            .map_or(self.body_scope, |l| l.scope_depth)
    }
}

impl Ctx {
    /// Holds an evaluated value its parent has not consumed yet as a pending local (R-Edge,
    /// R-Migrate); returns the mark `release` takes. Plain data holds nothing.
    pub(super) fn hold(
        &mut self,
        flow: &mut Flow,
        info: &ExprInfo,
        what: impl FnOnce() -> String,
        span: Span,
    ) -> usize {
        let mark = self.pending.len();
        if matches!(
            info.ty,
            Ty::Unit
                | Ty::Int
                | Ty::Fixed(_)
                | Ty::Float(_)
                | Ty::Simd(..)
                | Ty::Mask(..)
                | Ty::Bool
                | Ty::Char
                | Ty::Str
                | Ty::Never
                | Ty::Error
        ) {
            return mark;
        }
        let id = self.locals.len();
        let mut l = LocalInfo::new(
            what(),
            LocalKind::Pending,
            info.ty.clone(),
            self.level,
            span,
        );
        l.closure = info.closure.clone();
        self.locals.push(l);
        flow.set(id, true);
        flow.set_origins(&self.locals, id, info.origins.clone());
        self.pending.push(id);
        mark
    }

    /// The parent takes the values held since `mark`: their pending locals hold nothing more.
    pub(super) fn release(&mut self, flow: &mut Flow, mark: usize) {
        for id in self.pending.drain(mark..) {
            flow.set(id, false);
            flow.set_origins(&self.locals, id, BTreeSet::new());
        }
    }

    /// The targets of the structured exits in `flow` that crossed the `with` whose
    /// own scope was just left: they ended the scopes out to it and have more to end, since a
    /// target's scope (a body's, a loop's) encloses the block the `with` is in.
    pub(super) fn crossing_exits(&self, flow: &Flow) -> Vec<(Level, bool)> {
        let len = self.scopes.len();
        (flow.exits.iter())
            .filter(|(_, (_, vals))| vals.iter().any(|v| v.closed == len + 1))
            .map(|(t, _)| *t)
            .collect()
    }
}

/// Whether arm `a` binds one payload and its body is that binder (`Ok(v) => v`, the surface's
/// `?`), through a block binding only literals.
fn returns_binder(a: &MatchArm) -> bool {
    let [p] = &a.pats[..] else {
        return false;
    };
    let [(b, _)] = &p.binders[..] else {
        return false;
    };
    let mut body = &a.body;
    while let ExprKind::Block(blk) = &body.kind
        && let Some(t) = super::facts::transparent_tail(blk)
    {
        body = t;
    }
    matches!(&body.kind, ExprKind::Var(x) if x == b && b != "_")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `LOOP_PASSES` counts every pass of an outermost loop, its nested loops' included, from its
    /// entry: a lone loop counting once to 1 takes 2 passes, one holding such a loop 5 at bb6308c2e,
    /// and the count read after the check is the last outermost loop's alone. The bound admits
    /// exactly `LOOP_PASSES`.
    #[test]
    fn loop_passes_count_an_outermost_loop_from_its_entry() {
        let src = "fn main() -> u32 {
  let i = 0u32;
  loop {
    if i < 1u32 { i = add_proved(i, 1u32); () } else { break }
  };
  let j = 0u32;
  loop {
    if j < 1u32 {
      j = add_proved(j, 1u32);
      let k = 0u32;
      loop {
        if k < 1u32 { k = add_proved(k, 1u32); () } else { break }
      };
      ()
    } else { break }
  };
  j
}";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (d, diags) = crate::check::driver::Driver::check_program(&prog, None);
        assert!(diags.is_empty());
        assert_eq!(d.c.loop_passes, 5);
        assert!(within_passes(LOOP_PASSES, LOOP_PASSES));
        assert!(!within_passes(LOOP_PASSES + 1, LOOP_PASSES));
    }

    /// An exit value whose every origin ends with a block it leaves holds none past that
    /// block (`close_exit_scopes`): `return &i` out of a counted `for` is reported once, where
    /// the binder's scope ends, and the function's result borrows nothing gone.
    #[test]
    fn an_exit_value_drops_the_origins_its_block_ends() {
        let src = "fn f(z: &Int) -> &Int {
    for i in 0..1 { return &i; };
    z
}
fn main() -> Int {
    let z = 5;
    let r = f(&z);
    *r
}";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (_, diags) = crate::check::driver::Driver::check_program(&prog, None);
        let msgs: Vec<&str> = diags.iter().map(|d| d.msg.as_str()).collect();
        assert_eq!(
            msgs,
            ["the value of this block borrows `i`, which ends with it"]
        );
    }
}
