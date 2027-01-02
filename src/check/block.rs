//! Blocks, scope ends and path joins.

use super::edges::{By, Left};
use super::*;
use std::borrow::Cow;
use std::ops::ControlFlow;

impl<'p> Checker<'p> {
    /// Ends the innermost scope at `at` (at `end`), the closing `}` of its block or a `match`
    /// arm's end: what releasing its owners runs (`release_owners`).
    #[must_use]
    pub(super) fn end_scope(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (at, end): (Point, Span),
    ) -> Eff {
        let released = self.release_owners(ctx, flow, ctx.scopes.len(), (Some(at), end));
        let scope = ctx.scopes.last().expect("scope");
        self.close_scope(ctx, flow, scope, end);
        ctx.scopes.pop();
        released
    }

    /// The one implicit release (R-Owner clause 5): a value of type `ty` holding `origins`,
    /// dropped at point `at` (at `span`) without a `destroy` (`who` names it), gives an owner's
    /// storage back through its backings when `releases(ty)`. What it depends on must still be
    /// owned (R-Escape; checked by `unwind` before the locals an abort unwinds end), and it
    /// enters its backings there (`enter_backings`: R-Loan, and R-Migrate for a backing a
    /// migration point left behind). Every point where code drops a value goes through here:
    /// a scope's end, an exit or abort leaving a local or pending operand, a statement's value,
    /// the rest of a projected temporary, the old value of an assignment, and the handler state
    /// a `with` drops at its exit.
    #[must_use]
    pub(super) fn release_value(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        who: Released,
        (at, span): (Option<Point>, Span),
    ) -> Eff {
        // What a local holds, a partly initialised one's fields among it, its caller asked
        // (`may_release`).
        if flow.dead || matches!(who, Released::Value(_)) && !self.releases(ty) {
            return Eff::default();
        }
        if let Some(at) = at {
            self.visit(Edge::Release { at });
        }
        let how = match &who {
            Released::Local(id) => format!("the release of `{}`", ctx.locals[*id].label()),
            Released::Unwound(id) => {
                format!("an abort's release of `{}`", ctx.locals[*id].label())
            }
            Released::Value(what) => format!("the release of {what}"),
        };
        match who {
            Released::Local(id) => {
                let note = Note {
                    span,
                    msg: format!(
                        "`{0}` is released here, through its backing: declare `{0}` in a block of its own, inside the one that holds what its contents borrow",
                        ctx.locals[id].label()
                    ),
                    surface: None,
                };
                self.local_deps(ctx, flow, (id, By::Use), span, vec![note]);
            }
            Released::Value(what) => self.value_deps(ctx, flow, (ty, origins), &what, span),
            Released::Unwound(_) => {}
        }
        self.enter_backings(ctx, flow, origins, (at, span), (Role::Free, Some(ty)), &how)
    }

    /// The owners scope `depth` (1-based) binds, released at `end` where it ends (`release`): the
    /// last declared first, each gone for those before it, whose release may walk storage a
    /// later local owned (R-Owner clause 13).
    #[must_use]
    pub(super) fn release_owners(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        depth: usize,
        end: (Option<Point>, Span),
    ) -> Eff {
        let mut eff = Eff::default();
        if flow.dead {
            return eff;
        }
        let released: Vec<usize> = (ctx.scopes[depth - 1].iter())
            .filter_map(|(_, b)| match *b {
                Binding::Local(id) => Some(id),
                Binding::Cap(_) | Binding::Region(_) => None,
            })
            .filter(|&id| self.released_owner(ctx, flow, id))
            .collect();
        // `close_scope` ends each local with what it still owes, so ownership comes back.
        let mut gone = Vec::with_capacity(released.len());
        for id in released.into_iter().rev() {
            let (ty, origins) = (ctx.locals[id].ty().clone(), flow.origins(id).clone());
            let held = (&ty, &origins);
            eff.join(self.release_value(ctx, flow, held, Released::Local(id), end));
            gone.push((id, flow.give_up(id)));
        }
        for (id, was) in gone {
            flow.take_back(id, was);
        }
        eff
    }

    /// Each `return` of `vals`, on their joined path `f`, releases the owners the unit's
    /// parameters still hold where it is taken. The unit's end, which `f` joins, judges the same
    /// releases, so this only names their points.
    pub(super) fn release_at_returns(&mut self, ctx: &mut Ctx, f: &Flow, vals: &ExitVals) {
        for v in vals {
            let at = (v.at.map(Point::At), v.span);
            let (mut copy, depth) = (f.fork(), ctx.scopes.len());
            let _ = self.trial(|c| c.release_owners(ctx, &mut copy, depth, at));
        }
    }

    /// Ends `scope`, still in `ctx.scopes`, at `end` (the closing `}` of its block, or a
    /// structured exit leaving it).
    pub(super) fn close_scope(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        scope: &[(String, Binding)],
        end: Span,
    ) {
        // A `held` task this scope binds ends here at the latest: what it captures must still
        // be there, and the cross-thread tasks of this block may not write it.
        for (_, b) in scope {
            if let Binding::Local(id) = *b
                && ctx.locals[id].kind == LocalKind::Child
                && flow.get(id)
                && !flow.dead
            {
                self.check_held_deps(ctx, flow, id, end);
            }
        }
        for (name, b) in scope.iter().rev() {
            let Binding::Local(id) = b else { continue };
            let id = *id;
            let dead = flow.dead;
            match self.ends_owing(ctx, flow, id, true) {
                // A partly initialised local cannot be destroyed whole: what it holds would leak.
                Some(init::Held::Part) if !dead => {
                    let msg = format!(
                        "`{name}` ends partly initialised, holding fields that need destruction"
                    );
                    self.err(Rule::Init, end, msg);
                }
                Some(init::Held::Whole) if !dead => {
                    let ty = ctx.locals[id].ty();
                    let rule = self.owed_rule(&ctx.locals[id]);
                    let msg = match rule {
                        Rule::Held => format!(
                            "`held` parameter `{name}` is not made a task on every path: its literal may own moved captures, so `task({name})` takes it exactly once"
                        ),
                        Rule::Linear => format!(
                            "linear value `{name}: {ty}` is not consumed before its scope ends"
                        ),
                        _ => format!(
                            "`{name}: {ty}` reaches scope end without an explicit `destroy`"
                        ),
                    };
                    let note = Note {
                        span: end,
                        msg: format!("the scope of `{name}` ends here"),
                        surface: None,
                    };
                    // A local bound nowhere in the source is reported at the scope end.
                    let at = ctx.locals[id].decl.unwrap_or(end);
                    self.err_noted(rule, at, msg, vec![note]);
                }
                _ => {}
            }
        }
    }

    /// The rule a local still owed where a path ends it breaks (`ends_owing`), wherever the
    /// path ends it: a block's end, a structured exit or an abort path (R-Edge clause 5, which
    /// names an abort's R-Linear R-Edge): R-Held for a `held` parameter not made a task,
    /// R-Linear for a linear value, W-ExplicitDrop for any other.
    pub(super) fn owed_rule(&self, l: &LocalInfo) -> Rule {
        if l.held_param {
            Rule::Held
        } else if self.local_is_linear(l) {
            Rule::Linear
        } else {
            Rule::ExplicitDrop
        }
    }

    /// A block's value carries the origins, closure and stored-callback atoms of its tail;
    /// what its statements produce does not flow out.
    pub(super) fn check_block(&mut self, ctx: &mut Ctx, flow: &mut Flow, b: &Block) -> ExprInfo {
        self.check_block_typed(ctx, flow, b, None)
    }

    pub(super) fn check_block_typed(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        b: &Block,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        Liveness::push(&mut ctx.live, self.live.after_block(b));
        let info = self.check_block_inner(ctx, flow, b, expected);
        ctx.live.pop();
        info
    }

    fn check_block_inner(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        b: &Block,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        ctx.scopes.push(Scope::default());
        let scope_depth = ctx.scopes.len();
        ctx.block_ends.push((scope_depth, Point::End(b.id), b.end));
        let mut eff = Eff::default();
        for s in &b.stmts {
            if self.probe.is_some() {
                self.probe_enter(ctx, flow, probe::Point::Stmt(s));
            }
            match s {
                Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    init,
                    span,
                } => {
                    let want_ty = (ty.as_ref())
                        .map(|want| self.written_ty(ctx, want, *ty_span).unwrap_or(Ty::Error));
                    // `let x: T = uninit`: storage that assignments initialise (R-Init).
                    if let ExprKind::Uninit = init.kind {
                        let t = want_ty.unwrap_or_else(|| {
                            let msg = format!(
                                "`let {name} = uninit` needs a type: `let {name}: T = uninit`"
                            );
                            self.err(Rule::Type, *span, msg);
                            Ty::Error
                        });
                        let id = self.declare(ctx, flow, name, t, None, *span);
                        flow.set(id, false);
                        flow.uninit.insert(id, BTreeSet::new());
                        self.probe_leave();
                        continue;
                    }
                    let place = match &init.kind {
                        ExprKind::Borrow(_, p) => p.is_place(),
                        _ => init.is_place(),
                    };
                    ctx.named = place.then_some(init.id);
                    let init_info = self.check_expr_expected(ctx, flow, init, want_ty.as_ref());
                    ctx.named = None;
                    eff.join(init_info.eff);
                    let ExprInfo {
                        ty: t,
                        origins,
                        closure,
                        owner,
                        ..
                    } = init_info;
                    // A closure meeting a type written `fn(…) within B` is an extent limited by
                    // `B`, entered here, and its edges are `B`'s, as a parameter's are; a
                    // callback it names or calls takes them (R-Envelope clauses 1, 12).
                    if let Some(want) = &want_ty {
                        let who = format!("the closure bound to `{name}`");
                        let c = (closure.as_deref(), &origins);
                        self.envelope_extent((ctx, flow), (&who, want), c, init);
                        let env = self.declared_edges(want);
                        if env != Edges::ALL {
                            let mut calls = ctx.callback_args(std::slice::from_ref(init));
                            if let Some(c) = closure.as_deref() {
                                self.supplied_within(c, (env, Edges::ALL), || who, init.span);
                                calls.extend(c.eff.calls.iter().cloned());
                            }
                            ctx.restrict_callbacks(&calls, env);
                        }
                    }
                    let callback = match &init.kind {
                        ExprKind::Var(x) => ctx.callback_of(x).map(str::to_string),
                        _ => None,
                    };
                    if matches!(t, Ty::Fn(..)) && closure.is_none() && callback.is_none() {
                        let msg = format!(
                            "`{name}` binds a fn value with no known summary: bind a closure literal, or give `{name}` a boxed closure's type, `Box<dyn Fn(…) -> …>`"
                        );
                        self.err_dyn(Rule::FnValue, *span, msg, ty.as_ref().map(|_| *ty_span));
                    }
                    let t = match want_ty {
                        Some(Ty::Error) => Ty::Error,
                        Some(want) => {
                            self.expect_ty(&want, &t, init.span);
                            // An unbranded annotation keeps the owner's brand (R-Owner).
                            match (&want, t.owner_brand()) {
                                (Ty::Owner(_, None, _), Some(r)) => want.branded(r),
                                _ => want,
                            }
                        }
                        None => {
                            let ctor = match t {
                                Ty::NewSlots => Some(("slots", "Slots")),
                                Ty::NewQueue => Some(("queue", "Queue")),
                                _ => None,
                            };
                            if let Some((f, ty)) = ctor {
                                let msg = format!(
                                    "`{name}` binds `{f}()`: write its type, `let {name}: {ty}[T, k] = {f}()`"
                                );
                                self.err(Rule::Type, *span, msg);
                            }
                            t
                        }
                    };
                    let fact = self.affine_of(ctx, flow, init);
                    let bounds = self.result_bounds(ctx, flow, init);
                    let picked = self.picked(ctx, flow, init);
                    let len = self.len_fact(ctx, flow, init);
                    let view = self.view_len(ctx, flow, init);
                    let id = self.declare(ctx, flow, name, t, closure, *span);
                    ctx.locals[id].callback = callback;
                    ctx.locals[id].exposed =
                        init_info.exposed && !self.live.stored(init.id.item, name);
                    ctx.bind_fact(flow, id, fact);
                    flow.bind_result_bounds(id, bounds);
                    ctx.bind_picked(flow, id, picked);
                    self.bind_len_fact(ctx, flow, id, len);
                    self.bind_view_fact(ctx, flow, id, view);
                    self.tie_subjects(ctx, flow, id, init);
                    self.tie_parts(ctx, id, init);
                    flow.record_stores(id, &origins, *span, true);
                    flow.set_origins(&ctx.locals, id, origins);
                    flow.set_owner(id, owner);
                    self.bind_home(ctx, id);
                    self.note_let(ctx, id, init);
                }
                Stmt::Expr(e) => {
                    let ExprInfo {
                        ty: t,
                        eff: x,
                        origins,
                        ..
                    } = self.check_expr(ctx, flow, e);
                    eff.join(x);
                    // A `!` value ended the path where it was produced (`check_expr_full`).
                    // It is dropped where the statement ends: what follows it is live there.
                    if t != Ty::Never {
                        Liveness::push(&mut ctx.live, self.live.after_expr(e));
                        let at = (Some(Point::At(e.id)), e.span);
                        eff.join(self.dropped_value(ctx, flow, (&t, &origins), at));
                        ctx.live.pop();
                    }
                }
            }
            self.probe_leave();
        }
        let tail = match &b.tail {
            Some(t) => {
                if self.probe.is_some() {
                    self.probe_enter(ctx, flow, probe::Point::Tail(t));
                }
                // The function body's tail is a return (R-EnsureFact clause 2), judged at the
                // tails of the blocks it is made of where it is a tail `if` or block.
                let returned = ctx.ensures.returns_from(b.id);
                let delegated = returned && ctx.ensures.delegate(t);
                let mut info = self.check_expr_expected(ctx, flow, t, expected);
                if returned && !delegated {
                    self.check_ensures(ctx, flow, t, t.span);
                }
                self.probe_leave();
                eff.join(std::mem::take(&mut info.eff));
                info
            }
            None => ExprInfo::of(Ty::Unit),
        };

        // A block whose statements only bind literals its tail does not read (`transparent_tail`)
        // and that binds nothing else ends with no code of its own: its tail's paths, if it is
        // a condition, are the block's (`Cond`), its own locals ended on each.
        let scope = &ctx.scopes[scope_depth - 1];
        let bare = super::facts::transparent_tail(b).is_some() && scope.len() == b.stmts.len();
        let lets: Vec<usize> = (scope.iter())
            .filter_map(|(_, x)| match *x {
                Binding::Local(id) => Some(id),
                _ => None,
            })
            .collect();
        let ExprInfo {
            ty,
            origins,
            closure,
            value_gets,
            owner,
            cond,
            exposed,
            ..
        } = tail;
        let cond = cond.filter(|_| bare).map(|c| match c {
            Cond::Split(mut paths) => {
                for &id in &lets {
                    paths.when_true.set(id, false);
                    paths.when_false.set(id, false);
                }
                Cond::Split(paths)
            }
            tested => tested,
        });
        let (ty, out_origins) = self.leave_block(
            ctx,
            flow,
            scope_depth,
            Point::End(b.id),
            b.end,
            b.tail.as_ref().map_or(b.end, |t| t.span),
            (ty, origins),
        );
        ctx.block_ends.pop();
        eff.join(self.end_scope(ctx, flow, (Point::End(b.id), b.end)));
        let owner = if ty == Ty::Never { Owner::Fresh } else { owner };
        ExprInfo {
            ty,
            eff,
            origins: out_origins,
            closure,
            value_gets,
            owner,
            cond,
            lent: None,
            exposed,
        }
    }

    /// The path dies at `span` (a value of type `!`, a `loop` no `break` leaves, an empty
    /// `match`), so no later use or scope end checks what is still owed on it, here or by the
    /// frame a closure captured it from. A region released earlier on the path was released
    /// with each of those values live, so none may name it (R-Escape, core.md §8.1 (b)). A
    /// child that may run on another thread keeps running while the path never ends its block.
    pub(super) fn path_dies(&mut self, ctx: &Ctx, flow: &mut Flow, span: Span) {
        if flow.dead {
            return;
        }
        flow.dead = true;
        for id in ctx.in_scope() {
            let l = &ctx.locals[id];
            if !flow.get(id) || !self.owed(l) {
                continue;
            }
            let mut regions = Vec::new();
            l.ty().regions(&mut regions);
            let ended = regions.iter().find(|r| {
                (ctx.region_binder(r)).is_some_and(|b| self.dead(ctx, flow, b))
                    && !self.idx.owns_region(l.ty(), r)
            });
            if let Some(r) = ended {
                let msg = format!(
                    "`{}: {}` is still owed where this path ends, after the owner of region `{r}` ended on it",
                    l.label(),
                    l.ty()
                );
                self.err(Rule::Escape, span, msg);
            }
        }
        let children = (ctx.in_scope()).filter(|&c| ctx.locals[c].kind.deferred() && flow.get(c));
        for c in children.collect::<Vec<_>>() {
            if let Some(lost) = self.joined(ctx, flow, c) {
                self.joined_err(ctx, c, lost, span);
            }
        }
    }

    /// R-Linear / W-ExplicitDrop for a value nothing receives: a statement's, or a `loop`
    /// body's, which every iteration drops. An owner it holds is released there
    /// (`release_value`).
    #[must_use]
    pub(super) fn dropped_value(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (t, origins): (&Ty, &BTreeSet<usize>),
        (at, span): (Option<Point>, Span),
    ) -> Eff {
        let (rule, msg) = if self.is_linear(t) {
            let msg = format!("linear value of type `{t}` is discarded");
            (Rule::Linear, msg)
        } else if self.must_destroy(t) {
            let msg = format!("value of type `{t}` is discarded without `destroy`");
            (Rule::ExplicitDrop, msg)
        } else {
            let what = Released::Value(format!("the discarded value of type `{t}`"));
            return self.release_value(ctx, flow, (t, origins), what, (at, span));
        };
        let forget = vec![answer_cause(t, IfaceStep::AnswerForget)];
        self.err_blamed(rule, span, msg, Vec::new(), forget);
        Eff::default()
    }

    /// W-Move: a use of moved local `x` of type `t`, moved out at `moved` when a move did it;
    /// were `t` an abstract answer the bound makes copy, the first use would not have moved it.
    pub(super) fn moved_use(&mut self, span: Span, x: &str, t: &Ty, moved: Option<Span>) {
        let msg = format!("use of moved value `{x}`");
        let copy = vec![answer_cause(t, IfaceStep::AnswerCopy)];
        let notes = (moved.into_iter())
            .map(|span| Note {
                span,
                msg: format!("`{x}` was moved here"),
                surface: None,
            })
            .collect();
        self.err_blamed(Rule::Move, span, msg, notes, copy);
    }

    /// The origins of `&place`: the place's root and everything the root currently reaches, or
    /// only the latter when the place reaches through a borrow the root is, or through one held
    /// in a part of the root that has no origins (`&*h.a` and `&h.a.n`, `h.a` a static's borrow;
    /// W-Const clause 7), which are then none. A path of a handler's `self`
    /// borrows its state (R-Loan), drop glue's `self` whole its storage, and, through a borrow
    /// field, what the fields borrow; in `finally` and drop glue, which own `self`'s fields,
    /// also the field it lies in (all of them for `&self`), which a move or `destroy` of that
    /// field ends.
    pub(super) fn place_origins(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> BTreeSet<usize> {
        if self_rooted(place) {
            let field = self_field_path(place).or_else(|| self.unique_self_field(ctx, place));
            let whole = field.is_none() && matches!(place.kind, ExprKind::Var(_));
            // Below a shared deref the path borrows no state, but still lies in what its field
            // carries (`self_root_field`).
            let mut out = ctx.self_origins(field, whole);
            // What the fields borrow is nothing to a field that can hold no borrow of it.
            if let Some(d) = ctx.self_deps
                && self_field_path(place).is_some_and(|f| self.holds_own_alone(ctx, f))
            {
                out.remove(&d);
            }
            out.extend(ctx.self_backs_of(super::walk::self_root_field(place), false));
            // Past a counted handle it still lies in what the owned field keeps, as `&*r` of a
            // local does.
            if let Some(owned) = &ctx.self_fields {
                out.extend(
                    self.keeping_self_field(ctx, place)
                        .and_then(|f| owned.get(f)),
                );
            }
            return out;
        }
        let Some(id) = ctx.place_root_local(place) else {
            return BTreeSet::new();
        };
        // An `Element` node's own origins never change, so it stands for what it reaches: kept
        // as the frontier, a borrow through it reaches only its range (R-Disjoint atoms).
        let mut out = ctx.reach_atoms(flow, flow.origins(id));
        let of_static = || {
            flow.origins(id).is_empty()
                && !matches!(place.kind, ExprKind::Var(_))
                && (self.loan_place(ctx, flow, place)).is_some_and(|lp| lp.of_static())
        };
        if !ctx.through_root_borrow(place, id) && !of_static() {
            out.insert(id);
        }
        out
    }

    /// Whether field `f` of the state a clause runs on leads nowhere but into itself: it holds no
    /// borrow, no owner, and no handle into storage its type names.
    fn holds_own_alone(&self, ctx: &Ctx, f: &str) -> bool {
        let field = (ctx.clause.as_ref()).and_then(|c| c.fields.iter().find(|p| p.name == f));
        field.is_some_and(|p| {
            let mut named = BTreeSet::new();
            (self.idx).named_storage(&p.ty, self.scope.tparams.tps(), &mut named);
            named.is_empty() && !self.carries_borrow(&p.ty) && !self.idx.may_carry(&p.ty)
        })
    }

    /// Design decision 84 [from Rust: a reborrow through `&'a mut &'b mut T` lives for `'a`]:
    /// the field of `self` a borrow of `place` reaches its storage from through fields, `&mut`s
    /// and `Box`es only. Such a reborrow is a borrow of the state holding that `&mut` (R-Loan
    /// clause 23), as `&self.f` is: `None` once the path dereferences anything else (an `&`, a
    /// handle), past which nothing writes through the state and the reborrow keeps the target's
    /// origins.
    fn unique_self_field<'e>(&self, ctx: &Ctx, place: &'e Expr) -> Option<&'e str> {
        let mut p = place;
        loop {
            if let Some(f) = super::walk::self_field(p) {
                return Some(f);
            }
            match &p.kind {
                ExprKind::Field(b, _) => p = b,
                ExprKind::Deref(b, _) => match &*self.pure_place(ctx, b)?.ty {
                    Ty::Borrow(Mutability::Mut, ..) | Ty::Boxed(..) => p = b,
                    _ => return None,
                },
                _ => return None,
            }
        }
    }

    /// The field of `self` that keeps the storage `place` lies in: reached through fields, boxes
    /// and counted handles only.
    fn keeping_self_field<'e>(&self, ctx: &Ctx, place: &'e Expr) -> Option<&'e str> {
        let mut p = place;
        loop {
            if let Some(f) = super::walk::self_field(p) {
                return Some(f);
            }
            match &p.kind {
                ExprKind::Field(b, _) => p = b,
                ExprKind::Deref(b, caps) if caps.is_empty() => {
                    match &*self.pure_place(ctx, b)?.ty {
                        Ty::Boxed(..) | Ty::Rc(..) => p = b,
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    /// The origins of a value read out of `place` (a field or a deref): whatever its root
    /// reaches now, through the current origins of what it borrows, so a store made through
    /// another alias after the borrow was taken is seen. Read out of `self`: whatever `*self`
    /// (the stand-in of what the handler's fields borrow) and, out of a field
    /// that holds an owner, its backings reach, at every depth, as out of a parameter: a value
    /// read below a shared position of a field (an `&mut` out of `& &Rc` behind `self.h`)
    /// holds the stand-in it lies in, which T3 and a write through a copy of it find there
    /// (decision 7315). Read through the referent of an unlent clause's one parameter
    /// (`ClauseCtx::contents_read`), or of the parameter of a running `with_lock`'s callback,
    /// which holds no borrow of itself: what it holds, not the referent (R-HandOut clause 7),
    /// as a perform site reads an unlent result. Past a handle:
    /// also what stores through other copies gave the region of every `Gen` node and `Ref`
    /// target the place passes (`stored_in`).
    pub(super) fn read_origins(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> BTreeSet<usize> {
        let mut read = self.root_read(ctx, flow, place);
        let mut elem = None;
        self.visit_cells(ctx, place, |_, c| {
            if let Some(r) = c.region()
                && let Some(p) = elem.get_or_insert_with(|| self.pure_place(ctx, place))
            {
                read.extend(self.stored_in(ctx, flow, r, &p.ty));
            }
            ControlFlow::Continue(())
        });
        read
    }

    /// Whether callee `f` can leave none of the borrows its parameters are in what they point
    /// to, but only values that storage held: what each points to borrows inside type
    /// parameters' values alone, and in none of a type parameter that other code `f` runs may
    /// put a borrow in (`lent_tparams`).
    pub(super) fn stores_values_only(&self, f: &Callee<'_>) -> bool {
        let lent = self.lent_tparams(f);
        f.params.iter().all(|p| {
            let mut named = Vec::new();
            super::tywalk::ty_params(&p.ty, &mut named);
            !self.borrows_concretely(super::tywalk::strip_borrows(&p.ty))
                && (self.idx.plain_through_shared(&p.ty) || !named.iter().any(|n| lent.contains(n)))
        })
    }

    /// The type parameters of callee `f` in whose values an op or callback `f` runs may put a
    /// borrow `f` lends it, by what each is declared to take and answer: one it is handed
    /// `&mut` beside another borrow, one it answers an `&mut` or a declared borrow into, one it
    /// answers when a type of its own stands for a borrow it is handed. An op handed `&T`s that
    /// answers a number (`Eq`, `Ord`, `Hash`) puts none anywhere, nor one that answers a `T` of
    /// a written borrow alone (`Clone`), which hands out no borrow of it (R-HandOut).
    fn lent_tparams(&self, f: &Callee<'_>) -> Vec<String> {
        let names = |t: &Ty, out: &mut Vec<String>| super::tywalk::ty_params(t, out);
        // An `&mut` it writes, not one a type parameter may stand for.
        let lends_mut = |t: &Ty| {
            let mut named = Vec::new();
            names(t, &mut named);
            let sub: Vec<(String, Ty)> = named.into_iter().map(|n| (n, Ty::Unit)).collect();
            self.idx
                .has_mut_borrow_with(&t.subst_ty(&sub), TParams::NONE)
        };
        // Per parameter its type here and whether the declaration writes it as a type of its
        // own; the answer's type here and whether it declares what it borrows.
        let code = |params: &[(Ty, bool)], ret: &Ty, declared: bool, lent: &mut Vec<String>| {
            let borrows = |t: &Ty| matches!(t, Ty::Borrow(..)) || self.borrows_concretely(t);
            let handed = params.iter().filter(|(t, _)| borrows(t)).count();
            if declared || lends_mut(ret) || params.iter().any(|(t, own)| *own && borrows(t)) {
                names(ret, lent);
                if lends_mut(ret) {
                    params.iter().for_each(|(t, _)| names(t, lent));
                }
            }
            if handed > 1 {
                (params.iter().filter(|(t, _)| lends_mut(t))).for_each(|(t, _)| names(t, lent));
            }
        };
        let ops = |effect: &str, args: Vec<Ty>, lent: &mut Vec<String>| {
            let Some(e) = self.idx.effect_decl(effect) else {
                return;
            };
            let sub = subst_for(&e.tparams, &self.effect_args(effect, args));
            for op in &e.ops {
                let params: Vec<(Ty, bool)> = (op.params.iter())
                    .map(|p| (p.ty.subst_ty(&sub), matches!(p.ty, Ty::Param(_))))
                    .collect();
                let declared = op.ret.declared_origins().is_some();
                code(&params, &op.ret.subst_ty(&sub), declared, lent);
            }
        };
        let mut lent = Vec::new();
        for c in f.caps {
            let args = c.effect_args.iter().map(|(t, _)| t.clone()).collect();
            ops(&c.effect, args, &mut lent);
        }
        for p in f.tparams {
            for b in &p.bound.canon {
                let args = std::iter::once(Ty::Param(p.name.clone()))
                    .chain(b.args.iter().map(|(t, _)| t.clone()))
                    .collect();
                ops(&b.effect, args, &mut lent);
            }
        }
        for p in f.params.iter().filter(|p| self.idx.holds_code(&p.ty)) {
            match &p.ty {
                Ty::Fn(g) => {
                    let params: Vec<(Ty, bool)> =
                        g.params.iter().map(|t| (t.clone(), true)).collect();
                    code(&params, &g.ret, false, &mut lent);
                }
                t => names(t, &mut lent),
            }
        }
        lent.extend(
            (f.tparams.iter())
                .filter(|p| p.bound.reflect.is_some())
                .map(|p| p.name.clone()),
        );
        lent
    }

    /// Of a borrow holding `origins`, those of a value of a type parameter read out of what it
    /// points to: all but the marks of the borrow itself (`LocalKind::Lent`), unless storage it
    /// reaches that may hold such a value (`Index::holds_param`) came to hold one.
    pub(super) fn past_borrow(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mark = |x: &usize| ctx.locals[*x].kind == LocalKind::Lent;
        if !origins.iter().any(mark) {
            return origins.clone();
        }
        let rest: BTreeSet<usize> = origins.iter().copied().filter(|x| !mark(x)).collect();
        let held: BTreeSet<usize> = (flow.reach(&rest).into_iter())
            .filter(|x| !mark(x) && !ctx.loan_marker(*x) && !ctx.is_element(*x))
            .filter(|&x| (ctx.stood_ty(x)).is_none_or(|t| self.idx.holds_param(t)))
            .flat_map(|x| flow.origins(x).iter().copied().filter(mark))
            .collect();
        (origins.iter().copied())
            .filter(|x| !mark(x) || held.contains(x))
            .collect()
    }

    /// `read_origins` through the place's root alone.
    fn root_read(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> BTreeSet<usize> {
        if self_rooted(place) {
            return flow.reach(&ctx.state_read_origins(place));
        }
        let Some(id) = ctx.place_root_local(place) else {
            return BTreeSet::new();
        };
        let mut part = Cow::Borrowed(flow.origins(id));
        ctx.only_field(place, &mut part);
        let origins = &*part;
        // Of a running `with_lock`'s parameter, the payload (W-ClosureBorrow clause 9).
        let payload = || {
            let run = ctx.locks.iter().find(|run| run.lent.first() == Some(&id))?;
            (run.lent.get(1).copied()).filter(|&r| ctx.locals[r].kind == LocalKind::Referent)
        };
        let held = (ctx.clause.as_ref())
            .and_then(|c| c.contents_read)
            .or_else(payload)
            .filter(|r| origins.contains(r) && ctx.through_root_borrow(place, id))
            .filter(|&r| !flow.reach(flow.origins(r)).contains(&r));
        let read = match held {
            None => flow.reach(origins),
            Some(r) => {
                let read = (origins.iter().copied())
                    .filter(|&x| x != r)
                    .chain(flow.origins(r).iter().copied())
                    .collect();
                flow.reach(&read)
            }
        };
        // A value that borrows only inside a type parameter's holds what the storage held, not
        // a borrow of it (R-Store clause 19).
        let value = ctx.through_root_borrow(place, id)
            && read.iter().any(|&x| ctx.locals[x].kind == LocalKind::Lent)
            && (self.pure_place(ctx, place)).is_some_and(|p| !self.borrows_concretely(&p.ty));
        match value {
            true => self.past_borrow(ctx, flow, &read),
            false => read,
        }
    }

    /// Joins two paths, component by component: `merge` names every field of `Flow`, so a
    /// component added there needs its join here (research/run-order.md §4.2: one state, one
    /// join). Their recorded abort and exit paths join per target, even where one path is dead:
    /// it may have aborted or left before it died. A dead path adds nothing else.
    pub(super) fn merge(&mut self, ctx: &mut Ctx, a: Flow, b: Flow, span: Span) -> Flow {
        // What a pointer one path re-pointed held on the other, which the joined origins alone
        // no longer say (`Ctx::held_past`).
        let past = match a.dead || b.dead {
            true => Vec::new(),
            false => ctx.held_past(&a, &b),
        };
        let Flow {
            owned: a_owned,
            maybe: a_maybe,
            origins: a_origins,
            dead: a_dead,
            stores: a_stores,
            elided_gains: a_gains,
            mut aborted,
            mut unwinding,
            abort_why: a_why,
            stale: a_stale,
            owners: a_owners,
            mut exits,
            facts: a_facts,
            uninit: a_uninit,
            routes: a_routes,
        } = a;
        let Flow {
            owned: b_owned,
            maybe: b_maybe,
            origins: b_origins,
            dead: b_dead,
            stores: b_stores,
            elided_gains: b_gains,
            aborted: b_aborted,
            unwinding: b_unwinding,
            abort_why: b_why,
            stale: b_stale,
            owners: b_owners,
            exits: b_exits,
            facts: b_facts,
            uninit: b_uninit,
            routes: b_routes,
        } = b;
        // A map both paths still share holds the same paths: joined with itself, as it is.
        if !Shared::same(&aborted, &b_aborted) {
            for (t, fb) in b_aborted.into_inner() {
                self.join_aborted(ctx, &mut aborted, t, fb, span);
            }
        }
        if !Shared::same(&unwinding, &b_unwinding) {
            for (stop, paths) in b_unwinding.into_inner() {
                for (key, u) in paths {
                    self.join_unwinding(ctx, &mut unwinding, stop, key, u, span);
                }
            }
        }
        if !Shared::same(&exits, &b_exits) {
            for (t, (fb, vb)) in b_exits.into_inner() {
                self.join_exit(ctx, &mut exits, t, fb, vb, span);
            }
        }
        if a_dead {
            return Flow {
                owned: b_owned,
                maybe: b_maybe,
                origins: b_origins,
                dead: b_dead,
                stores: b_stores,
                elided_gains: b_gains,
                aborted,
                unwinding,
                abort_why: b_why,
                stale: b_stale,
                owners: b_owners,
                exits,
                facts: b_facts,
                uninit: b_uninit,
                routes: b_routes,
            };
        }
        if b_dead {
            return Flow {
                owned: a_owned,
                maybe: a_maybe,
                origins: a_origins,
                dead: false,
                stores: a_stores,
                elided_gains: a_gains,
                aborted,
                unwinding,
                abort_why: a_why,
                stale: a_stale,
                owners: a_owners,
                exits,
                facts: a_facts,
                uninit: a_uninit,
                routes: a_routes,
            };
        }
        let uninit = self.join_uninit(ctx, (a_uninit, &a_owned), (b_uninit, &b_owned), span);
        let (owned, maybe) = self.join_owned(ctx, (a_owned, a_maybe), (&b_owned, b_maybe), span);
        // A loan one path alone took is held as that path says.
        let taken = |l: &usize| ctx.nodes.loans.contains_key(l);
        let mut routes = a_routes;
        routes.retain(|l, r| b_routes.get(l) == Some(r) || taken(l) && b_origins.is_unheld(*l));
        for (l, r) in b_routes {
            if taken(&l) && a_origins.is_unheld(l) {
                routes.entry(l).or_insert(r);
            }
        }
        // A borrow may hold what either predecessor stored, first stored where either did.
        let mut origins = a_origins;
        origins.join(&b_origins);
        for (x, l) in past {
            let p = ctx.past_node(l);
            origins.add(&ctx.locals, x, [p]);
        }
        let mut stores = a_stores;
        for (k, s) in b_stores {
            stores.entry(k).or_insert(s);
        }
        let mut elided_gains = a_gains;
        elided_gains.extend(b_gains);
        let mut abort_why = a_why;
        abort_why.union(b_why);
        let mut stale = a_stale;
        join_stale(&mut stale, &b_stale);
        // A missing owner is foreign, which joins to foreign.
        let owners = (a_owners.iter())
            .filter_map(|(&id, &o)| b_owners.get(&id).map(|&p| (id, o.join(p))))
            .collect();
        Flow {
            owned,
            maybe,
            origins,
            dead: false,
            stores,
            elided_gains,
            abort_why,
            stale,
            owners,
            facts: factstate::Facts::join(&a_facts, &b_facts),
            uninit,
            routes,
            aborted,
            unwinding,
            exits,
        }
    }

    /// Joins abort path `u`, stopped at the `with` at level `stop`, into the one `unwinding`
    /// holds for the same abort (`key`), if any.
    pub(super) fn join_unwinding(
        &mut self,
        ctx: &mut Ctx,
        unwinding: &mut BTreeMap<Level, BTreeMap<UnwindKey, Unwinding>>,
        stop: Level,
        key: UnwindKey,
        mut u: Unwinding,
        span: Span,
    ) {
        let paths = unwinding.entry(stop).or_default();
        if let Some(prev) = paths.remove(&key) {
            u.why.union(prev.why);
            u.uninit.extend(prev.uninit);
            u.carried.join(prev.carried);
            u.state = self.merge(ctx, prev.state, u.state, span);
        }
        paths.insert(key, u);
    }

    /// Joins path `f` into the abort path `aborted` holds for target `t`, if any.
    pub(super) fn join_aborted(
        &mut self,
        ctx: &mut Ctx,
        aborted: &mut BTreeMap<Level, Flow>,
        t: Level,
        f: Flow,
        span: Span,
    ) {
        let joined = match aborted.remove(&t) {
            Some(prev) => self.merge(ctx, prev, f, span),
            None => f,
        };
        aborted.insert(t, joined);
    }

    /// The abort paths that structured exits crossing the `with` at level `w` took on their way
    /// (in a `finally` they ran): those to the `with` and those stopped at it, moved from each
    /// exit's path in `flow.exits` to `flow`'s, where the `with` takes up its own.
    pub(super) fn claim_exit_aborts(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        w: Level,
        span: Span,
    ) {
        let mut aborted = Vec::new();
        let mut unwinding = Vec::new();
        for (ef, _) in flow.exits.values_mut() {
            aborted.extend(ef.aborted.remove(&w));
            unwinding.extend(ef.unwinding.remove(&w));
        }
        for f in aborted {
            self.join_aborted(ctx, &mut flow.aborted, w, f, span);
        }
        for (key, u) in unwinding.into_iter().flatten() {
            self.join_unwinding(ctx, &mut flow.unwinding, w, key, u, span);
        }
    }

    /// Joins path `f`, leaving with `vals`, into the exit `exits` holds for target `t`, if any.
    /// The values are a set: two paths forked from one carry the exits it recorded before the
    /// fork, and their join holds those values once (decision 581), else every `if` after a
    /// `return` would double them.
    pub(super) fn join_exit(
        &mut self,
        ctx: &mut Ctx,
        exits: &mut Exits,
        t: (Level, bool),
        f: Flow,
        vals: ExitVals,
        span: Span,
    ) {
        let joined = match exits.remove(&t) {
            Some((prev, mut prev_vals)) => {
                prev_vals.join(vals);
                (self.merge(ctx, prev, f, span), prev_vals)
            }
            None => (f, vals),
        };
        exits.insert(t, joined);
    }

    /// Joins path `other` into `*flow`.
    pub(super) fn absorb(&mut self, ctx: &mut Ctx, flow: &mut Flow, other: Flow, span: Span) {
        let normal = std::mem::take(flow);
        *flow = self.merge(ctx, normal, other, span);
    }

    /// Ownership where two live paths join: a local owned on only one is reported if it is
    /// owed (W-ExplicitDrop, R-Linear); a deferred run or an element range is still there if
    /// any path holds it (`LocalKind::joins_any`); any other local is owned only if every path
    /// owns it, and maybe owned if some path may.
    fn join_owned(
        &mut self,
        ctx: &Ctx,
        (mut owned, mut maybe): (Vec<bool>, BTreeSet<usize>),
        (b_owned, mut b_maybe): (&[bool], BTreeSet<usize>),
        span: Span,
    ) -> (Vec<bool>, BTreeSet<usize>) {
        let n = owned.len().max(b_owned.len());
        owned.resize(n, false);
        maybe.append(&mut b_maybe);
        for id in 0..n {
            let (x, y) = (owned[id], b_owned.get(id).copied().unwrap_or(false));
            if x != y && id < ctx.locals.len() && self.owes(&ctx.locals[id]) {
                let l = &ctx.locals[id];
                let rule = if self.local_is_linear(l) {
                    Rule::Linear
                } else {
                    Rule::ExplicitDrop
                };
                let msg = format!(
                    "`{}: {}` is consumed on only one of the paths that join here",
                    l.label(),
                    l.ty()
                );
                let notes = (l.decl.into_iter())
                    .map(|span| Note {
                        span,
                        msg: format!("`{}` is bound here", l.label()),
                        surface: None,
                    })
                    .collect();
                let forget = vec![answer_cause(l.ty(), IfaceStep::AnswerForget)];
                self.err_blamed(rule, span, msg, notes, forget);
            }
            let any = id < ctx.locals.len() && ctx.locals[id].kind.joins_any();
            owned[id] = if any { x || y } else { x && y };
            if owned[id] {
                maybe.remove(&id);
            } else if x || y {
                maybe.insert(id);
            }
        }
        (owned, maybe)
    }

    /// R-Init where two live paths join, each its uninitialised storage and what it owns: a
    /// value initialised differently on them would need a hidden flag. A local one path moved
    /// out or destroyed is moved after the join, whatever the other left unset: only a store of
    /// it whole gives it a value again (W-Move).
    pub(super) fn join_uninit(
        &mut self,
        ctx: &Ctx,
        (mut au, a_owned): (BTreeMap<usize, BTreeSet<String>>, &[bool]),
        (mut bu, b_owned): (BTreeMap<usize, BTreeSet<String>>, &[bool]),
        span: Span,
    ) -> BTreeMap<usize, BTreeSet<String>> {
        let mut out = BTreeMap::new();
        let moved = |id: usize, unset: bool, owned: &[bool]| {
            !unset
                && !owned.get(id).copied().unwrap_or(false)
                && matches!(ctx.locals[id].kind, LocalKind::Var(_))
        };
        let ids: BTreeSet<usize> = au.keys().chain(bu.keys()).copied().collect();
        for id in ids {
            match (au.remove(&id), bu.remove(&id)) {
                (Some(x), Some(y)) if x == y => {
                    out.insert(id, x);
                }
                (x, y) => {
                    let set =
                        |s: &Option<BTreeSet<String>>| s.as_ref().is_some_and(|s| !s.is_empty());
                    // The storage may need destruction, which a flag-free join cannot run.
                    let ty = ctx.locals.get(id).map(init::storage_ty);
                    if set(&x) || set(&y) || ty.is_some_and(|ty| self.must_destroy(ty)) {
                        let label = ctx.locals[id].label();
                        let msg = format!(
                            "`{label}` is initialised differently on the paths that join here"
                        );
                        self.err(Rule::Init, span, msg);
                    } else if moved(id, x.is_some(), a_owned) || moved(id, y.is_some(), b_owned) {
                        continue;
                    }
                    let both = x.zip(y).map(|(x, y)| x.intersection(&y).cloned().collect());
                    out.insert(id, both.unwrap_or_default());
                }
            }
        }
        out
    }

    /// Runs a scope end's escape, region-outlives and deferred-child loan checks on a normal
    /// block end or an exit leaving `scope_depth`, whose end is `at` (at `end`): a block's (or a
    /// counted `for` binder's, at its body's end), or a `match` arm's (`Point::ArmEnd`), whose
    /// scope ends its binders as a block ends its `let`s.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn leave_block(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        scope_depth: usize,
        at: Point,
        end: Span,
        tail_at: Span,
        (ty, origins): (Ty, BTreeSet<usize>),
    ) -> (Ty, BTreeSet<usize>) {
        let block_id = match at {
            Point::End(b) => Some(b),
            Point::At(_) | Point::ArmEnd(_) => None,
        };
        let what = if block_id.is_some() {
            "this block"
        } else {
            "this `match` arm"
        };
        // A path dead at the end reaches no scope end (R-Escape clause 12): the block has no
        // value, so it borrows nothing.
        let (mut ty, origins) = if flow.dead {
            (Ty::Never, BTreeSet::new())
        } else {
            (ty, origins)
        };
        let mut out_origins = BTreeSet::new();
        // A block's own scope binds only its `let`s and spawned children: `with`, `open` and
        // closures push scopes of their own.
        let here: BTreeSet<usize> = ctx.scopes[scope_depth - 1]
            .iter()
            .map(|(_, b)| match b {
                Binding::Local(id) => *id,
                _ => unreachable!("a block scope binds only locals"),
            })
            .collect();
        // R-Escape: a region owned by this block cannot appear in its result, but its owner
        // may leave with it (R-Owner clause 1). The `&mut` parameters' referents outlive every
        // block of the body but its own, whose end is the exit check's (`leave_unit`). A block
        // binding nothing ends no node and no region: nothing can escape it.
        if !here.is_empty() {
            let skip = match (&ctx.out_params, block_id) {
                (Some((body, ps)), Some(id)) if *body == id => Some(ps),
                _ => None,
            };
            let referents = (ctx.out_referents.keys().copied()).filter(|_| skip.is_none());
            // An exit leaving it has ended the scopes inside it already: their locals hold
            // nothing.
            let ended: BTreeSet<usize> = (ctx.scopes[scope_depth..].iter().flatten())
                .filter_map(|(_, b)| match *b {
                    Binding::Local(id) => Some(id),
                    _ => None,
                })
                .collect();
            let holders: Vec<usize> = (ctx.in_scope())
                .filter(|id| !here.contains(id) && !ended.contains(id))
                .filter(|id| !skip.is_some_and(|s| s.contains(id)))
                .chain(referents)
                .collect();
            let ends = ScopeEnd {
                nodes: &here,
                what,
                end,
            };
            let value = (&ty, &origins, tail_at);
            let (left, reported) = self.scope_end_escape(ctx, flow, &ends, Some(value), holders);
            match left {
                Some(Left::Region) => ty = Ty::Error,
                Some(Left::Node) => {}
                None => out_origins = origins,
            }
            if self.mute == 0 {
                ctx.escaped.extend(reported);
            }
        } else {
            out_origins = origins;
        }
        (ty, out_origins)
    }
}

impl Ctx {
    /// `Ctx::self_backs` for a path of `self` through field `field`, or of every field for
    /// `self` `whole`: the stand-ins of the backings the owners they may hold brought.
    pub(super) fn self_backs_of(&self, field: Option<&str>, whole: bool) -> Vec<usize> {
        let at = match (self.clause.as_ref(), field) {
            (Some(cl), Some(f)) => super::live::field_position(&cl.fields, f),
            _ => None,
        };
        (self.self_backs.iter().enumerate())
            .filter(|(i, _)| whole && field.is_none() || at == Some(*i))
            .filter_map(|(_, b)| *b)
            .collect()
    }
}

impl Ctx {
    /// The origins of a borrow of a `self` path: of field `field` (`self.f…`), or of `self`
    /// `whole`, as `place_origins` says. A closure that names `self` captures it like this, by
    /// reference: it depends on the union for the paths it names, the state included (R-Escape,
    /// R-Loan, R-Spawn). A path through a field that holds an owner also depends on the
    /// backings the owners brought (`self_backs`).
    pub(super) fn self_origins(&self, field: Option<&str>, whole: bool) -> BTreeSet<usize> {
        let mut out: BTreeSet<usize> = self.self_deps.into_iter().collect();
        out.extend(self.self_backs_of(field, whole));
        if field.is_some() || whole {
            out.extend(self.self_state);
        }
        if let Some(owned) = &self.self_fields {
            match field {
                Some(f) => out.extend(owned.get(f)),
                None if whole => out.extend(owned.iter().map(|(_, id)| id)),
                None => {}
            }
        }
        out
    }

    /// `read_origins` of a path of `self`: what the handler's fields borrow, and through a
    /// field that may carry, however many derefs below it (`self_root_field`), the backings
    /// its constructor argument brought (`Ctx::self_backs`).
    pub(super) fn state_read_origins(&self, place: &Expr) -> BTreeSet<usize> {
        let field = super::walk::self_root_field(place);
        let whole = field.is_none() && matches!(place.kind, ExprKind::Var(_));
        let backs = self.self_backs_of(field, whole);
        self.self_deps.into_iter().chain(backs).collect()
    }
}
