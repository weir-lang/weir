//! Where paths split, meet and leave (surface.md §9.2–§9.3): branches and match arms joined,
//! loops reconciled at their head, and the exits that destroy what they leave, an error exit
//! consuming its abort-implicit slots by their canonical consumers.

use super::*;

#[derive(Clone, Debug)]
pub(super) struct LoopFrame {
    label: Option<String>,
    scope_depth: usize,
    break_flows: Vec<Flow>,
    continue_flows: Vec<Flow>,
}

impl<'a, 'p> BodyElab<'a, 'p> {
    pub(super) fn join_flows(flows: &[Flow]) -> Flow {
        let live: Vec<&Flow> = flows.iter().filter(|f| !f.dead).collect();
        if live.is_empty() {
            let mut out = flows.first().cloned().unwrap_or_default();
            out.dead = true;
            return out;
        }
        let max_len = live.iter().map(|f| f.owned.len()).max().unwrap_or(0);
        // Owned after the join where owned on every live path; past a flow's end it owns none.
        let mut owned = vec![true; max_len];
        for f in &live {
            for (o, &g) in owned.iter_mut().zip(&f.owned) {
                *o &= g;
            }
            owned[f.owned.len()..].fill(false);
        }
        // A value still in flight on any path into the join is in flight after it.
        let mut inflight: Vec<usize> = live
            .iter()
            .flat_map(|f| f.inflight.iter().copied())
            .collect();
        inflight.sort_unstable();
        inflight.dedup();
        Flow {
            owned,
            dead: false,
            inflight,
        }
    }

    /// §9.2 Joins: the implicit slots declared before `outer_slots` (in reverse declaration
    /// order) that some live branch of a join moved and another still owns.
    pub(super) fn join_moves<'f, I>(&self, outer_slots: usize, flows: I) -> Vec<usize>
    where
        I: IntoIterator<Item = &'f Flow>,
        I::IntoIter: Clone,
    {
        let live = flows.into_iter().filter(|f| !f.dead);
        let below = self.implicit_slots.partition_point(|&id| id < outer_slots);
        (self.implicit_slots[..below].iter().rev())
            .copied()
            .filter(|&id| live.clone().any(|f| !f.get(id)) && live.clone().any(|f| f.get(id)))
            .collect()
    }

    /// The slots of `joins` a live branch ending in `flow` still owns, which it destroys at
    /// its end: no longer owned after it.
    pub(super) fn owned_of(joins: &[usize], flow: &mut Flow) -> Vec<usize> {
        if flow.dead {
            return Vec::new();
        }
        let here: Vec<usize> = joins.iter().copied().filter(|&id| flow.get(id)).collect();
        for &id in &here {
            flow.set(id, false);
        }
        here
    }

    pub(super) fn append_destroys_to_block(&mut self, b: &mut Block, slots_to_destroy: &[usize]) {
        if slots_to_destroy.is_empty() {
            return;
        }
        let end_span = b.end;
        let tail_ty = b.tail.as_ref().map(|t| self.expr_ty(t.id).clone());
        match (b.tail.take(), tail_ty) {
            (Some(tail), Some(tty)) if tty != Ty::Never => {
                if self.temp_tails.contains(&tail.id) {
                    self.push_destroys(slots_to_destroy, end_span, &mut b.stmts);
                    b.tail = Some(tail);
                } else {
                    let (tmp, _) = self.bind_temp(*tail, tty.clone(), end_span, &mut b.stmts);
                    self.push_destroys(slots_to_destroy, end_span, &mut b.stmts);
                    b.tail = Some(self.temp_tail(tmp, tty, end_span));
                }
            }
            (Some(tail), _) => b.tail = Some(tail),
            (None, _) => self.push_destroys(slots_to_destroy, end_span, &mut b.stmts),
        }
    }

    pub(super) fn elaborate_match_arm(
        &mut self,
        arm: &mut MatchArm,
        mode: MatchMode,
        scrut_ty: &Ty,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        // An arm with several variants binds only `_`: its binders are those of a lone variant.
        // A surface `_` over a by-value payload arrives as a fresh `__wN` (decision 4306): it
        // stays a binder, destroyed at the arm's end as any other, when its payload is destroyed
        // implicitly, and is `_` again otherwise (`copy`, `forget` or `linear`, or inside
        // `unsafe`, where nothing is destroyed implicitly), as Core W judges a `_`.
        let mut binders = Vec::new();
        for v in &mut arm.pats {
            let payload_tys = self.variant_payload_tys(scrut_ty, &v.variant);
            for (i, (bname, _)) in v.binders.iter_mut().enumerate() {
                if bname == "_" {
                    continue;
                }
                let raw_ty = payload_tys.get(i).cloned().unwrap_or(Ty::Unit);
                if bname.starts_with(WILD_SLOT)
                    && (self.unsafe_depth > 0 || !self.is_implicit(&raw_ty))
                {
                    *bname = "_".to_string();
                    continue;
                }
                let bty = match mode {
                    MatchMode::Borrow(m) => Ty::Borrow(m, Box::new(raw_ty), None),
                    MatchMode::Value => raw_ty,
                };
                binders.push((bname.clone(), bty));
            }
        }
        self.elaborate_arm_body(&mut arm.body, binders, flow, t);
    }

    /// An arm's body in a scope of its own that declares `binders` (each owned on entry).
    pub(super) fn elaborate_arm_body(
        &mut self,
        body: &mut Expr,
        binders: Vec<(String, Ty)>,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        self.scopes.push(Scope::default());
        for (bname, bty) in binders {
            let id = self.declare_slot(&bname, bty);
            flow.set(id, true);
        }

        // A block body is elaborated in the arm's scope, so binders and block locals share it.
        if let ExprKind::Block(b) = &mut body.kind {
            self.elaborate_block_in_current_scope(b, flow, t);
        } else {
            let mut stmts = Vec::new();
            self.elaborate_stmt(body, flow, t, &mut stmts);
            if !stmts.is_empty() {
                let body_span = body.span;
                let blk = Block {
                    stmts,
                    tail: Some(Box::new(take_expr(body))),
                    span: body_span,
                    end: body_span,
                    id: self.ids.block(),
                };
                *body = self.mk_expr(ExprKind::Block(blk), Ty::Unit, body_span);
            }

            // Scope end for the arm's own binders.
            let to_destroy = self.owned_implicit_in_scope(self.scopes.len() - 1, flow);
            if !to_destroy.is_empty() {
                for &id in &to_destroy {
                    flow.set(id, false);
                }
                self.ensure_arm_block(body);
                if let ExprKind::Block(b) = &mut body.kind {
                    self.append_destroys_to_block(b, &to_destroy);
                }
            }
        }

        self.leave_scope();
    }

    pub(super) fn ensure_arm_block(&mut self, body: &mut Expr) {
        if matches!(body.kind, ExprKind::Block(_)) {
            return;
        }
        let span = body.span;
        let ty = self.expr_ty(body.id).clone();
        let inner = take_expr(body);
        let blk = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(inner)),
            span,
            end: span,
            id: self.ids.block(),
        };
        *body = self.mk_expr(ExprKind::Block(blk), ty, span);
    }

    fn variant_payload_tys(&self, scrut_ty: &Ty, variant: &str) -> Vec<Ty> {
        let mut curr = scrut_ty;
        while let Ty::Borrow(_, inner, _) = curr {
            curr = inner;
        }
        let (home, args) = match curr {
            Ty::Named(_, h, a) => (h.as_deref(), a.as_slice()),
            _ => (None, &[][..]),
        };
        let subst = |tparams: &[TypeParam], ft: &Ty| {
            let sub: Vec<(String, Ty)> = TypeParam::types(tparams)
                .zip(args)
                .map(|(tp, a)| (tp.name.clone(), a.clone()))
                .collect();
            let t = ft.subst_ty(&sub);
            match home {
                Some(h) => t.subst_region(HOME, h),
                None => t,
            }
        };
        // A struct taken apart (W-Match clause 3) is matched as its one variant.
        if let Ty::Named(n, _, _) = curr
            && n == variant
            && let Some(sd) = self.idx.struct_decl(n)
        {
            return sd
                .fields
                .iter()
                .map(|f| subst(&sd.tparams, &f.ty))
                .collect();
        }
        // A variant name is declared once in the program (W-Name clause 1: variants share the
        // item namespace), so the index's entry is the scrutinee enum's own.
        let Some((en, vdecl)) = self.idx.variant(variant) else {
            return Vec::new();
        };
        vdecl
            .fields
            .iter()
            .map(|(ft, _)| subst(&en.tparams, ft))
            .collect()
    }

    pub(super) fn visit_loop(
        &mut self,
        label: Option<String>,
        body: &mut Block,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        let outer_slots = self.slots.len();
        self.loops.push(LoopFrame {
            label,
            scope_depth: self.scopes.len(),
            break_flows: Vec::new(),
            continue_flows: Vec::new(),
        });

        let mut body_flow = flow.clone();
        self.elaborate_block(body, &mut body_flow, t);

        let frame = self.loops.pop().expect("loop frame");

        // §9.2 Joins: at the end of a `loop` body that reaches its head again, an implicit slot
        // declared outside the loop, owned there and moved on a `continue` path is destroyed there.
        if !body_flow.dead {
            let to_reconcile: Vec<usize> = (0..outer_slots)
                .rev()
                .filter(|&id| {
                    self.slots[id].implicit
                        && body_flow.get(id)
                        && frame.continue_flows.iter().any(|f| !f.dead && !f.get(id))
                })
                .collect();
            self.append_destroys_to_block(body, &to_reconcile);
        }

        if frame.break_flows.is_empty() {
            flow.dead = true;
        } else {
            *flow = Self::join_flows(&frame.break_flows);
        }
    }

    /// `return [e]`, `break ['l] [e]` or `continue ['l]` (§9.3): each first binds `e`
    /// (`let __tN = e;`), then destroys every owned implicit slot of the scopes it leaves
    /// (innermost first, reverse declaration order), then exits with `__tN`. Origin: the exit.
    /// The `return` of a `?` is an error exit: it also consumes each owned abort-implicit slot
    /// by its canonical consumer, in that order (`canon_call`).
    pub(super) fn visit_exit(&mut self, e: &mut Expr, flow: &mut Flow, t: &mut Trace) {
        let span = e.span;
        let error_exit = self.try_exits.contains(&e.id);
        // The loop label the exit names and whether it continues; `None` for `return`.
        let (to_loop, mut val) = match &mut e.kind {
            ExprKind::Return(val) => (None, val.as_mut()),
            ExprKind::Break(label, val) => (Some((label.clone(), false)), val.as_mut()),
            ExprKind::Continue(label) => (Some((label.clone(), true)), None),
            _ => unreachable!("visit_exit visits exits"),
        };
        if let Some(val) = &mut val {
            self.visit_value(val, flow, t);
        }
        if flow.dead {
            return;
        }

        // The owned implicit slots from the innermost scope out to the exit's target.
        let (target_scope, to_loop) = match to_loop {
            None => (self.body_scope, None),
            Some((label, continues)) => {
                let idx = self.find_loop(label.as_deref());
                let depth = idx.map_or(self.body_scope, |i| self.loops[i].scope_depth);
                (depth, idx.map(|i| (i, continues)))
            }
        };
        let mut to_destroy = Vec::new();
        for scope_idx in (target_scope..self.scopes.len()).rev() {
            if error_exit {
                to_destroy.extend(self.owned_error_exit_in_scope(scope_idx, flow));
            } else {
                to_destroy.extend(self.owned_implicit_in_scope(scope_idx, flow));
            }
        }

        if let Some((i, continues)) = to_loop {
            let mut exit_flow = flow.clone();
            for &id in &to_destroy {
                exit_flow.set(id, false);
            }
            let frame = &mut self.loops[i];
            if continues {
                frame.continue_flows.push(exit_flow);
            } else {
                frame.break_flows.push(exit_flow);
            }
        }

        flow.dead = true;

        if to_destroy.is_empty() {
            return;
        }

        let mut stmts = Vec::new();
        if let Some(val) = val {
            let vty = self.expr_ty(val.id).clone();
            let (tmp, _) = self.bind_temp(take_expr(val), vty.clone(), span, &mut stmts);
            **val = self.mk_expr(ExprKind::Var(tmp), vty, span);
        }
        if error_exit {
            self.push_exit_consumes(&to_destroy, span, &mut stmts);
        } else {
            self.push_destroys(&to_destroy, span, &mut stmts);
        }

        let exit_kind = std::mem::replace(&mut e.kind, ExprKind::Unit);
        let exit_expr = self.mk_expr(exit_kind, Ty::Never, span);
        let blk = Block {
            stmts,
            tail: Some(Box::new(exit_expr)),
            span,
            end: span,
            id: self.ids.block(),
        };
        *e = self.mk_expr(ExprKind::Block(blk), Ty::Never, span);
    }

    fn find_loop(&self, label: Option<&str>) -> Option<usize> {
        match label {
            Some(l) => self
                .loops
                .iter()
                .rposition(|f| f.label.as_deref() == Some(l)),
            None => self.loops.len().checked_sub(1),
        }
    }

    /// A field loop or a counted `for` (with its integer `binder`) runs its body any number of
    /// times, so it reconciles like a `loop` body (§9.2) and also ends after its last
    /// iteration.
    pub(super) fn visit_counted(
        &mut self,
        label: Option<String>,
        binder: Option<&str>,
        body: &mut Block,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        let outer_slots = self.slots.len();
        self.loops.push(LoopFrame {
            label,
            scope_depth: self.scopes.len(),
            break_flows: Vec::new(),
            continue_flows: Vec::new(),
        });
        let mut body_flow = flow.clone();
        match binder {
            Some(var) => {
                self.scopes.push(Scope::default());
                let id = self.declare_slot(var, Ty::Int);
                body_flow.set(id, true);
                self.elaborate_block_in_current_scope(body, &mut body_flow, t);
                self.leave_scope();
            }
            None => self.elaborate_block(body, &mut body_flow, t),
        }
        let frame = self.loops.pop().expect("loop frame");
        if !body_flow.dead {
            let to_reconcile: Vec<usize> = (0..outer_slots)
                .rev()
                .filter(|&id| {
                    self.slots[id].implicit
                        && body_flow.get(id)
                        && frame.continue_flows.iter().any(|f| !f.dead && !f.get(id))
                })
                .collect();
            self.append_destroys_to_block(body, &to_reconcile);
        }
        let mut ends = vec![flow.clone(), body_flow];
        ends.extend(frame.break_flows);
        ends.extend(frame.continue_flows);
        *flow = Self::join_flows(&ends);
    }

    /// What an error exit (§9.3) ends of scope `scope_idx` in `flow`, in reverse declaration
    /// order: its owned implicit slots, and its owned abort-implicit ones of a struct type
    /// outside `unsafe` (§9.8), which `canon_call` consumes. A box of one, which Core W cannot
    /// move out of to call the consumer, is left to R-Linear.
    fn owned_error_exit_in_scope(&self, scope_idx: usize, flow: &Flow) -> Vec<usize> {
        if flow.dead {
            return Vec::new();
        }
        let consumed = |id: usize| {
            let s = &self.slots[id];
            s.canon.is_some() && matches!(s.ty, Ty::Named(..)) && self.unsafe_depth == 0
        };
        (self.scopes[scope_idx].unwind.iter().rev())
            .copied()
            .filter(|&id| flow.get(id) && (self.slots[id].implicit || consumed(id)))
            .collect()
    }

    /// `push_destroys` at an error exit: an abort-implicit slot of `ids` is consumed by its
    /// canonical consumer (`canon_call`), else `S-Cap` at the exit.
    fn push_exit_consumes(&mut self, ids: &[usize], span: Span, out: &mut Vec<Stmt>) {
        for &id in ids {
            if self.slots[id].canon.is_none() {
                self.push_destroys(&[id], span, out);
                continue;
            }
            match self.canon_call(id, span) {
                Ok(call) => out.push(Stmt::Expr(call)),
                Err(effect) => {
                    let msg = self.canon_cap_msg(id, &effect, "where this `?` returns its `Err`");
                    self.errors.push(SurfaceError::new(SRule::Cap, span, msg));
                }
            }
        }
    }

    /// `g[c̄](x)`: abort-implicit slot `id`'s canonical consumer `g` called on it, at its
    /// struct's type arguments, each capability parameter served by the innermost binder in
    /// scope of its effect, at its arguments where the binder's are known (R-Canonical clause 6,
    /// as at a guard). `Err` names the effect of the first parameter none serves.
    fn canon_call(&mut self, id: usize, span: Span) -> Result<Expr, String> {
        let s = &self.slots[id];
        let (Some(g), Ty::Named(_, _, sargs)) = (s.canon.clone(), &s.ty) else {
            unreachable!("`owned_error_exit_in_scope` keeps abort-implicit structs")
        };
        let sargs = sargs.clone();
        let f =
            (self.idx.fn_decl(&g)).expect("`canon_consumer` keeps a consumer that is a function");
        let sub = crate::syntax::subst_for(&f.tparams, &sargs);
        let mut caps = Vec::new();
        for p in &f.caps {
            let want: Vec<Ty> = (p.effect_args.iter())
                .map(|(t, _)| t.subst_ty(&sub))
                .collect();
            let visible = self.cap_scopes.visible_from(self.closure_caps);
            let found = visible.rev().find(|(_, c)| {
                self.idx.includes(&c.effect, &p.effect)
                    && (c.args.is_empty() || want.is_empty() || *c.args == *want)
            });
            let Some((name, _)) = found else {
                return Err(p.effect.clone());
            };
            caps.push(CapArg {
                kind: CapArgKind::Name(name.clone()),
                span,
            });
        }
        let ret = f.ret.subst_ty(&sub);
        let targs = sargs.iter().map(|t| (t.clone(), span)).collect();
        let (name, ty) = (self.slots[id].name.clone(), self.slots[id].ty.clone());
        let arg = self.mk_expr(ExprKind::Var(name), ty, span);
        let call = ExprKind::Call {
            callee: g,
            targs,
            caps,
            args: vec![arg],
        };
        Ok(self.mk_expr(call, ret, span))
    }
}
