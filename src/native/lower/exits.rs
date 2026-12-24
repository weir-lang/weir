//! Structured exits: `return`, `break` and `continue` through scopes and `with` bodies; and what
//! leaving scopes runs, on those exits and on an unwind (`leave_scopes`).

use std::ops::ControlFlow;

use super::*;
use crate::syntax::Child;

/// Why code leaves scopes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Leaving {
    /// The function's normal end, or a structured exit: no `on_abort` guard runs (W-Exit
    /// clause 4).
    Exit,
    Unwind,
}

/// How much of each scope stack is open at a point of the code: what code written there sees,
/// wherever it is lowered (`FnBuilder::at_site`).
#[derive(Clone, Copy)]
pub(super) struct Site {
    scopes: usize,
    caps: usize,
    shields: usize,
    refl: usize,
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    pub(super) fn loop_target_ty(&self, loop_idx: usize) -> Ty {
        if loop_idx < self.outer_loops.len() {
            self.outer_loops[loop_idx].1.clone()
        } else {
            self.loops[loop_idx - self.outer_loops.len()].ty.clone()
        }
    }

    pub(super) fn resolve_loop_idx(&self, label: Option<&str>, span: Span) -> Res<usize> {
        let base = self.outer_loops.len();
        match label {
            None => {
                if !self.loops.is_empty() {
                    Ok(base + self.loops.len() - 1)
                } else if base > 0 {
                    Ok(base - 1)
                } else {
                    Err(Outside::at("loop exit outside loop", span))
                }
            }
            Some(lbl) => {
                if let Some(pos) = self
                    .loops
                    .iter()
                    .rposition(|lt| lt.label.as_deref() == Some(lbl))
                {
                    return Ok(base + pos);
                }
                if let Some(pos) = self
                    .outer_loops
                    .iter()
                    .rposition(|(l, _, _)| l.as_deref() == Some(lbl))
                {
                    return Ok(pos);
                }
                Err(Outside::at(format!("unknown loop label `'{lbl}`"), span))
            }
        }
    }

    pub(super) fn cleanup_scope_vars(
        &mut self,
        scope: &[(String, VarBinding)],
        keep: Option<LocalId>,
    ) -> Res<()> {
        let ends = self.scope_ends(scope, keep);
        self.drop_places(ends)
    }

    /// Code leaves the scopes from `target` in, innermost first, as the interpreter pops their
    /// frames: what each expression evaluated in the scope has waiting (`guards`), the
    /// innermost first, then the scope's bindings. No current block after it: a guard did not
    /// end.
    pub(super) fn leave_scopes(&mut self, target: usize, by: Leaving) -> Res<()> {
        // None is in force while one runs: cleanup does not abort (R-OnAbort clause 1).
        let guards = std::mem::take(&mut self.guards);
        let mut waiting = guards.iter().rev().peekable();
        'scopes: for depth in (target..self.scopes.len()).rev() {
            while let Some((g, site)) = waiting.next_if(|(_, s)| s.scopes > depth) {
                self.leave_guard(g, *site, by)?;
                if self.cur.is_none() {
                    break 'scopes;
                }
            }
            let ends = self.scope_ends(&self.scopes[depth], None);
            self.drop_places(ends)?;
        }
        self.guards = guards;
        Ok(())
    }

    /// What leaving guard `g`, installed at `site`, runs.
    fn leave_guard(&mut self, g: &UnwindGuard<'p>, site: Site, by: Leaving) -> Res<()> {
        match g {
            UnwindGuard::Operands(held) => self.drop_places(held.clone())?,
            UnwindGuard::Written(_) | UnwindGuard::Destroy(..) if by == Leaving::Exit => {}
            UnwindGuard::Written(Guard::Block(b)) => {
                self.at_site(site, |s| s.lower_block(b, Some(&Ty::Unit)).map(drop))?
            }
            UnwindGuard::Written(Guard::Canonical(v, at)) => {
                self.at_site(site, |s| s.run_canonical_guard(v, *at))?
            }
            UnwindGuard::Destroy(val, ty, at) | UnwindGuard::Field(val, ty, at) => {
                self.at_site(site, |s| s.emit_destroy_value(*val, ty, None, *at))?
            }
        }
        Ok(())
    }

    fn site(&self) -> Site {
        Site {
            scopes: self.scopes.len(),
            caps: self.cap_scopes.len(),
            shields: self.shields.len(),
            refl: self.refl.len(),
        }
    }

    /// Lowers with `f`, here, code written at `site`: a name means what it means there, not what
    /// a scope opened since binds it to. The owners the code moves are where they were for what
    /// is lowered next, which runs on paths that did not run it.
    fn at_site(&mut self, site: Site, f: impl FnOnce(&mut Self) -> Res<()>) -> Res<()> {
        let mut scopes = Vec::new();
        while self.scopes.len() > site.scopes {
            scopes.extend(self.pop_scope());
        }
        let caps = self.cap_scopes.split_off(site.caps);
        let shields = self.shields.split_off(site.shields);
        let refl = self.refl.split_off(site.refl);
        let owners = self.owners_mark();
        f(self)?;
        self.restore_moved_owners(&owners);
        self.refl.extend(refl);
        self.shields.extend(shields);
        self.cap_scopes.extend(caps);
        for scope in scopes.into_iter().rev() {
            self.push_scope(scope);
        }
        Ok(())
    }

    /// `g` waits, in the innermost scope, for the code lowered next, until `self.guards` is cut
    /// back past it.
    pub(super) fn guard(&mut self, g: UnwindGuard<'p>) {
        let site = self.site();
        self.guards.push((g, site));
    }

    fn drop_places(&mut self, held: Vec<(Place, Ty)>) -> Res<()> {
        (held.into_iter()).try_for_each(|(p, ty)| self.drop_place(p, &ty))
    }

    /// What leaving the bindings of `scope` drops, innermost first: those whose drop releases
    /// an arena, other than `keep` (the value a block hands out). Of one that must be destroyed,
    /// so ends only while it is partly initialised, each field whose drop does.
    fn scope_ends(
        &self,
        scope: &[(String, VarBinding)],
        keep: Option<LocalId>,
    ) -> Vec<(Place, Ty)> {
        (scope.iter().rev())
            .filter(|(_, vb)| vb.drops && Some(vb.local) != keep)
            .flat_map(|(_, vb)| {
                let mty = match vb.ty {
                    Ty::Owner(..) => MirTy::Arena,
                    _ => self.locals[vb.local.0 as usize],
                };
                let place = Place::local(vb.local, mty);
                match self.cx.drops_arena(&vb.ty) {
                    true => vec![(place, vb.ty.clone())],
                    false => self.cx.field_drops(&place, &vb.ty),
                }
            })
            .collect()
    }

    /// Starts an operand list: each operand `hold_operand` adds waits in it for the ones
    /// evaluated after it, until `take_operands`.
    pub(super) fn hold_operands(&mut self) {
        self.guard(UnwindGuard::Operands(Vec::new()));
    }

    /// The evaluated operand `op` of type `ty` waits for the operands after it: an exit or
    /// unwind out of one of them drops it (the interpreter's `K::Args`).
    pub(super) fn hold_operand(&mut self, op: &Operand, ty: &Ty) {
        if let Operand::Place(p) = op
            && self.cx.drops_arena(ty)
        {
            self.hold_places(vec![(p.clone(), ty.clone())]);
        }
    }

    /// `hold_operand` of the values at `held`, each of a type that `drops_arena`.
    pub(super) fn hold_places(&mut self, held: Vec<(Place, Ty)>) {
        if held.is_empty() {
            return;
        }
        let Some((UnwindGuard::Operands(list), _)) = self.guards.last_mut() else {
            unreachable!("an operand held outside an operand list");
        };
        list.extend(held);
    }

    /// The operands of the innermost list are evaluated: what they are for takes them.
    pub(super) fn take_operands(&mut self) {
        self.guards.pop();
    }

    pub(super) fn emit_structured_exit(
        &mut self,
        target: ExitTargetKey,
        val: Option<(Operand, Ty)>,
        span: Span,
    ) -> Res<()> {
        match target {
            ExitTargetKey::Return => {
                let (vop, vty) = val.unwrap_or((Operand::Unit, Ty::Unit));
                if let Some(rt) = &mut self.ret_exit {
                    if rt.terminal {
                        self.emit_unreachable();
                        return Ok(());
                    }
                    rt.reach = true;
                    if rt.ty == Ty::Never && vty != Ty::Never {
                        let mty = self.cx.mir_ty(&vty, span)?;
                        rt.ty = vty;
                        rt.mty = mty;
                        let dst = rt.dst;
                        self.locals[dst.0 as usize] = mty;
                    }
                    let dst = rt.dst;
                    let mty = rt.mty;
                    let exit_bb = rt.exit_bb;
                    let vop = coerce_to_mir(&mty, vop);
                    self.assign(Place::local(dst, mty), Rvalue::Use(vop));
                    self.leave_scopes(0, Leaving::Exit)?;
                    self.terminate(Terminator::Goto(exit_bb));
                    return Ok(());
                }
                let slot_idx = self
                    .with_exit_slots
                    .iter()
                    .position(|s| s.key == ExitTargetKey::Return)
                    .ok_or_else(|| Outside::at("missing `with` return slot", span))?;
                if self.with_exit_slots[slot_idx].ty == Ty::Never && vty != Ty::Never {
                    let mty = self.cx.mir_ty(&vty, span)?;
                    self.with_exit_slots[slot_idx].ty = vty;
                    self.with_exit_slots[slot_idx].mty = mty;
                }
                let code = self.with_exit_slots[slot_idx].code;
                let mty = self.with_exit_slots[slot_idx].mty;
                if let Some(plid) = self.with_exit_slots[slot_idx].param_local {
                    let vop = coerce_to_mir(&mty, vop);
                    let out_place = Place::deref(plid, mty);
                    self.assign(out_place, Rvalue::Use(vop));
                }
                self.leave_scopes(0, Leaving::Exit)?;
                self.emit_return_exit(code);
                Ok(())
            }
            ExitTargetKey::Break(loop_idx) => {
                let (vop, vty) = val.unwrap_or((Operand::Unit, Ty::Unit));
                let base = self.outer_loops.len();
                if loop_idx >= base {
                    let local_idx = loop_idx - base;
                    if (self.loops[local_idx].ty == Ty::Never
                        || (self.loops[local_idx].ty == Ty::Int && matches!(vty, Ty::Fixed(_))))
                        && vty != Ty::Never
                    {
                        let mty = self.cx.mir_ty(&vty, span)?;
                        self.loops[local_idx].ty = vty;
                        self.loops[local_idx].mty = mty;
                        let dst = self.loops[local_idx].dst;
                        self.locals[dst.0 as usize] = mty;
                    }
                    self.loops[local_idx].has_break = true;
                    let dst = self.loops[local_idx].dst;
                    let mty = self.loops[local_idx].mty;
                    let exit_bb = self.loops[local_idx].exit_bb;
                    let scope_depth = self.loops[local_idx].scope_depth;
                    let vop = coerce_to_mir(&mty, vop);
                    self.assign(Place::local(dst, mty), Rvalue::Use(vop));
                    self.leave_scopes(scope_depth, Leaving::Exit)?;
                    self.terminate(Terminator::Goto(exit_bb));
                    return Ok(());
                }
                let slot_idx = self
                    .with_exit_slots
                    .iter()
                    .position(|s| s.key == ExitTargetKey::Break(loop_idx))
                    .ok_or_else(|| Outside::at("missing `with` break slot", span))?;
                if (self.with_exit_slots[slot_idx].ty == Ty::Never
                    || (self.with_exit_slots[slot_idx].ty == Ty::Int
                        && matches!(vty, Ty::Fixed(_))))
                    && vty != Ty::Never
                {
                    let mty = self.cx.mir_ty(&vty, span)?;
                    self.with_exit_slots[slot_idx].ty = vty;
                    self.with_exit_slots[slot_idx].mty = mty;
                }
                let code = self.with_exit_slots[slot_idx].code;
                let mty = self.with_exit_slots[slot_idx].mty;
                if let Some(plid) = self.with_exit_slots[slot_idx].param_local {
                    let vop = coerce_to_mir(&mty, vop);
                    let out_place = Place::deref(plid, mty);
                    self.assign(out_place, Rvalue::Use(vop));
                }
                self.leave_scopes(0, Leaving::Exit)?;
                self.emit_return_exit(code);
                Ok(())
            }
            ExitTargetKey::Continue(loop_idx) => {
                let base = self.outer_loops.len();
                if loop_idx >= base {
                    let local_idx = loop_idx - base;
                    let hdr_bb = self.loops[local_idx].hdr_bb;
                    self.loops[local_idx].has_continue = true;
                    let scope_depth = self.loops[local_idx].scope_depth;
                    self.leave_scopes(scope_depth, Leaving::Exit)?;
                    self.terminate(Terminator::Goto(hdr_bb));
                    return Ok(());
                }
                let slot_idx = self
                    .with_exit_slots
                    .iter()
                    .position(|s| s.key == ExitTargetKey::Continue(loop_idx))
                    .ok_or_else(|| Outside::at("missing `with` continue slot", span))?;
                let code = self.with_exit_slots[slot_idx].code;
                self.leave_scopes(0, Leaving::Exit)?;
                self.emit_return_exit(code);
                Ok(())
            }
        }
    }
}

/// An exit a `with` body may take past its `with`.
#[derive(Clone, Copy)]
pub(super) enum Exit<'l> {
    Return,
    Break(LoopRef<'l>),
    Continue(LoopRef<'l>),
}

/// An enclosing loop: its label, and whether it is the innermost one, which an unlabelled exit
/// outside every inner loop leaves.
#[derive(Clone, Copy)]
pub(super) struct LoopRef<'l> {
    pub(super) label: Option<&'l str>,
    pub(super) innermost: bool,
}

impl Exit<'_> {
    /// Whether `b` takes this exit; closures and `par` branches are their own functions, so
    /// they are not entered.
    pub(super) fn taken_by(self, b: &Block) -> bool {
        self.in_block(b, 0)
    }

    /// `taken_by`, `depth` loops inside the body.
    fn in_block(self, b: &Block, depth: usize) -> bool {
        self.in_child(Child::Block(b), depth)
    }

    /// Whether some child of `n` takes this exit, `depth` loops inside the body.
    fn in_child(self, n: Child<'_>, depth: usize) -> bool {
        let found = n.try_children(&mut |c| match c {
            Child::Expr(x) if self.in_expr(x, depth) => ControlFlow::Break(()),
            Child::Block(b) if self.in_block(b, depth) => ControlFlow::Break(()),
            Child::Expr(_) | Child::Block(_) => ControlFlow::Continue(()),
        });
        found.is_break()
    }

    fn in_expr(self, e: &Expr, depth: usize) -> bool {
        let leaves = |l: &Option<String>, lp: LoopRef<'_>| match l.as_deref() {
            None => lp.innermost && depth == 0,
            Some(l) => Some(l) == lp.label,
        };
        // An inner loop with the target's label shadows it: an exit to that label inside
        // leaves the inner loop.
        let shadowed = |inner: &Option<String>| match self {
            Exit::Return => false,
            Exit::Break(lp) | Exit::Continue(lp) => {
                lp.label.is_some() && inner.as_deref() == lp.label
            }
        };
        match &e.kind {
            ExprKind::Return(_) if matches!(self, Exit::Return) => true,
            ExprKind::Break(l, _) if matches!(self, Exit::Break(lp) if leaves(l, lp)) => true,
            ExprKind::Continue(l) => matches!(self, Exit::Continue(lp) if leaves(l, lp)),
            ExprKind::Loop(inner, body) => !shadowed(inner) && self.in_block(body, depth + 1),
            ExprKind::For {
                label: inner,
                lo,
                hi,
                body,
                ..
            } => {
                self.in_expr(lo, depth)
                    || self.in_expr(hi, depth)
                    || (!shadowed(inner) && self.in_block(body, depth + 1))
            }
            // A field loop is an unlabelled loop: an unlabelled `break` or `continue` in it
            // targets it.
            ExprKind::FieldLoop { body, .. } => self.in_block(body, depth + 1),
            ExprKind::Closure { .. } | ExprKind::Dyn { .. } => false,
            // The width runs here, before the branches; an exit in a branch leaves only it.
            ExprKind::Par { n, .. } => self.in_expr(n, depth),
            // No exit targets a reflected literal: its field expression is at this depth.
            _ => self.in_child(Child::Expr(e), depth),
        }
    }
}
