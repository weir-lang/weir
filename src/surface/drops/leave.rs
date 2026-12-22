//! Exits out of a `with` whose handler still reads what they destroy (surface.md §9.3). An exit
//! destroys the locals it leaves before it crosses the `with`, whose `finally` would then read
//! one its fields borrow (core.md R-With clause 16). Such a `with` answers what to do next, and
//! the exit is written after it: `with H(&l) { if c { return v }; e }` is
//! `let __tN = with H(&l) { loop '__leaveK { break '__leaveK Ok({ if c { break '__leaveK Err(v) };
//! e }) } }; match __tN { Ok(v) => v, Err(v) => { destroy l; return v } }`.

use super::*;
use crate::check::{passes_answer, reads_at_exit};
use crate::syntax::VariantPat;

/// Where an exit goes: out of the body, or to a loop of it (`loops`), which it continues.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum To {
    Return,
    Loop(usize, bool),
}

/// The exits of a `with`'s body to one target, `?`'s apart (an error exit, §9.3).
#[derive(Clone)]
struct Leaving {
    to: To,
    /// The label the exit names, outside the `with` as inside it.
    label: Option<String>,
    error: bool,
    /// The type of its value.
    ty: Option<Ty>,
}

/// A `with` whose exits are written after it.
#[derive(Clone)]
pub(super) struct Deferred {
    label: String,
    /// The scopes around the `with`: an exit to one of them crosses it.
    scopes: usize,
    /// The slots declared before the `with`: an exit leaves those it owns to what follows it.
    before: usize,
    /// Those of them the body moves on another path, which an exit destroys where it is taken,
    /// so that every path out of the body owns the same.
    ends: BTreeSet<usize>,
    /// What the `with` answers: its value, unless its type is `!`, then each exit's.
    alts: Vec<Ty>,
    /// Whether `alts` starts with its value.
    goes_on: bool,
    exits: Vec<Leaving>,
    /// What each path to each of `exits` owns.
    flows: Vec<Vec<Flow>>,
}

impl Deferred {
    /// Whether an exit that ends the scopes inside scope `target` crosses the `with`.
    pub(super) fn crossed_by(&self, target: usize) -> bool {
        self.scopes > target
    }

    /// The slots declared before the `with` that some path out of its body owns and another
    /// does not, `end` what its end owns: what follows it could not tell which.
    fn unlike(&self, end: &Flow) -> Vec<usize> {
        let ends = (self.flows.iter().flatten()).chain(Some(end));
        let live: Vec<&Flow> = ends.filter(|f| !f.dead).collect();
        (0..self.before)
            .filter(|&id| live.iter().any(|f| f.get(id) != live[0].get(id)))
            .collect()
    }

    /// `Result<alts[i], …>` of the alternatives from `i` on, the last one plain.
    fn answer(&self, i: usize) -> Ty {
        let t = self.alts[i].clone();
        if i + 1 == self.alts.len() {
            return t;
        }
        Ty::Named("Result".into(), None, vec![t, self.answer(i + 1)])
    }
}

impl BodyElab<'_, '_> {
    /// The locals `n` borrows, or that what it names holds a borrow of: an argument's, or a
    /// `let`'s, whose type can hold a borrow.
    pub(super) fn lenders(&self, n: Child<'_>, out: &mut BTreeSet<usize>) {
        if let Child::Expr(e) = n {
            match &e.kind {
                ExprKind::Var(x) => {
                    let held = self.lookup_slot(x).and_then(|id| self.holds.get(&id));
                    out.extend(held.into_iter().flatten());
                }
                ExprKind::Borrow(_, p) => {
                    out.extend(Self::place_root_var(p).and_then(|x| self.lookup_slot(x)));
                }
                _ => {}
            }
        }
        n.children(|c| self.lenders(c, out));
    }

    /// Notes what local `id`, given the value of `e`, may borrow from here on.
    pub(super) fn note_holds(&mut self, id: usize, e: &Expr) {
        if !self
            .idx
            .carries_borrow_with(&self.slots[id].ty, self.tparams.into())
        {
            return;
        }
        let mut from = BTreeSet::new();
        self.lenders(Child::Expr(e), &mut from);
        if !from.is_empty() {
            self.holds.entry(id).or_default().extend(from);
        }
    }

    /// Adds the exits under `n`, inside loops labelled `inner`, that leave the code `n` is in.
    fn leaving(&self, n: Child<'_>, inner: &mut Vec<Option<String>>, out: &mut Vec<Leaving>) {
        let mut note = |to, label: &Option<String>, error, val: Option<&Expr>| {
            let ty = match val {
                Some(v) => Some(self.expr_ty(v.id).clone()).filter(|t| *t != Ty::Never),
                None => Some(Ty::Unit),
            };
            match (out.iter_mut()).find(|l| l.to == to && l.error == error) {
                Some(l) => l.ty = l.ty.take().or(ty),
                None => out.push(Leaving {
                    to,
                    label: label.clone(),
                    error,
                    ty,
                }),
            }
        };
        let mut looped = None;
        if let Child::Expr(e) = n {
            let stays = |label: &Option<String>| match label {
                Some(l) => inner.iter().any(|i| i.as_ref() == Some(l)),
                None => !inner.is_empty(),
            };
            match &e.kind {
                // A closure's exits are its own.
                ExprKind::Closure { .. } | ExprKind::Dyn { .. } => return,
                ExprKind::Return(v) => {
                    note(To::Return, &None, self.error_exit(e.id), v.as_deref());
                }
                ExprKind::Break(l, v) if !stays(l) => {
                    if let Some(i) = self.find_loop(l.as_deref()) {
                        note(To::Loop(i, false), l, false, v.as_deref());
                    }
                }
                ExprKind::Continue(l) if !stays(l) => {
                    if let Some(i) = self.find_loop(l.as_deref()) {
                        note(To::Loop(i, true), l, false, None);
                    }
                }
                ExprKind::Loop(l, _) | ExprKind::For { label: l, .. } => looped = Some(l.clone()),
                ExprKind::FieldLoop { .. } => looped = Some(None),
                _ => {}
            }
        }
        let depth = inner.len();
        inner.extend(looped);
        n.children(|c| self.leaving(c, inner, out));
        inner.truncate(depth);
    }

    /// The scope an exit to `to` leaves everything inside of.
    pub(super) fn target_scope(&self, to: To) -> usize {
        match to {
            To::Return => self.body_scope,
            To::Loop(i, _) => self.loops[i].scope_depth,
        }
    }

    /// The `with` of `handler` on `args`, of type `ty`, whose exits `body` takes must follow it:
    /// one of them destroys a local its fields borrow, and code of the handler runs as the exit
    /// crosses the `with`. None where a clause gives the `with` a value of its own, whose type
    /// the answer would not have; the checker refuses the exit there.
    pub(super) fn defer_exits(
        &self,
        (handler, args): (&str, &[Expr]),
        body: &Block,
        ty: &Ty,
        flow: &Flow,
    ) -> Option<Deferred> {
        let h = self.idx.handler(handler)?;
        // A field's destruction gives a handler without `finally` one (§9.9).
        let ends = |f: &Param| {
            self.idx
                .must_destroy_with(&f.ty, h.tparams.as_slice().into())
        };
        if !reads_at_exit(h) && !h.fields.iter().any(ends) || !passes_answer(h) {
            return None;
        }
        let mut reads = BTreeSet::new();
        for a in args {
            let t = self.expr_ty(a.id);
            if self.idx.carries_borrow_with(t, self.tparams.into()) {
                self.lenders(Child::Expr(a), &mut reads);
            }
        }
        reads.retain(|&id| {
            flow.get(id) && (self.slots[id].implicit || self.slots[id].canon.is_some())
        });
        if reads.is_empty() {
            return None;
        }
        let mut exits = Vec::new();
        self.leaving(Child::Block(body), &mut Vec::new(), &mut exits);
        exits.retain(|l| l.ty.is_some());
        let left = |l: &Leaving| {
            let from = self.target_scope(l.to);
            (self.scopes[from..].iter()).any(|s| s.ids.iter().any(|id| reads.contains(id)))
        };
        if !exits.iter().any(left) {
            return None;
        }
        let goes_on = *ty != Ty::Never;
        let alts = (goes_on.then(|| ty.clone()).into_iter())
            .chain(exits.iter().filter_map(|l| l.ty.clone()))
            .collect();
        Some(Deferred {
            label: format!("__leave{}", self.next_with_id),
            scopes: self.scopes.len(),
            before: self.slots.len(),
            ends: BTreeSet::new(),
            alts,
            goes_on,
            flows: vec![Vec::new(); exits.len()],
            exits,
        })
    }

    /// Elaborates `body` by `run`, with the exits of the `with` it is of written after that `with`
    /// where `d` is given and what follows it can say what is owned: the `with` with the paths of
    /// its exits, or `None` where they stay in its body. A body that moves a local declared
    /// before the `with` on one path is run again with the exits destroying it on theirs.
    pub(super) fn run_deferred(
        &mut self,
        mut d: Option<Deferred>,
        body: &mut Block,
        flow: &mut Flow,
        t: &mut Trace,
        mut run: impl FnMut(&mut Self, &mut Block, &mut Flow, &mut Trace),
    ) -> Option<Deferred> {
        while let Some(first) = d.take() {
            let (written, start, trace) = (body.clone(), flow.clone(), t.clone());
            let (slots, errors) = (self.slots.len(), self.errors.len());
            let (reported, holds) = (self.reported.clone(), self.holds.clone());
            let ends = first.ends.clone();
            let again = Deferred {
                flows: vec![Vec::new(); first.exits.len()],
                ..first.clone()
            };
            self.deferred.push(first);
            run(self, body, flow, t);
            let done = self.deferred.pop().expect("pushed above");
            let unlike = done.unlike(flow);
            if unlike.is_empty() {
                return Some(done);
            }
            (*body, *flow, *t) = (written, start, trace);
            self.slots.truncate(slots);
            self.implicit_slots.retain(|&id| id < slots);
            self.canon_slots.retain(|&id| id < slots);
            self.closure_targets.retain(|&id, _| id < slots);
            self.errors.truncate(errors);
            (self.reported, self.holds) = (reported, holds);
            // Destroyed at the exits already, and still owned at the end or the other way round.
            if unlike.iter().any(|id| !ends.contains(id)) {
                d = Some(Deferred {
                    ends: ends.into_iter().chain(unlike).collect(),
                    ..again
                });
            }
        }
        run(self, body, flow, t);
        None
    }

    /// Whether `return` `id` is a `?`'s, or stands after a `with` for one.
    pub(super) fn error_exit(&self, id: ExprId) -> bool {
        self.try_exits.contains(&id) || self.moved_exits.contains(&id)
    }

    /// Whether an exit to scope `target` leaves slot `id` to what follows a `with` it crosses.
    pub(super) fn left_to_with(&self, id: usize, target: usize) -> bool {
        (self.deferred.iter())
            .any(|d| d.crossed_by(target) && id < d.before && !d.ends.contains(&id))
    }

    /// Exit `e` to `to`, which crosses the innermost deferred `with`: it destroys `ends`, then
    /// answers that `with` with its value, taken in `flow`, which ends there.
    pub(super) fn answer_with_exit(
        &mut self,
        e: &mut Expr,
        (to, error): (To, bool),
        ends: &[usize],
        flow: &mut Flow,
    ) {
        let span = e.span;
        let val = match std::mem::replace(&mut e.kind, ExprKind::Unit) {
            ExprKind::Return(v) | ExprKind::Break(_, v) => v.map(|v| *v),
            _ => None,
        };
        let mut val = val.unwrap_or_else(|| self.mk_expr(ExprKind::Unit, Ty::Unit, span));
        let mut stmts = Vec::new();
        if !ends.is_empty() {
            let ty = self.expr_ty(val.id).clone();
            let (tmp, _) = self.bind_temp(val, ty.clone(), span, &mut stmts);
            val = self.mk_expr(ExprKind::Var(tmp), ty, span);
            if error {
                self.push_exit_consumes(ends, span, &mut stmts);
            } else {
                self.push_destroys(ends, span, &mut stmts);
            }
        }
        for &id in ends {
            flow.set(id, false);
        }
        let mut d = self.deferred.pop().expect("a deferred `with`");
        let i = (d.exits.iter())
            .position(|l| l.to == to && l.error == error)
            .expect("each exit of its body was found");
        d.flows[i].push(flow.clone());
        flow.dead = true;
        let answer = self.answer_with(&d, i + usize::from(d.goes_on), val, span);
        let leave = ExprKind::Break(Some(d.label.clone()), Some(Box::new(answer)));
        self.deferred.push(d);
        let leave = self.mk_expr(leave, Ty::Never, span);
        let block = Block {
            stmts,
            tail: Some(Box::new(leave)),
            span,
            end: span,
            id: self.ids.block(),
        };
        *e = self.mk_expr(ExprKind::Block(block), Ty::Never, span);
    }

    /// `val` as alternative `i` of what `d` answers.
    fn answer_with(&mut self, d: &Deferred, i: usize, val: Expr, span: Span) -> Expr {
        let last = d.alts.len() - 1;
        let mut out = val;
        for at in (0..=i.min(last)).rev() {
            if at == last {
                continue;
            }
            let ty = d.answer(at);
            let Ty::Named(_, _, args) = &ty else {
                unreachable!("an alternative before the last is a `Result`'s")
            };
            let call = ExprKind::Call {
                callee: if at == i { "Ok" } else { "Err" }.to_string(),
                targs: args.iter().map(|t| (t.clone(), span)).collect(),
                caps: Vec::new(),
                args: vec![out],
            };
            out = self.mk_expr(call, ty, span);
        }
        out
    }

    /// The body of deferred `with` `d`, elaborated as `body`, which answers through `d.label`.
    fn answering(&mut self, d: &Deferred, body: Block, ty: &Ty) -> Block {
        let (span, end) = (body.span, body.end);
        let mut tail = self.mk_expr(ExprKind::Block(body), ty.clone(), span);
        if d.goes_on {
            let answer = self.answer_with(d, 0, tail, end);
            let go = ExprKind::Break(Some(d.label.clone()), Some(Box::new(answer)));
            tail = self.mk_expr(go, Ty::Never, end);
        }
        let looped = self.tail_block(tail, span, end);
        let kind = ExprKind::Loop(Some(d.label.clone()), looped);
        let run = self.mk_expr(kind, d.answer(0), span);
        self.tail_block(run, span, end)
    }

    fn tail_block(&mut self, tail: Expr, span: Span, end: Span) -> Block {
        Block {
            stmts: Vec::new(),
            tail: Some(Box::new(tail)),
            span,
            end,
            id: self.ids.block(),
        }
    }

    /// `e`, the `with` of type `ty` whose exits `d` holds: it answers, and what it answers is
    /// done after it. Returns the `with`'s own id, where a guard of its abort points sits.
    pub(super) fn leave_after(
        &mut self,
        e: &mut Expr,
        d: Deferred,
        (ty, before): (Ty, &Flow),
        t: &mut Trace,
    ) -> ExprId {
        let span = e.span;
        let ExprKind::With { body, .. } = &mut e.kind else {
            unreachable!("a deferred `with`")
        };
        let empty = Block {
            stmts: Vec::new(),
            tail: None,
            span: body.span,
            end: body.end,
            id: body.id,
        };
        let run = std::mem::replace(body, empty);
        *body = self.answering(&d, run, &ty);
        let kind = std::mem::replace(&mut e.kind, ExprKind::Unit);
        let with = self.mk_expr(kind, d.answer(0), span);
        let at = with.id;
        let name = self.fresh_temp();
        let next = self.next_step(&d, 0, &name, before, t, span);
        let stmts = vec![Stmt::Let {
            name,
            ty: temp_annotation(&d.answer(0), &with),
            ty_span: span,
            init: with,
            span,
        }];
        let done = Block {
            stmts,
            tail: Some(Box::new(next)),
            span,
            end: span,
            id: self.ids.block(),
        };
        *e = self.mk_expr(ExprKind::Block(done), ty, span);
        at
    }

    /// What follows deferred `with` `d`, whose alternatives from `i` on local `name` holds: its
    /// value, or the exit it answered with, `before` what was owned where it was installed.
    fn next_step(
        &mut self,
        d: &Deferred,
        i: usize,
        name: &str,
        before: &Flow,
        t: &mut Trace,
        span: Span,
    ) -> Expr {
        if i + 1 == d.alts.len() {
            return self.step(d, i, name, before, t, span);
        }
        let (now, later) = (self.fresh_temp(), self.fresh_temp());
        let first = self.step(d, i, &now, before, t, span);
        let rest = self.next_step(d, i + 1, &later, before, t, span);
        let arm = |variant: &str, binder: String, body: Expr| MatchArm {
            pats: vec![VariantPat {
                variant: variant.to_string(),
                variant_span: span,
                binders: vec![(binder, span)],
                has_parens: true,
            }],
            body,
            span,
        };
        let arms = vec![arm("Ok", now, first), arm("Err", later, rest)];
        let ty = match d.goes_on && i == 0 {
            true => d.alts[0].clone(),
            false => Ty::Never,
        };
        let held = self.mk_expr(ExprKind::Var(name.to_string()), d.answer(i), span);
        let kind = ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: Box::new(held),
            arms,
        };
        self.mk_expr(kind, ty, span)
    }

    /// Alternative `i` of deferred `with` `d`, whose value local `name` is.
    fn step(
        &mut self,
        d: &Deferred,
        i: usize,
        name: &str,
        before: &Flow,
        t: &mut Trace,
        span: Span,
    ) -> Expr {
        let val = self.mk_expr(ExprKind::Var(name.to_string()), d.alts[i].clone(), span);
        let Some(at) = i.checked_sub(usize::from(d.goes_on)) else {
            return val;
        };
        let l = &d.exits[at];
        let val = (d.alts[i] != Ty::Unit).then(|| Box::new(val));
        let kind = match l.to {
            To::Return => ExprKind::Return(val),
            To::Loop(_, false) => ExprKind::Break(l.label.clone(), val),
            To::Loop(_, true) => ExprKind::Continue(l.label.clone()),
        };
        let mut exit = self.mk_expr(kind, Ty::Never, span);
        if l.error {
            self.moved_exits.insert(exit.id);
        }
        // An exit no path takes is still code: it ends what the `with` was installed beside.
        let mut flow = match &d.flows[at][..] {
            [] => before.clone(),
            paths => Self::join_flows(paths),
        };
        self.visit_exit(&mut exit, &mut flow, t);
        exit
    }
}
