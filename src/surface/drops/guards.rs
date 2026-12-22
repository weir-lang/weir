//! Unwind guards (surface.md §9.6–§9.7): a body's trace of sites, abort points and moves,
//! recorded as the walk visits them, and the guards placed from it, outermost site first.

use super::*;

/// A statement or an abort point, which an implicit guard may wrap.
#[derive(Clone, Debug)]
pub(super) struct Site {
    /// The expression a guard on this site wraps: a statement's (a `let`'s initialiser, an
    /// assignment's right side) or the abort point itself.
    at: ExprId,
    origin: Span,
    /// For a statement, the slots rule 6 guards (`Scope::unwind`) its block declared before it.
    cands: Vec<usize>,
    /// For an abort point, its own record.
    point: Option<usize>,
    children: Vec<usize>,
    /// The records of `Trace::points` and `Trace::moves` made inside it.
    points: std::ops::Range<usize>,
    moves: std::ops::Range<usize>,
    /// `next_with_id`, `slots.len()` and the tick where it starts.
    with_mark: u32,
    slot_mark: usize,
    tick: u64,
    /// The slots owned where it ends; `None` when it never ends normally. A guard may only
    /// name what the guarded expression leaves owned (W-GuardMoved).
    end_owned: Option<Vec<bool>>,
    /// Whether it is inside an `unsafe` block, where no guard is placed implicitly (§9.8).
    in_unsafe: bool,
    /// The abort-implicit slots in scope where it starts whose canonical consumer needs a
    /// capability no binder in scope there serves, each with that capability's effect: a guard
    /// here cannot call it (`canon_missing`).
    canon_missing: Vec<(usize, String)>,
    /// The boxed ones whose consumer can be called there, each with the capabilities it takes:
    /// Core W's shorthand names no box, so the guard writes the call (R-Canonical).
    boxed: Vec<(usize, Rc<[String]>)>,
}

/// The implicit destroys one guard runs, a boxed abort-implicit slot with the capabilities of
/// its consumer's call, and where they come from.
pub(super) struct Guarded {
    slots: BTreeMap<usize, Option<Rc<[String]>>>,
    origin: Span,
}

impl<'a, 'p> BodyElab<'a, 'p> {
    /// Runs `f` with a trace of its own (a body, a written guard's block) and places that
    /// trace's guards.
    pub(super) fn traced(&mut self, f: impl FnOnce(&mut Self, &mut Trace)) {
        let mut t = Trace::default();
        f(self, &mut t);
        self.place_trace(&t);
    }

    /// Places the guards of a trace's sites (§9.6), from its outermost sites in.
    pub(super) fn place_trace(&mut self, t: &Trace) {
        for &r in &t.roots {
            self.place(t, r, &[]);
        }
    }

    /// Starts a site inside the innermost open one; `cands` are a statement's own slots.
    pub(super) fn open_site(&mut self, t: &mut Trace, origin: Span, cands: Vec<usize>) -> usize {
        self.tick += 1;
        let mut canon_missing = Vec::new();
        let mut boxed = Vec::new();
        let mut asked: Vec<(&str, Option<String>)> = Vec::new();
        for &y in &self.canon_slots {
            let s = &self.slots[y];
            let Some(g) = s.canon.as_deref().filter(|_| s.closed.is_none()) else {
                continue;
            };
            if self.boxed_canon(y) {
                match self.canon_caps(y) {
                    Ok(caps) => boxed.push((y, caps.into())),
                    Err(effect) => canon_missing.push((y, effect)),
                }
                continue;
            }
            let missing = match asked.iter().find(|(h, _)| *h == g) {
                Some((_, m)) => m.clone(),
                None => {
                    let m = self.canon_missing_cap(g);
                    asked.push((g, m.clone()));
                    m
                }
            };
            if let Some(effect) = missing {
                canon_missing.push((y, effect));
            }
        }
        let id = t.sites.len();
        t.sites.push(Site {
            at: ExprId::default(),
            origin,
            cands,
            point: None,
            children: Vec::new(),
            points: t.points.len()..t.points.len(),
            moves: t.moves.len()..t.moves.len(),
            with_mark: self.next_with_id,
            slot_mark: self.slots.len(),
            tick: self.tick,
            end_owned: None,
            in_unsafe: self.unsafe_depth > 0,
            canon_missing,
            boxed,
        });
        t.open.push(id);
        id
    }

    /// Ends site `id`, whose guard would wrap the expression `at`, with `flow` after it.
    pub(super) fn close_site(&mut self, t: &mut Trace, id: usize, at: ExprId, flow: &Flow) {
        debug_assert_eq!(t.open.last(), Some(&id));
        t.open.pop();
        let (points, moves) = (t.points.len(), t.moves.len());
        let site = &mut t.sites[id];
        site.at = at;
        site.points.end = points;
        site.moves.end = moves;
        site.end_owned = (!flow.dead).then(|| flow.owned.clone());
        match t.open.last() {
            Some(&parent) => t.sites[parent].children.push(id),
            None => t.roots.push(id),
        }
    }

    /// Whether slot `y` must be destroyed where `p` aborts to `target`: it is owned there and
    /// the target encloses its scope.
    fn needs(&self, p: &PointRec, target: Target, y: usize) -> bool {
        p.owned.get(y).copied().unwrap_or(false) && target.encloses(self.slots[y].with_mark)
    }

    /// §9.6 at site `x` of `t`, with `inherited` the slots an enclosing site could not hold.
    /// A slot that every abort crossing `x` must destroy, and that `x` leaves owned, is
    /// guarded here; one that some abort must destroy but `x` cannot hold moves to the sites
    /// inside `x`, with every slot declared after it so that each abort still destroys in
    /// reverse declaration order. A slot one of `x`'s own aborts must destroy cannot move
    /// inside: `S-Unwind` (§9.7).
    fn place(&mut self, t: &Trace, x: usize, inherited: &[usize]) {
        let site = &t.sites[x];
        let mut cands: Vec<usize> = inherited.iter().chain(&site.cands).copied().collect();
        cands.sort_unstable();
        cands.dedup();
        let crossing: Vec<(&PointRec, Target)> = (t.points[site.points.clone()].iter())
            .flat_map(|p| p.targets.iter().map(move |&tg| (p, tg)))
            .filter(|&(_, tg)| tg.encloses(site.with_mark))
            .collect();
        let own = site.point.map(|p| &t.points[p]);
        let own_needs = |s: &Self, y: usize| {
            own.is_some_and(|p| {
                (p.targets.iter()).any(|&tg| tg.encloses(site.with_mark) && s.needs(p, tg, y))
            })
        };
        let left_owned =
            |y: usize| (site.end_owned.as_ref()).is_none_or(|o| o.get(y).copied().unwrap_or(false));
        // Per slot that some crossing abort must destroy: whether a guard here cannot hold it.
        let class: Vec<(usize, bool, bool)> = (cands.iter())
            .map(|&y| {
                let need = |&(p, tg): &(&PointRec, Target)| self.needs(p, tg, y);
                let mixed = !crossing.iter().all(need) || !left_owned(y);
                (y, crossing.iter().any(need), mixed)
            })
            .filter(|&(_, some, _)| some)
            .collect();
        let first_mixed = class.iter().find(|c| c.2).map(|c| c.0);
        let mut here = BTreeSet::new();
        let mut down = Vec::new();
        for &(y, _, mixed) in &class {
            let hold = !mixed && (first_mixed.is_none_or(|m| y < m) || own_needs(self, y));
            if hold && !self.shadowed(y, site) {
                here.insert(y);
            } else if self.slots[y].canon.is_some() {
                // An abort-implicit slot no guard here can consume is left to the aborts
                // inside, and what none guards is the checker's to judge (R-Edge), as before
                // elaboration guarded such slots.
                if !hold {
                    down.push(y);
                }
            } else if hold || own_needs(self, y) {
                self.unplaceable(t, x, y);
            } else {
                down.push(y);
            }
        }
        // An abort-implicit slot's consumer resolves its capabilities at the guard (R-Canonical
        // clause 6): one no binder here serves is S-Cap, at the abort.
        for &(y, ref effect) in &site.canon_missing {
            if here.remove(&y) {
                self.report_canon_cap(t, x, y, effect);
            }
        }
        if !here.is_empty() {
            if site.in_unsafe {
                let ids: Vec<usize> = here.iter().copied().collect();
                self.unsafe_destroys(&ids, site.origin, true);
            }
            let g = (self.guards.entry(site.at)).or_insert_with(|| Guarded {
                slots: BTreeMap::new(),
                origin: site.origin,
            });
            let caps = |y: usize| {
                let boxed = site.boxed.iter().find(|(z, _)| *z == y);
                boxed.map(|(_, caps)| caps.clone())
            };
            g.slots.extend(here.into_iter().map(|y| (y, caps(y))));
        }
        for &c in &site.children {
            self.place(t, c, &down);
        }
    }

    /// Whether a slot declared after `y` and still in scope at `site` has `y`'s name, so a
    /// `destroy` there would name it instead.
    fn shadowed(&self, y: usize, site: &Site) -> bool {
        let name = &self.slots[y].name;
        (y + 1..site.slot_mark).any(|z| {
            let s = &self.slots[z];
            &s.name == name && s.closed.is_none_or(|c| c > site.tick)
        })
    }

    /// §9.7: no guard can destroy `y` at exactly the aborts of site `x` that must.
    fn unplaceable(&mut self, t: &Trace, x: usize, y: usize) {
        let site = &t.sites[x];
        let span = (t.moves[site.moves.clone()].iter())
            .find(|m| m.slot == y)
            .map_or(site.origin, |m| m.span);
        self.report_unwind(y, span);
    }

    fn report_unwind(&mut self, y: usize, span: Span) {
        if self.reported.insert((y, span)) {
            let name = &self.slots[y].name;
            self.errors.push(SurfaceError::new(
                SRule::Unwind,
                span,
                format!("bind the call that may abort before moving `{name}`"),
            ));
        }
    }

    /// S-Cap: abort-implicit slot `y` needs its consumer's guard at site `x`, where no binder
    /// serves `effect`, a capability of the consumer's row. Reported at the site's first
    /// abort point.
    fn report_canon_cap(&mut self, t: &Trace, x: usize, y: usize, effect: &str) {
        fn first_point(t: &Trace, x: usize) -> Option<Span> {
            let s = &t.sites[x];
            match s.point {
                Some(_) => Some(s.origin),
                None => s.children.iter().find_map(|&c| first_point(t, c)),
            }
        }
        let span = first_point(t, x).unwrap_or(t.sites[x].origin);
        if !self.reported.insert((y, span)) {
            return;
        }
        let msg = self.canon_cap_msg(y, effect, "where this may abort");
        self.errors.push(SurfaceError::new(SRule::Cap, span, msg));
    }

    /// The `S-Cap` of a consumer of slot `y` that no capability in scope serves `effect` of,
    /// consumed `at` (where this may abort, where a `?` returns).
    pub(super) fn canon_cap_msg(&self, y: usize, effect: &str, at: &str) -> String {
        let s = &self.slots[y];
        let (name, ty) = (&s.name, &s.ty);
        let g = s.canon.as_deref().unwrap_or_default();
        let row: Vec<String> = (self.idx.fn_decl(g).into_iter())
            .flat_map(|f| &f.caps)
            .map(|p| {
                let args: Vec<Ty> = p.effect_args.iter().map(|(t, _)| t.clone()).collect();
                crate::syntax::fmt_effect(&p.effect, &args)
            })
            .collect();
        format!(
            "`{name}: {ty}` is live {at}, so it is consumed here by its type's `#[on_abort = {g}]`, whose row is `with {}`; no capability in scope serves its `{effect}`: add `{effect}` to the row, or consume `{name}` before this point",
            row.join(", ")
        )
    }

    /// Wraps each expression under `n` that `guards` names in its guard, after its children: a
    /// closure's body before its `move(…)` guards.
    pub(super) fn apply_guards(&mut self, n: ChildMut<'_>, guards: &HashMap<ExprId, Guarded>) {
        let e = match n {
            ChildMut::Expr(e) => e,
            b @ ChildMut::Block(_) => return b.children(|c| self.apply_guards(c, guards)),
        };
        if let ExprKind::Closure { body, moves, .. } = &mut e.kind {
            self.apply_guards(ChildMut::Block(body), guards);
            for m in moves {
                if let Some(Guard::Block(b)) = &mut m.guard {
                    self.apply_guards(ChildMut::Block(b), guards);
                }
            }
        } else {
            ChildMut::Expr(&mut *e).children(|c| self.apply_guards(c, guards));
        }
        if let Some(g) = guards.get(&e.id) {
            self.wrap_guard(e, g);
        }
    }

    /// `e on_abort { destroy y; … }` for `g`'s slots in reverse declaration order, an
    /// abort-implicit slot `x` among them by `on_abort x` (§9.6): each run of destroys is one
    /// block, in which a boxed one's consumer is called, each other consumer a guard of its own
    /// around the guards of the slots declared after it, so they run innermost first. A guard
    /// the program wrote on `e` keeps its block, followed by the first run's destroys.
    fn wrap_guard(&mut self, e: &mut Expr, g: &Guarded) {
        let ids: Vec<usize> = g.slots.keys().rev().copied().collect();
        let mut rest = &ids[..];
        let mut written = matches!(e.kind, ExprKind::OnAbort(_, Guard::Block(_)));
        while let Some(&y) = rest.first() {
            let shorthand = |s: &Self, z: usize| s.slots[z].canon.is_some() && !s.boxed_canon(z);
            let guard = if shorthand(self, y) {
                rest = &rest[1..];
                Guard::Canonical(self.slots[y].name.clone(), g.origin)
            } else {
                let n = (rest.iter()).take_while(|&&z| !shorthand(self, z)).count();
                let mut destroys = Vec::new();
                for &z in &rest[..n] {
                    match &g.slots[&z] {
                        Some(caps) => self.push_consume(z, caps, g.origin, &mut destroys),
                        None => self.push_destroys(&[z], g.origin, &mut destroys),
                    }
                }
                rest = &rest[n..];
                if written && let ExprKind::OnAbort(_, Guard::Block(b)) = &mut e.kind {
                    if let Some(tail) = b.tail.take() {
                        b.stmts.push(Stmt::Expr(*tail));
                    }
                    b.stmts.extend(destroys);
                    written = false;
                    continue;
                }
                Guard::Block(Block {
                    stmts: destroys,
                    tail: None,
                    span: g.origin,
                    end: g.origin,
                    id: self.ids.block(),
                })
            };
            written = false;
            let ety = self.expr_ty(e.id).clone();
            let inner = take_expr(e);
            *e = self.mk_expr(ExprKind::OnAbort(Box::new(inner), guard), ety, g.origin);
        }
    }

    /// Abort point `site` after its operands (`t`'s moves since `moves_start`), which it takes:
    /// what was moved into them is no longer in flight (`record_point`).
    pub(super) fn abort_point(
        &mut self,
        flow: &mut Flow,
        t: &mut Trace,
        targets: &[Target],
        moves_start: usize,
        site: usize,
    ) {
        self.record_point(flow, t, targets, moves_start, site);
        flow.settle(moves_start);
    }

    /// Unless the path is dead, `site` aborts here to `targets`, recorded with the slots owned
    /// here. A value moved before `moves_start` and still in flight is lost if this aborts
    /// past where it was moved: `S-Unwind` (§9.7).
    pub(super) fn record_point(
        &mut self,
        flow: &Flow,
        t: &mut Trace,
        targets: &[Target],
        moves_start: usize,
        site: usize,
    ) {
        if !flow.dead && !targets.is_empty() {
            for &i in flow.inflight.iter().take_while(|&&i| i < moves_start) {
                let m = &t.moves[i];
                if self.slots[m.slot].implicit && targets.iter().any(|tg| tg.encloses(m.with_mark))
                {
                    let (slot, span) = (m.slot, m.span);
                    self.report_unwind(slot, span);
                }
            }
            t.sites[site].point = Some(t.points.len());
            t.points.push(PointRec {
                targets: targets.to_vec(),
                owned: flow.owned.clone(),
            });
        }
    }

    /// Ends point `site`, if its call may abort, at the call `at`.
    pub(super) fn close_point(
        &mut self,
        t: &mut Trace,
        site: Option<usize>,
        at: ExprId,
        flow: &Flow,
    ) {
        if let Some(site) = site {
            self.close_site(t, site, at, flow);
        }
    }

    /// A move of the slot `name` names, unless it is copy; `in_flight` when its value becomes
    /// an operand (not when `destroy` and the like consume it).
    pub(super) fn move_named(
        &self,
        name: &str,
        span: Span,
        in_flight: bool,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        if let Some(id) = self.lookup_slot(name)
            && !self.is_copy(&self.slots[id].ty)
        {
            self.record_move(id, span, in_flight, flow, t);
        }
    }

    pub(super) fn record_move(
        &self,
        id: usize,
        span: Span,
        in_flight: bool,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        if !flow.dead && flow.get(id) {
            flow.set(id, false);
            if in_flight {
                flow.inflight.push(t.moves.len());
            }
            t.moves.push(MoveRec {
                slot: id,
                span,
                with_mark: self.next_with_id,
            });
        }
    }
}
