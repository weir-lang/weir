//! An arm reached: the values its binders take (`materialize`), its body lowered (`emit_leaf`),
//! and behind its guard (`emit_guard`), what the guard sees of each binder (`guard_view`).

use super::super::discard::consumers;
use super::*;

impl BodyLowerer<'_> {
    /// A field part of an element `MatchEmit::lazy` borrows, borrowed through the local its arm
    /// holds the element's `get_mut` in (`emit_leaf`): `&mut (*__pN).f.g`, the fields from that
    /// element down, `&` where a borrow the element holds is one; none when no such element is
    /// above it.
    fn lazy_field(&mut self, occ: &[u32], span: Span, em: &MatchEmit<'_>) -> Option<(Expr, ITy)> {
        let mut fields = Vec::new();
        let mut at = occ;
        let held = loop {
            let st = em.occs.get(at)?;
            if em.lazy.contains_key(at) {
                break em.lazy_held.get(at)?.clone();
            }
            fields.push((st.field.clone()?, st.ty.clone()));
            at = &at[..at.len() - 1];
        };
        let elem_ty = em.occs[at].ty.clone();
        let var_ty = ITy::Borrow(Mutability::Mut, Box::new(elem_ty.clone()), None);
        let var = self.mk(ExprKind::Var(held), span, var_ty);
        let deref = ExprKind::Deref(Box::new(var), Vec::new());
        let mut place = self.mk(deref, span, elem_ty.clone());
        let mut ty = elem_ty;
        for (f, t) in fields.into_iter().rev() {
            place = self.struct_at(place, &ty, span);
            place = self.mk(ExprKind::Field(Box::new(place), f), span, t.clone());
            ty = t;
        }
        let m = em.lent(occ).unwrap_or(Mutability::Mut);
        let t = ITy::Borrow(m, Box::new(ty), None);
        Some(self.typed(ExprKind::Borrow(m, Box::new(place)), span, t))
    }

    /// The value at `occ` for a binder: its local, or (by value, once tested) the variant
    /// rebuilt from its fields, or (borrowing, at the scrutinee) the scrutinee borrowed again,
    /// or a struct's field: borrowed, or by value copied out of it in place; a part of a `&mut`
    /// slice borrowed afresh (`MatchEmit::lazy`).
    fn materialize(&mut self, occ: &Occ, span: Span, em: &MatchEmit<'_>) -> (Expr, ITy) {
        if let Some((e, _)) = em.lazy.get(occ) {
            return self.lower_sugar(&e.clone(), None);
        }
        let st = &em.occs[occ];
        let ty = st.ty.clone();
        if let Some(f) = st.field.clone() {
            // A field of an element of a `&mut` slice borrowed in its arm (`slice.rs`).
            if let Some(borrowed) = self.lazy_field(occ, span, em) {
                return borrowed;
            }
            let place = self.occ_value(occ, span, em);
            return match em.lent(occ) {
                Some(m) => {
                    let t = ITy::Borrow(m, Box::new(ty), None);
                    self.typed(ExprKind::Borrow(m, Box::new(place)), span, t)
                }
                None if self.ity_is_copy(&ty) => (place, ty),
                None => {
                    let msg = match self.glue_home(&occ[..occ.len() - 1], span, em) {
                        Some((core, module)) => format!(
                            "binding field `{f}` by value would take `{}` apart, which runs no \
                             drop glue for it, and only module `{module}`, declaring it, may: \
                             match on a borrow (`match &e`) to bind it, or {}",
                            self.env.scope.declared_name(&core),
                            consumers(self.env, &core)
                        ),
                        None => format!(
                            "binding field `{f}` by value would move it out of its struct, whose \
                             drop glue keeps it whole: match on a borrow (`match &e`) to bind it"
                        ),
                    };
                    self.err(SRule::Match, span, msg);
                    self.error_node(span)
                }
            };
        }
        match (em.lent(occ), &st.rebuilt, &st.local) {
            (Some(m), _, Some(l)) => {
                let t = ITy::Borrow(m, Box::new(ty), None);
                self.typed(ExprKind::Var(l.clone()), span, t)
            }
            (Some(m), _, None) => {
                let (place, pty) = self.lower_place_or_expr(em.scrutinee);
                let t = ITy::Borrow(m, Box::new(pty), None);
                self.typed(ExprKind::Borrow(m, Box::new(place)), span, t)
            }
            (None, Some(rb), _) if !st.in_place => {
                let rb = rb.clone();
                let args = rb
                    .fields
                    .iter()
                    .map(|f| self.materialize(f, span, em).0)
                    .collect::<Vec<_>>();
                let ety = ITy::Named(rb.en.clone(), rb.home.clone(), rb.targs.clone());
                let targs = (rb.targs.iter())
                    .map(|t| (self.infer.resolve(t), span))
                    .collect();
                // A struct taken apart is rebuilt as its literal.
                if let Some(names) = rb.names {
                    let fields = (names.into_iter().zip(args))
                        .map(|(name, value)| FieldInit { name, span, value })
                        .collect();
                    let lit = self.mk(
                        ExprKind::StructLit(rb.en, Vec::new(), fields),
                        span,
                        ety.clone(),
                    );
                    self.per.targs_itys.insert(lit.id, targs);
                    return (lit, ety);
                }
                if args.is_empty() && rb.targs.is_empty() {
                    return self.typed(ExprKind::Var(rb.variant), span, ety);
                }
                let call = self.mk(
                    ExprKind::Call {
                        callee: rb.variant,
                        targs: Vec::new(),
                        caps: Vec::new(),
                        args,
                    },
                    span,
                    ety.clone(),
                );
                self.per.targs_itys.insert(call.id, targs);
                (call, ety)
            }
            (None, _, Some(l)) => self.typed(ExprKind::Var(l.clone()), span, ty),
            (None, _, None) => {
                unreachable!("the scrutinee is held in a local unless tested first")
            }
        }
    }

    /// The struct at `occ`, by Core W name, and the module declaring it, when it declares `drop`
    /// in another file than `span`'s, which therefore may not take it apart (W-Move clause 3,
    /// surface.md §5 "Patterns").
    fn glue_home(&self, occ: &[u32], span: Span, em: &MatchEmit<'_>) -> Option<(String, String)> {
        let ITy::Named(st, ..) = self.infer.resolve(&em.occs.get(occ)?.ty) else {
            return None;
        };
        let home = self.env.scope.home_file(&st)?;
        (self.env.decls.has_drop_caps(&st) && home != span.file)
            .then(|| (st, self.env.scope.module_display(home)))
    }

    pub(super) fn emit_leaf(
        &mut self,
        arm: usize,
        binds: &[(ast::Ident, Occ)],
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        self.caps.restore(em.saved_moved.clone());
        if em.borrow.is_none() && !em.lowered.contains(&arm) {
            self.moved_twice(binds, em);
        }
        self.push_scope();
        let mut stmts = Vec::new();
        if em.borrow.is_none() {
            self.glue_kept(arm, binds, &mut stmts, em);
        }
        // A `&mut` slice's element whose fields the arm binds is borrowed once for them all.
        let mut held = Vec::new();
        for (_, occ) in binds {
            let Some(k) = (1..occ.len()).find(|&k| em.lazy.contains_key(&occ[..k])) else {
                continue;
            };
            let elem = occ[..k].to_vec();
            if em.lazy_held.contains_key(&elem) {
                continue;
            }
            let (init, ity) = self.lower_sugar(&em.lazy[&elem].0.clone(), None);
            let name = self.fresh_p();
            let name = self.bind_local(&name, None, ity);
            stmts.push(Stmt::Let {
                name: name.clone(),
                ty: None,
                ty_span: Span::default(),
                init,
                span: em.arms[arm].span,
            });
            em.lazy_held.insert(elem.clone(), name);
            held.push(elem);
        }
        for (b, occ) in binds {
            let held = (self.local(&b.name)).filter(|l| {
                em.occs[occ].local.as_ref() == Some(&l.core) || em.hoisted.contains(&l.core)
            });
            let ty = if let Some(l) = held.cloned() {
                self.insert_local(&b.name, Some(b.span), l.ty.clone(), l.core);
                l.ty
            } else {
                let value = self.materialize(occ, b.span, em);
                let (init, ty) = self.bound_value(arm, b, occ, em, value);
                let name = self.bind_local(&b.name, Some(b.span), ty.clone());
                stmts.push(Stmt::Let {
                    name,
                    ty: None,
                    ty_span: Span::default(),
                    init,
                    span: b.span,
                });
                ty
            };
            // Alternatives of one arm bind each name at one type.
            match em.binder_tys.get(&(arm, b.name.clone())).cloned() {
                Some(prev) if !self.infer.unify(&prev, &ty) => {
                    let msg = format!(
                        "`{}` is `{}` here and `{}` in another alternative",
                        b.name,
                        self.infer.resolve(&ty),
                        self.infer.resolve(&prev)
                    );
                    self.err(SRule::Type, b.span, msg);
                }
                Some(_) => {}
                None => {
                    em.binder_tys.insert((arm, b.name.clone()), ty);
                }
            }
        }
        let arms = em.arms;
        let a = &arms[arm];
        let (errors, env_mark) = (self.errors.len(), self.env.report.mark());
        let (body, bty) = self.lower_arm_body(&a.body, &em.arm_exp);
        if arm + 1 == arms.len() {
            self.else_leaves(em.form, &body, a.span);
        }
        if !em.lowered.insert(arm) {
            self.errors.truncate(errors);
            self.env.report.drop_errors_since(env_mark);
        }
        self.pop_scope();
        for elem in &held {
            em.lazy_held.remove(elem);
        }
        self.caps.join_into(&mut em.union_moved);
        if stmts.is_empty() {
            return (body, bty);
        }
        let block = self.mk_block(stmts, Some(Box::new(body)), a.span, a.span);
        self.typed(ExprKind::Block(block), a.span, bty)
    }

    /// What arm `arm`, binding `binds`, does with each struct declaring `drop` taken apart on its
    /// path (`MatchEmit::glue_apart`), since taking it apart runs no glue for it (core.md W-Move
    /// clause 3; surface.md §5 "Patterns"). An arm binding it or what holds it whole rebuilds it.
    /// One moving none of its parts drops it whole: it is rebuilt into a local of the arm, dropped,
    /// glue and all, where the arm ends. One moving a part binds each field that is not `copy`,
    /// or a part of it, by name, else `S-Match`: such a field may own something, which `_` would
    /// drop unseen while the struct's glue does not run. A `copy` field owns nothing.
    fn glue_kept(
        &mut self,
        arm: usize,
        binds: &[(ast::Ident, Occ)],
        stmts: &mut Vec<Stmt>,
        em: &mut MatchEmit<'_>,
    ) {
        let span = em.arms[arm].pattern.span();
        let mut whole: Vec<Occ> = Vec::new();
        for (occ, st) in em.glue_apart.clone() {
            if binds.iter().any(|(_, o)| occ.starts_with(o))
                || whole.iter().any(|w| occ.starts_with(w))
            {
                continue;
            }
            let moves = binds.iter().any(|(_, o)| {
                o.len() > occ.len()
                    && o.starts_with(&occ)
                    && em.lent(o).is_none()
                    && em.occs.get(o).is_some_and(|s| !self.ity_is_copy(&s.ty))
            });
            if !moves {
                whole.push(occ);
                continue;
            }
            let Some(sd) = self.env.decls.struct_decl(&st).cloned() else {
                continue;
            };
            for (i, f) in sd.fields.iter().enumerate() {
                let mut child = occ.clone();
                child.push(i as u32);
                let copy = em.occs.get(&child).is_some_and(|s| self.ity_is_copy(&s.ty));
                if copy
                    || binds.iter().any(|(_, o)| o.starts_with(&child))
                    || !em.glue_left.insert((arm, child))
                {
                    continue;
                }
                let shown = self.env.scope.declared_name(&st);
                let msg = format!(
                    "pattern `{shown} {{ … }}` takes `{shown}` apart, which runs no drop glue for \
                     it, and leaves its field `{0}` to `_`: bind each field that is not `copy` by \
                     name (`{0}: _{0}` drops it where the scope ends)",
                    f.name
                );
                self.err(SRule::Match, span, msg);
            }
        }
        for occ in whole {
            let (init, ty) = self.materialize(&occ, span, em);
            let name = self.fresh_p();
            let name = self.bind_local(&name, None, ty);
            stmts.push(Stmt::Let {
                name,
                ty: None,
                ty_span: Span::default(),
                init,
                span,
            });
        }
    }

    /// By value, `x @ p` binding the whole and a binder in `p` binding a non-`copy` part
    /// would move the part twice (`S-Match`), as Rust 2021 refuses. `binds` lists the binders
    /// of one occurrence in source order (`x @ y @ p`), so the first of them is the one named.
    fn moved_twice(&mut self, binds: &[(ast::Ident, Occ)], em: &MatchEmit<'_>) {
        for (outer, o) in binds {
            let inner = binds.iter().find(|(b, i)| {
                b.name != outer.name
                    && i.starts_with(o)
                    && em.lent(i).is_none()
                    && em.occs.get(i).is_some_and(|s| !self.ity_is_copy(&s.ty))
            });
            if let Some((inner, _)) = inner {
                let msg = format!(
                    "`{}` binds the whole value and `{}` a part of it, which would move that \
                     part twice: match on a borrow (`match &e`)",
                    outer.name, inner.name
                );
                self.err(SRule::Match, outer.span, msg);
                return;
            }
        }
    }

    /// Arm `arm` behind its guard: `{ let b = <view>; …; if guard { the arm } else { rest } }`,
    /// `rest` the rows after it, and in a chain `if <tests> { guard } else { false }` for the
    /// condition. The guard is a bare condition, so what it compares is a fact in
    /// the arm: by value, a `copy` binder is bound once, the guard's and the arm's own local;
    /// any other binder is in the guard a shared borrow of its part, so nothing moves until the
    /// arm is taken. By value, a non-`copy` whole value a binder reads after an earlier test
    /// took it apart is first rebuilt into a local the guard borrows, the arm moves and `rest`
    /// reads whole.
    pub(super) fn emit_guard(
        &mut self,
        arm: usize,
        binds: &[(ast::Ident, Occ)],
        tests: &[(Occ, Rc<Pat>)],
        rest: &pattern::Tree,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let arms = em.arms;
        let a = &arms[arm];
        let guard = a.guard.as_ref().expect("a guarded arm has a guard");
        let span = guard.span;
        self.push_scope();
        let mut outer = Vec::new();
        let mut restore: Vec<(Occ, Option<String>, Option<Rebuild>)> = Vec::new();
        for (b, occ) in binds {
            let st = &em.occs[occ];
            // Every struct field is `in_place`; a value an earlier binder of it rebuilt (`x @ y`)
            // has no `rebuilt` left.
            if em.lent(occ).is_some()
                || st.rebuilt.is_none()
                || st.in_place
                || self.ity_is_copy(&st.ty)
            {
                continue;
            }
            let parts_read = pattern::reads_below(rest, occ)
                || (binds.iter()).any(|(_, o)| o.len() > occ.len() && o.starts_with(occ));
            if parts_read {
                if em.parts_refused.insert(arm) {
                    let msg = format!(
                        "the guard reads `{}` whole, which an earlier arm's pattern took apart, \
                         and a later arm reads its parts: match on a borrow (`match &e`), or put \
                         this arm first",
                        b.name
                    );
                    self.err(SRule::Match, b.span, msg);
                }
                continue;
            }
            let (init, ty) = self.materialize(occ, b.span, em);
            let name = self.binder_core(&b.name);
            self.bind_local_as(&name, None, ty, name.clone());
            outer.push(Stmt::Let {
                name: name.clone(),
                ty: None,
                ty_span: Span::default(),
                init,
                span: b.span,
            });
            let st = em.occs.get_mut(occ).expect("a bound occurrence");
            restore.push((occ.clone(), st.local.replace(name), st.rebuilt.take()));
        }
        self.caps.restore(em.saved_moved.clone());
        // Each binder is bound before the `if`, so the guard is a bare condition whose facts
        // reach the arm: a hoisted `copy` binder is the guard's and the arm's, never `rest`'s.
        // A `&mut` slice's part is the guard's shared view, borrowed `&mut` in the arm alone.
        self.push_scope();
        let mut hoisted = Vec::new();
        let hoists = |me: &Self, occ: &Occ| {
            em.lent(occ).is_none() && !em.under_lazy(occ) && me.ity_is_copy(&em.occs[occ].ty)
        };
        for (b, occ) in binds {
            if !hoists(self, occ) {
                continue;
            }
            let value = self.materialize(occ, b.span, em);
            let (init, ty) = self.bound_value(arm, b, occ, em, value);
            let core = self.binder_core(&b.name);
            self.bind_local_as(&b.name, Some(b.span), ty, core.clone());
            outer.push(Stmt::Let {
                name: core.clone(),
                ty: None,
                ty_span: Span::default(),
                init,
                span: b.span,
            });
            hoisted.push(core);
        }
        // The guard's own views: shared borrows of the parts the arm moves. One of a `&mut`
        // slice's part the guard does not read is left out: it would borrow the slice while an
        // element the class holds `&mut` is live (`[Some(x), r @ ..] if *x > 0`).
        self.push_scope();
        let mut lazy_views = Vec::new();
        for (b, occ) in binds {
            if hoists(self, occ) {
                continue;
            }
            // A binder under `&p` is a `copy` value read through its borrows, the guard's too.
            let view = self.guard_view(occ, b.span, em);
            let (init, ty) = self.bound_value(arm, b, occ, em, view);
            let core = self.binder_core(&b.name);
            self.bind_local_as(&b.name, Some(b.span), ty, core.clone());
            let stmt = Stmt::Let {
                name: core,
                ty: None,
                ty_span: Span::default(),
                init,
                span: b.span,
            };
            match em.under_lazy(occ) {
                true => lazy_views.push(stmt),
                false => outer.push(stmt),
            }
        }
        let (errors, env_mark) = (self.errors.len(), self.env.report.mark());
        // Scoped: a temporary the guard borrows (`iv.iter().any(…)`, a `&mut self` method on a
        // call's result) is bound in a block of the condition; a guard with none stays bare.
        let (mut cond, gty) = self.lower_scoped(guard, Some(&ITy::Bool));
        self.infer.unify(&ITy::Bool, &gty);
        outer.extend(lazy_views.into_iter().filter(|s| match s {
            Stmt::Let { name, .. } => reads_var(crate::syntax::Child::Expr(&cond), name),
            _ => true,
        }));
        if !tests.is_empty() {
            let tested = self.emit_tests(tests, span, em);
            cond = self.emit_and(tested, cond, span);
        }
        if !em.guards_lowered.insert(arm) {
            self.errors.truncate(errors);
            self.env.report.drop_errors_since(env_mark);
        }
        self.pop_scope();
        // What the guard moved stays moved on both branches.
        let saved = std::mem::replace(&mut em.saved_moved, self.caps.moved());
        em.hoisted.extend(hoisted.iter().cloned());
        let (then, tty) = self.emit_leaf(arm, binds, em);
        for core in &hoisted {
            em.hoisted.remove(core);
        }
        self.pop_scope();
        em.after_guard = true;
        let (els, ety) = self.emit_tree(rest, em);
        em.saved_moved = saved;
        for (occ, local, rebuilt) in restore.into_iter().rev() {
            let st = em.occs.get_mut(&occ).expect("a bound occurrence");
            (st.local, st.rebuilt) = (local, rebuilt);
        }
        self.pop_scope();
        let mut joined = None;
        self.join_arm(&mut joined, tty);
        self.join_arm(&mut joined, ety);
        let ty = joined.unwrap_or(ITy::Never);
        let then_b = self.mk_block(Vec::new(), Some(Box::new(then)), a.span, a.span);
        let else_b = self.mk_block(Vec::new(), Some(Box::new(els)), span, span);
        let e = self.mk(
            ExprKind::If(Box::new(cond), then_b, else_b),
            span,
            ty.clone(),
        );
        if outer.is_empty() {
            return (e, ty);
        }
        let block = self.mk_block(outer, Some(Box::new(e)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }

    /// What binder `b` of arm `arm`, at `occ`, is bound to, given `value`, what the arm reads
    /// there (`materialize`, a guard's `guard_view`): under no `&p`, `value`; under one, the
    /// position's value itself, which must be `copy` (`S-Match` otherwise, naming the borrow to
    /// bind instead), read through one borrow for each `&` standing at the position (`&x`,
    /// `&&x`; one around a variant above it, `&Some(x)`, is the borrow that variant is tested
    /// through) (surface.md §5); `S-Type` where one is no borrow.
    fn bound_value(
        &mut self,
        arm: usize,
        b: &ast::Ident,
        occ: &Occ,
        em: &MatchEmit<'_>,
        (init, ty): (Expr, ITy),
    ) -> (Expr, ITy) {
        let (refs, own) = ref_spans(&em.arms[arm].pattern, b.span);
        if refs.is_empty() {
            return (init, ty);
        }
        // A borrow of the position the compiler holds (a part tested through a borrow, a
        // slice's element, a guard's view) is read through first.
        let mut ty = self.infer.resolve(&ty);
        let at = em.occs.get(occ).map(|s| self.infer.resolve(&s.ty));
        let held = matches!((&ty, &at), (ITy::Borrow(_, t, _), Some(a))
            if ITy::same_up_to_regions(std::slice::from_ref(&**t), std::slice::from_ref(a)));
        let reads = own + usize::from(held);
        // Only a read for a `&` at the position fails: the innermost names it.
        let amp = refs[refs.len() - 1];
        for _ in 0..reads {
            ty = match ty {
                ITy::Borrow(_, inner, _) => self.infer.resolve(&inner),
                ITy::Error => return self.error_node(b.span),
                ITy::Var(_) => {
                    let msg = "the pattern `&…` matches a borrow, and the type matched here is \
                               not known: annotate it";
                    self.err(SRule::Type, amp, msg);
                    return self.error_node(b.span);
                }
                t => {
                    self.err(SRule::Type, amp, pattern::not_a_borrow(&t));
                    return self.error_node(b.span);
                }
            };
        }
        if !self.ity_is_copy(&ty) {
            if ty == ITy::Error {
                return self.error_node(b.span);
            }
            let msg = format!(
                "`{}` under `&…` copies a `{t}` out of the borrow, and `{t}` is not `copy`: drop \
                 the `&` to bind the borrow itself",
                b.name,
                t = ty.user_shown()
            );
            self.err(SRule::Match, b.span, msg);
            return self.error_node(b.span);
        }
        let mut stmts = Vec::new();
        let init = self.deref_n(init, reads, &mut stmts);
        if stmts.is_empty() {
            return (init, ty);
        }
        let block = self.mk_block(stmts, Some(Box::new(init)), b.span, b.span);
        self.typed(ExprKind::Block(block), b.span, ty)
    }

    /// What a guard sees for the binder of `occ`, one that is not a by-value `copy` one (those
    /// `emit_guard` binds once, before the guard): a shared borrow of its part (of the
    /// scrutinee's, in a borrowing `match`; of a `&mut` slice's part, its shared reading).
    fn guard_view(&mut self, occ: &Occ, span: Span, em: &MatchEmit<'_>) -> (Expr, ITy) {
        if let Some((_, shared)) = em.lazy.get(occ) {
            return self.lower_sugar(&shared.clone(), None);
        }
        let st = &em.occs[occ];
        let ty = st.ty.clone();
        let shared = |me: &mut Self, place: Expr, ty: ITy| {
            let t = ITy::Borrow(Mutability::Shared, Box::new(ty), None);
            me.typed(
                ExprKind::Borrow(Mutability::Shared, Box::new(place)),
                span,
                t,
            )
        };
        match em.lent(occ) {
            None if st.field.is_some() || st.local.is_some() => {
                let place = self.occ_value(occ, span, em);
                shared(self, place, ty)
            }
            None => self.materialize(occ, span, em),
            Some(Mutability::Shared) => self.materialize(occ, span, em),
            Some(Mutability::Mut) => {
                // A part reached by a field is `&mut place`: the guard sees `&place`, as
                // `&*&mut place` borrows no place.
                let (b, _) = self.materialize(occ, span, em);
                let place = match b.kind {
                    ExprKind::Borrow(Mutability::Mut, place) => *place,
                    _ => {
                        self.typed(ExprKind::Deref(Box::new(b), Vec::new()), span, ty.clone())
                            .0
                    }
                };
                shared(self, place, ty)
            }
        }
    }
}

/// The `&p` patterns of `p` around the binder, literal or range at `at`, outermost first, and
/// how many of the innermost stand at its own position (`&x`, `&&x`) rather than around a
/// pattern that takes it apart above it (`&Some(x)`) (surface.md §5); none for one under none.
pub(super) fn ref_spans(p: &ast::Pattern, at: Span) -> (Vec<Span>, usize) {
    // Below a part's pattern, the `&`s above stand at another position.
    fn part<'a>(
        mut qs: impl Iterator<Item = &'a ast::Pattern>,
        at: Span,
        refs: &mut Vec<Span>,
        own: &mut usize,
    ) -> bool {
        let saved = std::mem::take(own);
        let found = qs.any(|q| walk(q, at, refs, own));
        if !found {
            *own = saved;
        }
        found
    }
    fn walk(p: &ast::Pattern, at: Span, refs: &mut Vec<Span>, own: &mut usize) -> bool {
        match p {
            // A rest's binder is a view, bound as one under `&` too.
            ast::Pattern::Binder(id) => id.span == at,
            ast::Pattern::At(id, q, _) => id.span == at || walk(q, at, refs, own),
            ast::Pattern::Ref(q, span) => {
                refs.push(*span);
                *own += 1;
                let found = walk(q, at, refs, own);
                if !found {
                    refs.pop();
                    *own -= 1;
                }
                found
            }
            // A constant's name is written as a variant of no arguments is.
            ast::Pattern::Variant {
                args: None, span, ..
            } => *span == at,
            ast::Pattern::Variant { args, .. } => part(args.iter().flatten(), at, refs, own),
            ast::Pattern::Struct { fields, .. } => {
                part(fields.iter().map(|(_, q)| q), at, refs, own)
            }
            ast::Pattern::Tuple(qs, _) | ast::Pattern::Array(qs, _) => {
                part(qs.iter(), at, refs, own)
            }
            ast::Pattern::Or(qs, _) => qs.iter().any(|q| walk(q, at, refs, own)),
            q => q.span() == at,
        }
    }
    let (mut refs, mut own) = (Vec::new(), 0);
    walk(p, at, &mut refs, &mut own);
    (refs, own)
}

/// Whether `c` reads local `x` (a Core W `Var` of it), at any depth.
fn reads_var(c: crate::syntax::Child<'_>, x: &str) -> bool {
    if let crate::syntax::Child::Expr(e) = c
        && matches!(&e.kind, ExprKind::Var(v) if v == x)
    {
        return true;
    }
    c.try_children(&mut |c| match reads_var(c, x) {
        true => std::ops::ControlFlow::Break(()),
        false => std::ops::ControlFlow::Continue(()),
    })
    .is_break()
}
