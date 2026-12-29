//! A lowered body's finalization: settled types written into the Core W nodes, deferred
//! arithmetic and `new` allocators chosen once inference has settled (surface.md §8).

use super::BodyLowerer;
use crate::surface::lower::closure::Closure;
use crate::surface::lower::infer::InferTable;
use crate::surface::lower::ity::ITy;
use crate::syntax::{
    Block, ChildMut, Expr, ExprKind, FloatTy, Guard, Param, Span, Stmt, Ty, TypeParam,
    needs_homed_let_annotation,
};

impl BodyLowerer<'_> {
    /// Settles a lowered block (a body, a clause, a `finally`): integer literals default, unsolved
    /// variables are reported, and its Core W nodes take what inference settled. A body with an
    /// error already reported leaves variables unsolved through it, which are not reported again
    /// (the error is the cause; rustc's rule too).
    pub(super) fn finish_block(&mut self, block: &mut Block) {
        self.infer.default_literals();
        let mut unsolved = Vec::new();
        self.infer.check_unsolved(&mut unsolved);
        if !self.failed() {
            self.errors.extend(unsolved);
        }
        self.finalize_block_ast(block);
        self.judge_maps(block);
    }

    /// Whether this body, or the environment since it started, reported an error: its program
    /// does not elaborate.
    pub(super) fn failed(&self) -> bool {
        !self.errors.is_empty() || !self.env.report.clean_since(self.env_mark)
    }

    /// The type of each expression of the body, by `ExprId::local`, once every block is
    /// finished; a failed body's unsolved variables `Error`, as editors read them
    /// (`surface::PartialTypes`).
    pub(super) fn expr_types(&self) -> Vec<Ty> {
        let (tys, infer) = (self.expr_itys.iter(), &self.infer);
        match self.failed() {
            true => tys.map(|t| infer.zonk_partial(t)).collect(),
            false => tys.map(|t| infer.zonk_lossy(t)).collect(),
        }
    }

    pub(super) fn finalize_block_ast(&mut self, b: &mut Block) {
        for s in &mut b.stmts {
            match s {
                Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    init,
                    span,
                } => {
                    let before = self.fin_lets.len();
                    self.finalize_expr_ast(init);
                    if ty.is_none()
                        && let Ok(fin_ty) = self.infer.zonk(self.ity(init.id))
                    {
                        let mut regions = Vec::new();
                        fin_ty.regions(&mut regions);
                        // An owner bound inside the initializer is out of scope at this `let`.
                        let inner_owner =
                            regions.iter().any(|r| self.fin_lets[before..].contains(r));
                        let literal_fixed =
                            self.literal_lets.contains(span) && matches!(fin_ty, Ty::Fixed(_));
                        let held = self.held_lets.contains(name);
                        if (needs_homed_let_annotation(&fin_ty) || literal_fixed || held)
                            && !inner_owner
                        {
                            *ty = Some(fin_ty);
                            *ty_span = *span;
                        }
                    }
                    self.fin_lets.push(name.clone());
                }
                Stmt::Expr(e) => self.finalize_expr_ast(e),
            }
        }
        if let Some(t) = &mut b.tail {
            self.finalize_expr_ast(t);
        }
    }

    /// `S-Name` at `span` when a `reflect`-bounded parameter of `tparams` takes, in `targs`, a
    /// struct whose private fields `span`'s module may not name (surface.md §11).
    fn check_reflect_targs(&mut self, tparams: &[TypeParam], targs: &[(Ty, Span)], span: Span) {
        if tparams.iter().all(|tp| tp.bound.reflect.is_none())
            || TypeParam::types(tparams).count() != targs.len()
        {
            return;
        }
        let targs: Vec<Ty> = targs.iter().map(|(t, _)| t.clone()).collect();
        self.env.check_reflect_vis(tparams, &targs, span);
    }

    /// The same for the canonical impl of trait `effect` at `targs` (its `Self` first), when it
    /// is generic: its type parameters at the instance.
    fn check_canon_reflect(&mut self, effect: &str, targs: &[(Ty, Span)], span: Span) {
        let Some((target, _)) = targs.first() else {
            return;
        };
        let Some(impls) = self.env.decls.impls_of(effect).cloned() else {
            return;
        };
        for info in impls.iter() {
            if info.tparams.iter().all(|tp| tp.bound.reflect.is_none()) {
                continue;
            }
            let mut sub = Vec::new();
            if !crate::check::match_pattern(&info.target_ty, target, &info.tparams, &mut sub) {
                continue;
            }
            let at: Vec<Ty> = TypeParam::types(&info.tparams)
                .map(|p| {
                    (sub.iter().find(|(n, _)| *n == p.name)).map_or(Ty::Error, |(_, t)| t.clone())
                })
                .collect();
            self.env.check_reflect_vis(&info.tparams, &at, span);
        }
    }

    fn finalize_expr_ast(&mut self, e: &mut Expr) {
        let id = e.id;
        let span = e.span;
        if let Some(d) = self.per.deferred.remove(&id) {
            self.settle_deferred(e, d);
        }
        if let Some(op) = self.per.deferred_bits.remove(&id)
            && self.infer.resolve(self.ity(id)) == ITy::Bool
            && let ExprKind::Call { args, .. } = std::mem::replace(&mut e.kind, ExprKind::Unit)
        {
            let [l, r] = <[Expr; 2]>::try_from(args).expect("two operands");
            e.kind = self.bool_bits(op, l, r, span);
        }
        // An unsuffixed literal that settled to a fixed width carries it: Core W types a bare
        // `Int` literal from its context, which a comparison's left operand or a built-in's
        // argument (`bit_xor(14695981039346656037, seed)`) does not have. A literal past `Int`'s
        // range is held as `IntLit` with no suffix, and carries it the same way.
        let unsuffixed = match e.kind {
            ExprKind::Int(v) => Some(v as u64),
            ExprKind::IntLit(n, None) => Some(n),
            _ => None,
        };
        if let Some(v) = unsuffixed
            && let ITy::Fixed(it) = self.infer.resolve(self.ity(id))
        {
            e.kind = ExprKind::IntLit(v, Some(it));
        }
        if let ExprKind::FloatLit(_, suffix @ None) = &mut e.kind
            && let ITy::Float(ft @ FloatTy::F32) = self.infer.resolve(self.ity(id))
        {
            *suffix = Some(ft);
        }
        let zonk_targs = |infer: &InferTable, src: &[(ITy, Span)]| -> Vec<(Ty, Span)> {
            src.iter()
                .map(|(t, sp)| (infer.zonk_lossy(t), *sp))
                .collect()
        };
        match &mut e.kind {
            ExprKind::StructLit(_, targs, _) => {
                if let Some(src) = self.per.targs_itys.get(&id) {
                    *targs = zonk_targs(&self.infer, src);
                }
            }
            ExprKind::With { handler, targs, .. } => {
                if let Some(src) = self.per.targs_itys.get(&id) {
                    *targs = zonk_targs(&self.infer, src);
                }
                if let Some(h) = self.env.decls.handler(handler.as_str()).cloned() {
                    self.check_reflect_targs(&h.tparams, targs, span);
                }
            }
            ExprKind::WithCanon { effect, targs, .. } => {
                if let Some(src) = self.per.targs_itys.get(&id) {
                    *targs = zonk_targs(&self.infer, src);
                }
                self.check_canon_reflect(effect, targs, span);
            }
            ExprKind::Dyn { cap, .. } => {
                if let Some(p) = self.per.pending_allocs.remove(&id) {
                    *cap = self.settle_alloc(p, span);
                }
            }
            ExprKind::New { cap, targs, .. } => {
                if let Some(p) = self.per.pending_allocs.remove(&id) {
                    *cap = self.settle_alloc(p, span);
                }
                if let Some(src) = self.per.targs_itys.get(&id) {
                    *targs = zonk_targs(&self.infer, src);
                }
            }
            ExprKind::Call { callee, targs, .. } => {
                if let Some(src) = self.per.targs_itys.get(&id) {
                    *targs = if self.per.optional_targs.contains(&id) {
                        (src.iter())
                            .filter_map(|(t, sp)| {
                                let z = self.infer.zonk(t).ok()?;
                                (z != Ty::Error).then_some((z, *sp))
                            })
                            .collect()
                    } else {
                        zonk_targs(&self.infer, src)
                    };
                }
                if let Some(f) = self.env.decls.fn_sig(callee.as_str()).cloned() {
                    self.check_reflect_targs(&f.tparams, targs, span);
                }
            }
            ExprKind::Closure {
                caps,
                params,
                ret,
                body,
                moves,
                ..
            } => {
                if let Some((icaps, ipts, iret)) = self.per.closure_itys.get(&id) {
                    for (c, ic) in caps.iter_mut().zip(icaps) {
                        c.effect_args = zonk_targs(&self.infer, &ic.effect_args);
                    }
                    for (p, ipt) in params.iter_mut().zip(ipts) {
                        p.ty = self.infer.zonk_lossy(ipt);
                    }
                    *ret = self.infer.zonk_lossy(iret);
                }
                // The body before the `move(…)` guards.
                self.finalize_block_ast(body);
                for m in moves.iter_mut() {
                    if let Some(Guard::Block(b)) = &mut m.guard {
                        self.finalize_block_ast(b);
                    }
                }
                return;
            }
            ExprKind::Discard(_) => {
                if let Some((t, name)) = self.per.discards.remove(&id) {
                    let t = self.infer.zonk_lossy(&t);
                    self.check_discard_scope(&t, &name, span);
                }
            }
            ExprKind::Hole(_, ty) => {
                *ty = (self.infer.zonk(self.ity(id)).ok())
                    .filter(|t| !matches!(t, Ty::Never | Ty::Error))
                    .map(|t| (t, span));
                // Untyped, it is Core W's `{error}`, not an opaque answer type implicit drops
                // would destroy wherever the value goes.
                if ty.is_none() {
                    let t = std::mem::replace(self.ity_mut(id), ITy::Error);
                    self.infer.solve_as_error(&t);
                }
            }
            _ => {}
        }
        ChildMut::Expr(e).children(|c| match c {
            ChildMut::Expr(x) => self.finalize_expr_ast(x),
            ChildMut::Block(b) => self.finalize_block_ast(b),
        });
    }

    /// The closure-trait literals this body holds, each body settled: what `closure::emit`
    /// turns into items once the enclosing body is finished.
    pub(super) fn take_fn_closures(&mut self) -> Vec<Closure> {
        let pending = std::mem::take(&mut self.fn_closures);
        let mut out = Vec::new();
        for mut p in pending {
            let errors = self.errors.len();
            self.finalize_block_ast(&mut p.body);
            self.note_closure_errors(errors);
            let (captures, home) = self.settle_captures(&p.captures, p.home.as_ref());
            if let Some(freed) = self.region_freed(&p) {
                p.outside.served = Some(freed);
            }
            let params = (p.params.into_iter())
                .map(|(param, t)| Param {
                    ty: self.infer.zonk_lossy(&t),
                    ..param
                })
                .collect();
            out.push(Closure {
                name: p.name,
                home,
                shows: p.shows.map(|r| self.infer.finalize_reg(&r)),
                outside: p.outside,
                trait_core: p.trait_core,
                tparams: p.tparams,
                captures,
                params,
                args: p.args.iter().map(|t| self.infer.zonk_lossy(t)).collect(),
                body: p.body,
                span: p.span,
                caps: p.caps,
            });
        }
        out
    }
}
