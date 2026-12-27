//! Static initialisation (R-Init, design §5.7): `let x: T = uninit` locals and `&out`
//! parameters' referents are initialised whole or field by field, tracked per path in
//! `Flow::uninit`, never by a runtime flag.

use super::*;

impl Checker<'_> {
    /// What an assignment to `place` writes of uninitialised storage, if any: computed where the
    /// assignment starts, applied by `init_write` once it has stored.
    pub(super) fn init_target(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<InitTarget> {
        let target = ctx.uninit_target(flow, place)?;
        let write = ctx.init_write_kind(place, target);
        Some(InitTarget { target, write })
    }

    /// R-Init: a read of `place` (a field, a dereference, a borrow) needs it initialised, and one
    /// naming an `&out` parameter `p` itself (`&mut p`), which reaches `*p`, needs `*p` so.
    pub(super) fn init_read(&mut self, ctx: &Ctx, flow: &Flow, place: &Expr, span: Span) {
        if ctx.uninit_target(flow, place).is_some() {
            let msg = format!(
                "`{}` is read before it is initialised",
                crate::print::expr(place)
            );
            self.err(Rule::Init, span, msg);
        }
    }

    /// What storage `id` holds on `flow` that must be destroyed (W-ExplicitDrop clause 1),
    /// which overwriting it or giving it up unrun loses: partly initialised, a field already
    /// set that must be; initialised, its value if it must be.
    pub(super) fn holds_owed(&self, ctx: &Ctx, flow: &Flow, id: usize) -> Option<Held> {
        let ty = storage_ty(&ctx.locals[id]);
        match flow.uninit.get(&id) {
            Some(set) => {
                let Ty::Named(n, _, args) = ty else {
                    return None;
                };
                (set.iter().filter_map(|f| self.idx.field_ty(n, args, f)))
                    .any(|t| self.must_destroy(&t))
                    .then_some(Held::Part)
            }
            None => {
                let l = &ctx.locals[id];
                let owed = || match l.kind {
                    LocalKind::Referent => self.must_destroy(ty),
                    _ => self.local_must_destroy(l),
                };
                (flow.get(id) && owed()).then_some(Held::Whole)
            }
        }
    }

    /// Whether storage `id` may hold on `flow` an owner that dropping it releases (R-Owner
    /// clause 10): a field already set of storage partly initialised, or its value where some
    /// path into here still owns one. The one question of what a place still holds: a scope's
    /// end, an exit, an abort, an overwrite and a migration point ask it alike.
    pub(super) fn may_release(&self, ctx: &Ctx, flow: &Flow, id: usize) -> bool {
        let l = &ctx.locals[id];
        let part = flow.uninit.get(&id).is_some_and(|set| {
            let Ty::Named(n, _, args) = storage_ty(l) else {
                return false;
            };
            (set.iter().filter_map(|f| self.idx.field_ty(n, args, f))).any(|t| self.releases(&t))
        });
        part || flow.may_own(id)
            && match l.kind {
                LocalKind::Referent => self.releases(storage_ty(l)),
                _ => self.local_releases(l),
            }
    }

    /// R-Init where `id`'s scope ends on `flow`, at a block end, a structured exit or an abort
    /// that unwinds it after the guards it crossed ran: its storage leaves the path's
    /// uninitialised storage, and what it holds there that must be destroyed (`holds_owed`);
    /// partly initialised (`Held::Part`), no glue can destroy it whole.
    pub(super) fn init_scope_end(&self, ctx: &Ctx, flow: &mut Flow, id: usize) -> Option<Held> {
        let held = self.holds_owed(ctx, flow, id);
        flow.uninit.remove(&id);
        held
    }

    /// R-Init where an abort leaves the function, on the state it leaves with: the caller takes
    /// each `&out` parameter's referent as unset, so it may hold no value that needs
    /// destruction and no owner to release, whole or in part. The abort is taken for `why`.
    pub(super) fn init_out_abort(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (span, what): (Span, &str),
        why: &Fact,
    ) {
        for (&p, &r) in &ctx.nodes.out_refs {
            let owed = self.holds_owed(ctx, flow, r);
            if owed.is_some() || self.may_release(ctx, flow, r) {
                let how = match flow.uninit.contains_key(&r) {
                    true => "partly initialised",
                    false => "initialised",
                };
                let held = match owed {
                    Some(_) => "a value that needs destruction",
                    None => "a region owner",
                };
                let msg = format!(
                    "{what} may abort while `*{}` is {how}, holding {held}: the caller takes it as unset",
                    ctx.locals[p].label()
                );
                self.err_blamed(Rule::Init, span, msg, Vec::new(), vec![why.clone()]);
            }
        }
    }

    /// R-Init at an assignment to `place`: initialises what it names of uninitialised storage
    /// (the whole of it, or one field of it; a deeper path is rejected).
    pub(super) fn init_write(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        place: &Expr,
        init: Option<InitTarget>,
        span: Span,
    ) {
        let Some(InitTarget { target, write }) = init else {
            return;
        };
        // The closure may run any number of times, or never, before the enclosing code's writes.
        if ctx.uninit_captures.contains(&target) {
            let msg = format!(
                "`{}` initialises storage the closure captures; initialise it outside the closure",
                crate::print::expr(place)
            );
            self.err(Rule::Init, span, msg);
            return;
        }
        let field = match write {
            InitWrite::Reflected => {
                let msg = format!(
                    "`{}` initialises one field per iteration of uninitialised storage: build the value as a reflected literal `T {{ [f]: … }}`",
                    crate::print::expr(place)
                );
                self.err(Rule::Init, span, msg);
                return;
            }
            InitWrite::Whole => {
                if self.holds_owed(ctx, flow, target) == Some(Held::Part) {
                    let msg = format!(
                        "`{}` replaces partly initialised storage whose fields need destruction",
                        crate::print::expr(place)
                    );
                    self.err(Rule::Init, span, msg);
                }
                flow.uninit.remove(&target);
                flow.set(target, true);
                return;
            }
            InitWrite::Field(f) => f,
            InitWrite::Inside => {
                let msg = format!(
                    "`{}` writes inside a field of uninitialised storage: initialise the field whole first",
                    crate::print::expr(place)
                );
                self.err(Rule::Init, span, msg);
                return;
            }
            InitWrite::Repoints => {
                let msg = format!(
                    "`{0}` is pointed elsewhere before `*{0}` is initialised: the caller's storage would stay unset",
                    crate::print::expr(place)
                );
                self.err(Rule::Init, span, msg);
                return;
            }
            InitWrite::ThroughUninit => {
                let msg = format!(
                    "`{}` writes through `{}`, which is not initialised",
                    crate::print::expr(place),
                    ctx.locals[target].label()
                );
                self.err(Rule::Init, span, msg);
                return;
            }
        };
        let Ty::Named(n, _, _) = strip_borrows(ctx.locals[target].ty()) else {
            return;
        };
        let Some(s) = self.idx.struct_decl(n) else {
            return;
        };
        let set = flow.uninit.entry(target).or_default();
        set.insert(field);
        if s.fields.iter().all(|f| set.contains(&f.name)) {
            flow.uninit.remove(&target);
            flow.set(target, true);
            if let ExprKind::Field(base, _) = &place.kind {
                self.check_invariant_complete(ctx, flow, base, span);
            }
        }
    }

    /// R-Init where the body returns: every `&out` parameter's referent is initialised.
    pub(super) fn init_out_exit(&mut self, ctx: &Ctx, flow: &Flow, f: &Callee, at: Span) {
        if flow.dead {
            return;
        }
        for (&p, r) in &ctx.nodes.out_refs {
            if flow.uninit.contains_key(r) {
                let msg = format!(
                    "`&out` parameter `{}` of `{}` is not initialised on every path to its return",
                    ctx.locals[p].label(),
                    f.name
                );
                self.err(Rule::Init, at, msg);
            }
        }
    }

    /// The `&mut x` arguments a call passes for `&out` parameters: the call initialises `x`.
    /// Anything else there is W-Type.
    pub(super) fn out_args(
        &mut self,
        ctx: &Ctx,
        f: &Callee,
        args: &[Expr],
    ) -> Vec<(ExprId, usize)> {
        let mut out = Vec::new();
        for (p, a) in f.params.iter().zip(args).filter(|(p, _)| p.out) {
            let local = match &a.kind {
                ExprKind::Borrow(Mutability::Mut, place) => ctx.var_local(place),
                _ => None,
            };
            match local {
                Some(id) => out.push((a.id, id)),
                None => {
                    let msg = format!(
                        "`{}` is an `&out` parameter: pass `&mut x` for a local `x`",
                        p.name
                    );
                    self.err(Rule::Type, a.span, msg);
                }
            }
        }
        out
    }

    /// After a call, each local its `&out` arguments name is initialised. One that already
    /// held a value needing destruction, whole or in a field already set, would be overwritten
    /// without it (W-ExplicitDrop); one holding an owner would be released by the callee's
    /// first write, which the callee, taking it as unset, does not judge.
    pub(super) fn init_by_call(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        locals: &[(ExprId, usize)],
        span: Span,
    ) {
        for &(_, id) in locals {
            // As an assignment in the closure is (`init_write`).
            if ctx.uninit_captures.contains(&id) {
                let msg = format!(
                    "the `&out` argument initialises `{}`, storage the closure captures; initialise it outside the closure",
                    ctx.locals[id].label()
                );
                self.err(Rule::Init, span, msg);
                continue;
            }
            if ctx.locals[id].captured && !self.use_local(ctx, flow, id, false, span) {
                continue;
            }
            let owed = match self.holds_owed(ctx, flow, id) {
                Some(_) => Some("whose value needs destruction"),
                None => (self.may_release(ctx, flow, id))
                    .then_some("which holds a region owner: pass a new `uninit` local"),
            };
            flow.uninit.remove(&id);
            if let Some(owed) = owed {
                let msg = format!(
                    "the `&out` argument overwrites `{}`, {owed}",
                    ctx.locals[id].label()
                );
                self.err(Rule::ExplicitDrop, span, msg);
            }
            flow.set(id, true);
        }
    }
}

/// Uninitialised storage an assignment writes, and what of it.
pub(super) struct InitTarget {
    target: usize,
    write: InitWrite,
}

impl InitTarget {
    /// The storage written.
    pub(super) fn target(&self) -> usize {
        self.target
    }
    /// Whether R-Init refuses the write wherever it stands (`init_write`): it reaches past what
    /// is initialised, so there is no old value to speak of.
    pub(super) fn refused(&self) -> bool {
        matches!(
            self.write,
            InitWrite::Inside | InitWrite::ThroughUninit | InitWrite::Repoints
        )
    }
    /// Whether the assignment initialises the storage, so it overwrites nothing: storage none of
    /// whose fields is set, or a field not yet set.
    pub(super) fn initialises(&self, flow: &Flow) -> bool {
        match &self.write {
            InitWrite::Whole => true,
            InitWrite::Field(f) => !flow.uninit[&self.target].contains(f),
            InitWrite::Inside | InitWrite::ThroughUninit | InitWrite::Repoints => false,
            InitWrite::Reflected => true,
        }
    }
}

/// What an assignment writes of uninitialised storage.
enum InitWrite {
    /// The storage itself: `x = v`, `*p = v`.
    Whole,
    /// One field of the struct it holds: `x.f = v`, `p.f = v`.
    Field(String),
    /// A path inside a field (`x.f.g = v`).
    Inside,
    /// A path through an uninitialised borrow (`*x = v`, `x.f = v` for `x: &mut S`).
    ThroughUninit,
    /// The `&out` parameter that points to it (`p = q`): the storage stays as it is.
    Repoints,
    /// A field loop's field `x.[f]`: no initialisation (R-Init clause 3).
    Reflected,
}

/// What of its storage a local holds that must be destroyed (`Checker::holds_owed`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Held {
    /// Its value, initialised whole.
    Whole,
    /// A field set in storage still partly initialised.
    Part,
}

/// The type of the storage local `l` stands for: an `&out` parameter's referent is the
/// pointee.
pub(super) fn storage_ty(l: &LocalInfo) -> &Ty {
    match l.kind {
        LocalKind::Referent => strip_borrows(l.ty()),
        _ => l.ty(),
    }
}

impl Ctx {
    /// What an assignment to `place` writes of uninitialised storage `target`.
    fn init_write_kind(&self, place: &Expr, target: usize) -> InitWrite {
        let local = |e: &Expr| self.var_local(e);
        let deref_local = |e: &Expr| match &e.kind {
            ExprKind::Deref(b, _) => local(b),
            _ => None,
        };
        // Only a struct held in the local itself has fields to set; any other type reaches its
        // fields through a pointer no write has set.
        let holds_struct = |id: usize| matches!(self.locals[id].ty(), Ty::Named(..));
        // The borrow whose referent `target` is (an `&out` parameter), named at `e` or `*e`.
        let through_out = |e: &Expr| {
            (local(e).or_else(|| deref_local(e)))
                .is_some_and(|id| id != target && matches!(self.locals[id].ty(), Ty::Borrow(..)))
        };
        match &place.kind {
            // A field loop's `o.[f] = …` sets a different field each iteration, so no point
            // of the loop has `o` initialised as it found it: R-Init (clause 3).
            ExprKind::ReflectField(b, _) if local(b) == Some(target) || through_out(b) => {
                InitWrite::Reflected
            }
            _ if local(place) == Some(target) => InitWrite::Whole,
            ExprKind::Var(_) => InitWrite::Repoints,
            ExprKind::Field(b, f) if local(b) == Some(target) && holds_struct(target) => {
                InitWrite::Field(f.clone())
            }
            ExprKind::Field(b, f) if through_out(b) => InitWrite::Field(f.clone()),
            _ if deref_local(place).is_some_and(|id| id != target) => InitWrite::Whole,
            _ if self.place_root_local(place) == Some(target) && !holds_struct(target) => {
                InitWrite::ThroughUninit
            }
            _ => InitWrite::Inside,
        }
    }
}

impl Ctx {
    /// The storage a place reads or writes when it is uninitialised: a `let … = uninit` local
    /// it is rooted at, or the referent of an `&out` parameter it is or reads through.
    fn uninit_target(&self, flow: &Flow, place: &Expr) -> Option<usize> {
        let root = self.place_root_local(place)?;
        if flow.uninit.contains_key(&root) {
            return Some(root);
        }
        self.unset_out(flow, root)
    }

    /// The referent of `&out` parameter `id` while it is uninitialised: whatever names the
    /// parameter then (its value, a borrow of it, a store into it) could read that storage or
    /// lose it (R-Init clause 2).
    pub(super) fn unset_out(&self, flow: &Flow, id: usize) -> Option<usize> {
        (self.nodes.out_refs.get(&id).copied()).filter(|r| flow.uninit.contains_key(r))
    }

    /// At entry, each `&out` parameter's referent is uninitialised storage the body must
    /// initialise.
    pub(super) fn init_out_params(&mut self, flow: &mut Flow, f: &Callee) {
        for p in f.params.iter().filter(|p| p.out) {
            let Some(&Binding::Local(id)) = self.lookup(&p.name) else {
                continue;
            };
            for &r in flow.origins(id).clone().iter() {
                flow.set(r, false);
                flow.uninit.insert(r, BTreeSet::new());
                self.nodes.out_refs.insert(id, r);
            }
        }
    }
}
