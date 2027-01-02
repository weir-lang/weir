//! Capability arguments a construct needs (surface.md §7): `Panic`, `Alloc` and root
//! capabilities in scope, a callee's capability parameters, canonical trait impls, and the
//! `S-Cap` fix naming the row atom that supplies a missing one.

use super::BodyLowerer;
use super::types::Inst;
use crate::bound::Effects;
use crate::check::CANON_LIMIT;
use crate::surface::lower::caps::{CapEffect, resolve_cap_param};
use crate::surface::lower::env::{Env, HandlerSig, Head, TraitImplInfo};
use crate::surface::lower::ity::{ICapParam, IRegion, ITy, fmt_ieffect};
use crate::surface::{EditFix, Exposure, Lack, RowEnd, SRule, SurfaceError};
use crate::syntax::IntTy;
use crate::syntax::RootEffect;
use crate::syntax::{
    AMBIENT, Builtin, CanonBound, CapArg, CapArgKind, Expr, ExprKind, Span, Ty, TypeParam,
};

pub(super) const ALLOC: CapEffect = CapEffect::Root(RootEffect::Alloc);

/// How many canonical impls deep `trait_resolves` follows impl bounds (`cap_resolves`).
pub(super) const CANON_BOUND_DEPTH: usize = 8;

/// The number of type constructors in `t`, if at most `cap`.
fn ity_size_upto(t: &ITy, cap: usize) -> Option<usize> {
    let mut n = 1usize;
    let over = t.any_child(|c| match ity_size_upto(c, cap.saturating_sub(n)) {
        Some(k) => {
            n += k;
            false
        }
        None => true,
    });
    (!over && n <= cap).then_some(n)
}

/// `BodyLowerer::canon_left` once a search has spent `CANON_LIMIT`, more than it ever holds.
const SPENT: usize = usize::MAX;

/// A canonical installation `with cap = canon effect<targs>[caps] { … }` a construct is wrapped in
/// (surface.md §10).
pub(super) struct InstalledImpl {
    cap_name: String,
    effect: String,
    targs: Vec<(ITy, Span)>,
    caps: Vec<CapArg>,
}

/// `t` as a surface type argument, for the plain types the root module spells.
fn surface_ty(env: &Env, t: &ITy) -> Option<String> {
    match t {
        ITy::Unit => Some("Unit".into()),
        ITy::Int => Some("Int".into()),
        ITy::Bool => Some("Bool".into()),
        ITy::Char => Some("char".into()),
        ITy::Str => Some("Str".into()),
        ITy::Named(n, None, args) => {
            let n = env.scope.root_spelling(n)?;
            if args.is_empty() {
                return Some(n.to_string());
            }
            let args: Option<Vec<String>> = args.iter().map(|a| surface_ty(env, a)).collect();
            Some(format!("{n}<{}>", args?.join(", ")))
        }
        _ => None,
    }
}

/// What a capability argument or perform names when its capability is missing: an `S-Cap` is
/// already reported, so the elaboration is never checked.
pub(super) const MISSING_CAP: &str = "__missing";

pub(super) fn missing_cap(span: Span) -> CapArg {
    CapArg {
        kind: CapArgKind::Name(MISSING_CAP.into()),
        span,
    }
}

/// The capability a perform through `c` names (Core W's `Perform::cap`).
pub(super) fn perform_target(c: CapArg) -> String {
    match c.kind {
        CapArgKind::Name(n) => n,
        CapArgKind::Region(..) => c.to_string(),
    }
}

/// `Tr<P, τ̄>`: `P`, the trait and its arguments past `Self`.
type TraitAt<'a> = (ITy, &'a str, &'a [(Ty, Span)]);

impl BodyLowerer<'_> {
    /// Pushes `err`, an `S-Cap` for a missing capability of `effect<args>` serving `region`,
    /// with the row atom that supplies it when one atom of the function's row can (surface.md
    /// §12), tagged with what its unit lacks (`fold_lacks`). `op` is the op performed on it,
    /// when one is.
    pub(super) fn push_missing(
        &mut self,
        mut err: SurfaceError,
        effect: &str,
        op: Option<&str>,
        args: &[ITy],
        region: Option<&str>,
    ) {
        // A `names` component of the function's limit that excludes the use (the op, charged
        // as the effect declaring it; else every op of the effect: `bound::Bound::admits`):
        // adding the effect to the row is R-Residual, so say so here, at the first use, rather
        // than offer that fix.
        let charge =
            match op.and_then(|op| Some((Effects::declaring(&self.env.decls, effect, op)?, op))) {
                Some((effect, op)) => crate::bound::Charge::Op { effect, op },
                None => crate::bound::Charge::Effect(effect),
            };
        let excluded = (self.fn_row.as_ref())
            .and_then(|fr| Some((fr, fr.bound.as_ref()?)))
            .filter(|(_, (_, b))| !b.admits(charge, &self.env.decls));
        err.lack = self.lack(effect, op, args, region, excluded.is_some());
        if let Some((fr, (bound, _))) = excluded {
            let shown = self.env.scope.root_spelling(effect).unwrap_or(effect);
            let how = match shown {
                "Alloc" | "Free" => {
                    ": allocate from memory it is given, through an allocator over it (`with pool = FixedBuffer(buf, 0) { … new[pool] … }`), or allocate before the real-time path starts"
                }
                "Lock" => {
                    ": a lock may block; share state through atomics or a lock-free structure"
                }
                _ => ": move this work out of the limited code",
            };
            err.msg = format!(
                "{}; `{}` runs within `{bound}`, which excludes `{shown}`, so adding it to the row would be R-Residual{how}",
                err.msg, fr.function
            );
            self.errors.push(err);
            return;
        }
        // The root gives `main` and a test only its own effects and, to `main` alone, the
        // foreign effects it has a `link` handler of (W-Root clause 6), so a row atom of any
        // other would move the error: what supplies it there is a handler.
        let root = (self.fn_row.as_ref()).filter(|fr| fr.exposure == Exposure::Main);
        let linked = |h: &HandlerSig| h.foreign == Some(crate::syntax::Foreign::Link);
        let foreign = root.is_some_and(|fr| fr.function == "main")
            && (self.env.decls.handlers()).any(|h| h.effect == effect && linked(h));
        let supplied = crate::prelude::root_effects()
            .any(|r| self.env.decls.includes(r.name(), effect))
            || foreign;
        if let Some(fr) = root
            && !supplied
            && !self.env.decls.is_trait(effect)
        {
            let file = err.span.file;
            let mut handlers: Vec<String> = (self.env.decls.handlers())
                .filter(|h| h.effect == effect && !linked(h))
                .filter(|h| {
                    self.env.scope.names_item(file, &h.name) || self.env.scope.is_prelude(&h.name)
                })
                .map(|h| format!("`{}`", h.name))
                .collect();
            handlers.sort();
            let which = match handlers.is_empty() {
                true => String::new(),
                false => format!(" (in scope: {})", handlers.join(", ")),
            };
            err.advice = Some(match crate::prelude::Feature::of_effect(effect) {
                // A feature is the CPU's, which the program asks before installing its token.
                Some(f) => format!(
                    "the root supplies `{}` no `{f}`, which is the proof that the CPU has it: ask, then install it, `if Cpu.{}() {{ with {} {{ … }} }}`",
                    fr.function,
                    f.op(),
                    f.handler()
                ),
                None => format!(
                    "the root supplies `{}` no `{effect}`; install a handler: `with <H> {{ … }}`{which}",
                    fr.function
                ),
            });
            self.errors.push(err);
            return;
        }
        err.fix = self.row_fix(effect, args, region).map(Box::new);
        self.errors.push(err);
    }

    /// What `fold_lacks` reports a missing `effect<args>` serving `region`, performed `op` if
    /// performed, once per unit by (`Lack`), `limited` when the unit's limit excludes it: none
    /// while an argument is unsolved, as two such uses may want different types, and writing
    /// the type is each one's fix.
    pub(super) fn lack(
        &self,
        effect: &str,
        op: Option<&str>,
        args: &[ITy],
        region: Option<&str>,
        limited: bool,
    ) -> Option<Box<Lack>> {
        let args: Vec<ITy> = args.iter().map(|t| self.infer.resolve(t)).collect();
        if args.iter().any(|t| self.infer.has_unsolved(t)) {
            return None;
        }
        let unit_name = match (&self.closure_unit, &self.fn_row, &self.clause_ctx) {
            (Some(_), ..) => Some("this closure".to_string()),
            (None, Some(fr), _) => Some(format!("`{}`", fr.function)),
            (None, None, Some(c)) => Some(format!("handler `{}`", c.handler)),
            (None, None, None) => None,
        };
        Some(Box::new(Lack {
            unit: (self.item_id, self.closure_unit),
            cap: fmt_ieffect(effect, &args),
            region: region.filter(|r| *r != AMBIENT).map(str::to_string),
            limited,
            unit_name,
            by: op.map(str::to_string),
        }))
    }

    /// `S-Cap`: add the atom to the function's row. Rows are written, never inferred (decision
    /// 351), so this changes no other function's meaning; it is behaviour-preserving only where
    /// no published interface or root grant depends on the row.
    pub(super) fn row_fix(
        &self,
        effect: &str,
        args: &[ITy],
        region: Option<&str>,
    ) -> Option<EditFix> {
        let fr = self.fn_row.as_ref()?;
        let decl = self.env.decls.effect(effect)?;
        // A row names an effect only where the user's file resolves its name back; it serves `_` only.
        let spelled = self.env.scope.root_spelling(effect)?;
        let arity = TypeParam::types(&decl.tparams).count();
        if self.env.decls.is_trait(effect)
            || region.is_some_and(|r| r != AMBIENT)
            || fr.names.iter().any(|n| n == spelled)
            || args.len() != arity
        {
            return None;
        }
        let args: Vec<ITy> = args.iter().map(|t| self.infer.resolve(t)).collect();
        let atom = if args == self.env.decls.effect_iargs(effect, Vec::new()) {
            spelled.to_string()
        } else {
            let targs: Option<Vec<String>> = args.iter().map(|a| surface_ty(self.env, a)).collect();
            format!("{spelled}<{}>", targs?.join(", "))
        };
        let (at, text) = match fr.row? {
            RowEnd::Atom(s) => (Span { lo: s.hi, ..s }, format!(", {atom}")),
            RowEnd::Result(s) => (Span { lo: s.hi, ..s }, format!(" with {atom}")),
            RowEnd::Body(s) => (Span { hi: s.lo, ..s }, format!("with {atom} ")),
        };
        let title = format!("add `{atom}` to the row of `{}`", fr.function);
        Some(EditFix::one(
            title,
            fr.exposure == Exposure::Private,
            at,
            text,
        ))
    }

    /// The capability a perform of `effect<args>` written without a receiver names: the one §7
    /// resolves, else `MISSING_CAP` and an `S-Cap`.
    pub(super) fn perform_cap(&mut self, effect: &str, args: &[ITy], span: Span) -> String {
        match self.try_perform_cap(effect, args, span) {
            Ok(c) => c,
            Err(err) => {
                self.push_missing(err, effect, None, args, None);
                MISSING_CAP.to_string()
            }
        }
    }

    /// `perform_cap` without reporting: the capability, or the `S-Cap` it would report.
    pub(super) fn try_perform_cap(
        &mut self,
        effect: &str,
        args: &[ITy],
        span: Span,
    ) -> Result<String, SurfaceError> {
        let infer = &mut self.infer;
        resolve_cap_param(&self.caps, effect, args, None, &[], span, &mut |w, g| {
            infer.trial_unify_up_to_regions(w, g)
        })
        .map(perform_target)
    }

    /// `resolve_panic_cap` without reporting: a deferred op reports a missing `Panic` only once its
    /// type settles to a fixed width.
    pub(super) fn resolve_panic_cap_quiet(&self, span: Span) -> Result<CapArg, SurfaceError> {
        resolve_cap_param(&self.caps, "Panic", &[], None, &[], span, &mut |_, _| true)
    }

    pub(super) fn resolve_panic_cap(&mut self, span: Span) -> Option<CapArg> {
        match self.resolve_panic_cap_quiet(span) {
            Ok(cap) => Some(cap),
            Err(err) => {
                self.push_missing(err, "Panic", None, &[], None);
                None
            }
        }
    }

    /// The region capability argument `c` serves, if it serves one.
    pub(super) fn cap_arg_region<'c>(&'c self, c: &'c CapArg) -> Option<&'c str> {
        match &c.kind {
            CapArgKind::Region(r, _) => Some(r),
            CapArgKind::Name(n) => self.caps.passed_as(n)?.region.as_deref(),
        }
    }

    /// The region the `Alloc` capability `c` supplies.
    pub(super) fn alloc_cap_region(&self, c: &CapArg) -> String {
        (self.cap_arg_region(c))
            .unwrap_or_else(|| self.caps.ambient_region())
            .to_string()
    }

    /// The backing `Alloc` of `arena()`, `tracked_arena()`, `pool()`, `slots()`: one serving the
    /// ambient region, else the innermost `Alloc` in scope (a backing allocator may serve any region).
    pub(super) fn resolve_backing_alloc(&mut self, span: Span) -> Option<CapArg> {
        let ambient = self.caps.ambient_region();
        let found = (self.caps.providing(ALLOC.name()))
            .find(|c| c.effect == ALLOC && c.region.as_deref() == Some(ambient))
            .or_else(|| (self.caps.providing(ALLOC.name())).find(|c| c.effect == ALLOC));
        if let Some(c) = found {
            return Some(CapArg {
                kind: c.arg_kind.clone(),
                span,
            });
        }
        self.resolve_alloc_cap(None, span).map(|(ca, _)| ca)
    }

    /// Whether a capability of effect among `roots` is in scope.
    pub(super) fn root_in_scope(&self, roots: &[RootEffect]) -> bool {
        (self.caps.iter_live()).any(|c| roots.iter().any(|r| c.effect == CapEffect::Root(*r)))
    }

    /// The root capability of a device built-in (`slot_submit`, `slot_reap`, `sys_run`, …) written
    /// without `[c]`: the one of effect among `roots` in scope; `S-Cap` when none or several are.
    pub(super) fn resolve_root(
        &mut self,
        roots: &[RootEffect],
        b: Builtin,
        span: Span,
    ) -> Option<CapArg> {
        let effect = (roots.iter().map(|r| format!("`{}`", r.name())))
            .collect::<Vec<_>>()
            .join(" or ");
        let found: Vec<CapArgKind> = (self.caps.iter_live())
            .filter(|c| roots.iter().any(|r| c.effect == CapEffect::Root(*r)))
            .take(2)
            .map(|c| c.arg_kind.clone())
            .collect();
        match found.as_slice() {
            [kind] => Some(CapArg {
                kind: kind.clone(),
                span,
            }),
            [] => {
                let err = SurfaceError::new(
                    SRule::Cap,
                    span,
                    format!("`{b}` needs a {effect} capability, and none is in scope"),
                );
                self.push_missing(err, roots[0].name(), None, &[], None);
                None
            }
            _ => {
                let msg = format!(
                    "several {effect} capabilities are in scope; name the one `{b}` uses: `{b}[c](…)`"
                );
                self.errors.push(SurfaceError::new(SRule::Cap, span, msg));
                None
            }
        }
    }

    pub(super) fn resolve_alloc_cap(
        &mut self,
        region: Option<&str>,
        span: Span,
    ) -> Option<(CapArg, String)> {
        let target = region.unwrap_or_else(|| self.caps.ambient_region());
        for c in self.caps.providing(ALLOC.name()) {
            if c.effect == ALLOC && c.region.as_deref() == Some(target) {
                return Some((
                    CapArg {
                        kind: c.arg_kind.clone(),
                        span,
                    },
                    target.to_string(),
                ));
            }
        }
        let target = target.to_string();
        self.no_alloc(&target, span);
        None
    }

    /// S-Cap: no `Alloc` serving `target` is in scope.
    pub(super) fn no_alloc(&mut self, target: &str, span: Span) {
        let msg = if target != AMBIENT {
            format!("no `Alloc` capability serving region `{target}` in scope")
        } else {
            "no `Alloc` capability in scope".to_string()
        };
        let err = SurfaceError::new(SRule::Cap, span, msg);
        self.push_missing(err, RootEffect::Alloc.name(), None, &[], Some(target));
    }

    pub(super) fn wrap_installed_impls(
        &mut self,
        mut expr: Expr,
        ty: &ITy,
        installed: Vec<InstalledImpl>,
        span: Span,
    ) -> Expr {
        for inst in installed.into_iter().rev() {
            let body = self.mk_block(Vec::new(), Some(Box::new(expr)), span, span);
            expr = self.mk(
                ExprKind::WithCanon {
                    cap: inst.cap_name,
                    effect: inst.effect,
                    effect_span: span,
                    targs: Vec::new(),
                    caps: inst.caps,
                    body,
                },
                span,
                ty.clone(),
            );
            self.per.targs_itys.insert(expr.id, inst.targs);
        }
        expr
    }

    /// Whether a canonical impl of `trait_core` serves `want_args` (`X` first): an `impl Tr for
    /// X` matching them, its instance unified with them, or, for `X` a field-loop binder's type,
    /// a trait its domain reflects, resolved per field by Core W (R-Canon clause 4). On `false`
    /// inference is unchanged.
    pub(super) fn match_canonical_impl(
        &mut self,
        trait_core: &str,
        want_args: &[ITy],
        span: Span,
    ) -> bool {
        self.match_canonical_impl_within(trait_core, want_args, span, None)
    }

    /// Whether a capability of `effect` at `want` resolves: in scope, else by a canonical impl
    /// whose bounds resolve in turn at the types it gives them (R-Canon clause 5), checked
    /// `depth` impls deep. Inference keeps what the match unified: the caller rolls it back.
    pub(super) fn cap_resolves(
        &mut self,
        effect: &str,
        want: &[ITy],
        span: Span,
        depth: usize,
    ) -> bool {
        self.cap_in_scope(effect, want, span)
            || self.match_canonical_impl_within(effect, want, span, Some(depth))
    }

    /// Whether a capability in scope provides `effect` at `want`. Inference keeps what the match
    /// unified, as `cap_resolves` does.
    pub(super) fn cap_in_scope(&mut self, effect: &str, want: &[ITy], span: Span) -> bool {
        let infer = &mut self.infer;
        resolve_cap_param(&self.caps, effect, want, None, &[], span, &mut |w, g| {
            infer.trial_unify_up_to_regions(w, g)
        })
        .is_ok()
    }

    /// `match_canonical_impl`, and with `bounds` = `Some(depth)` an impl matches only when each
    /// bound `P: canon(Tr<τ̄>)` whose `P` it determines resolves too (`cap_resolves`, `depth`
    /// impls deeper; past that a bound is taken as holding): `impl<T: Eq> Eq for Box<T>` serves
    /// no `Box<X>` whose `X` has no `Eq`. The searches one search makes in turn, through bounds,
    /// spend from one `CANON_LIMIT` as Core W's resolution does (R-Canon clause 13), each the
    /// size of its `Self`: a search past it unifies nothing and is taken to serve, so the
    /// checker reports the resolution that does not end, unless an associated type it was to
    /// determine stays unsolved, whose `S-Type` then says why.
    fn match_canonical_impl_within(
        &mut self,
        trait_core: &str,
        want_args: &[ITy],
        span: Span,
        bounds: Option<usize>,
    ) -> bool {
        if self.canon_left.is_some() {
            return self.match_canonical_impl_spending(trait_core, want_args, span, bounds);
        }
        let snap = self.infer.snapshot();
        self.canon_left = Some(CANON_LIMIT);
        let hit = self.match_canonical_impl_spending(trait_core, want_args, span, bounds);
        let spent = self.canon_left == Some(SPENT);
        self.canon_left = None;
        if spent {
            self.infer.rollback_to(snap);
            let this = self.infer.zonk_lossy(&want_args[0]);
            let msg = format!(
                "the associated types of `{}` for `{}` cannot be inferred: finding its impl through the impls' bounds did not end within the limit (core.md R-Canon clause 13: {CANON_LIMIT} type constructors matched)",
                self.env.scope.declared_name(trait_core),
                crate::syntax::SurfaceTy(&this)
            );
            for a in &want_args[1..] {
                (self.infer).explain(a, SurfaceError::new(SRule::Type, span, msg.clone()));
            }
            return true;
        }
        self.infer.commit(snap);
        hit
    }

    /// `match_canonical_impl_within` inside the search that spends `canon_left`.
    fn match_canonical_impl_spending(
        &mut self,
        trait_core: &str,
        want_args: &[ITy],
        span: Span,
        bounds: Option<usize>,
    ) -> bool {
        let Some(first) = want_args.first() else {
            return false;
        };
        let resolved_self = self.infer.resolve(first);
        if let ITy::Param(p) = &resolved_self {
            // A rowful bound is `canon(Tr<τ̄>)` (surface.md §10): `τ̄` fixes the call's arguments.
            let bounds: Vec<CanonBound> = (self.tparam_decls.iter())
                .filter(|tp| tp.name == *p)
                .flat_map(|tp| tp.bound.canon.iter().filter(|c| c.effect == trait_core))
                .cloned()
                .collect();
            for b in &bounds {
                let snap = self.infer.snapshot();
                let unifies = (want_args.iter().skip(1).zip(&b.args))
                    .all(|(w, (a, _))| self.infer.unify_up_to_regions(w, &ITy::from_ty(a)));
                if unifies {
                    self.infer.commit(snap);
                    return true;
                }
                self.infer.rollback_to(snap);
            }
            return !bounds.is_empty() || self.field_binder_reflects(p, trait_core);
        }
        // An unsuffixed integer literal's type (`(0..10).iter()`'s `Step<T>`), for a trait with
        // nothing but `Self` that every integer type implements: whichever type the literal
        // settles to has its impl, which the installation names once inference has it.
        if self.literal_serves(trait_core, &resolved_self) {
            return true;
        }
        if matches!(resolved_self, ITy::Var(_) | ITy::Error | ITy::Never) {
            return false;
        }
        let Some(impls) = self.env.decls.impls_of(trait_core).cloned() else {
            return false;
        };
        let left = self.canon_left.unwrap_or(CANON_LIMIT);
        let Some(n) = (left != SPENT)
            .then(|| ity_size_upto(&resolved_self, left))
            .flatten()
        else {
            self.canon_left = Some(SPENT);
            return true;
        };
        self.canon_left = Some(left - n);
        let all = impls.candidates(Head::of(&resolved_self).as_ref());
        let want = (&resolved_self, &want_args[1..]);
        // An unsuffixed literal inside `Self` is of its default type where several impls would
        // each fix it at one (surface.md §10): their order decides nothing.
        if all.len() > 1 && self.infer.holds_literal(&resolved_self) {
            let mut serving = 0;
            for imp in all.iter() {
                let snap = self.infer.snapshot();
                serving += usize::from(self.impl_serves(imp, want, span, bounds));
                self.infer.rollback_to(snap);
            }
            if serving > 1 {
                let snap = self.infer.snapshot();
                self.infer.default_literals_in(&resolved_self);
                if (all.iter()).any(|imp| self.impl_serves(imp, want, span, bounds)) {
                    self.infer.commit(snap);
                    return true;
                }
                self.infer.rollback_to(snap);
            }
        }
        (all.iter()).any(|imp| self.impl_serves(imp, want, span, bounds))
    }

    /// Whether impl `imp` serves `Self = this` with the trait's other arguments `rest`, which
    /// inference then keeps; otherwise it is as it was. `bounds` is `match_canonical_impl_within`'s.
    fn impl_serves(
        &mut self,
        imp: &TraitImplInfo,
        (this, rest): (&ITy, &[ITy]),
        span: Span,
        bounds: Option<usize>,
    ) -> bool {
        let snap = self.infer.snapshot();
        let arity = TypeParam::types(&imp.tparams).count();
        let targs = self.fresh_targs(arity, span);
        let inst = self.instantiate(&imp.tparams, targs);
        // A closure literal of this body is matched at its bound's arguments as inference has
        // them now: its impl recorded them when they may still have been open.
        let imp_args: Vec<ITy> = match self.closure_trait_args(&imp.target_ty) {
            Some(args) => args,
            None => imp.trait_args.iter().map(|t| inst.ty(t)).collect(),
        };
        // A type parameter stands for a sized type: an `impl for &T` serves no `&[u8]`.
        let matches = (self.infer).unify_up_to_regions(this, &inst.ty(&imp.target_ty))
            && (rest.iter().zip(&imp_args))
                .all(|(want_t, imp_t)| self.infer.unify_up_to_regions(want_t, imp_t))
            && (inst.targs.iter()).all(|(t, _)| self.infer.shallow_resolve(t).is_sized());
        if matches {
            self.determine_through_bounds(&imp.tparams, &inst, span);
            let holds = match bounds {
                Some(depth) => self.impl_bounds_resolve(&imp.tparams, &inst, span, depth),
                None => true,
            };
            if holds {
                self.infer.commit(snap);
                return true;
            }
        }
        self.infer.rollback_to(snap);
        false
    }

    /// Whether `ty` is an unsuffixed integer literal's type whose `trait_core` capability needs
    /// no type yet: no capability of the trait is in scope, which could answer at a fixed type
    /// (so the literal settles first and the scope is asked as before), the trait has no
    /// argument but `Self` and no associated row, and each integer type has an impl of it for
    /// that very type, so only the canonical installation serves the literal, which keeps its
    /// type open until its later uses fix it (`for i in (0..10).iter().step_by(3) { t +%= i }`
    /// with `t: usize`), and defaults to `Int` where none does, as any literal.
    fn literal_serves(&self, trait_core: &str, ty: &ITy) -> bool {
        if !self.infer.is_literal(ty) || self.caps.providing(trait_core).next().is_some() {
            return false;
        }
        let Some(tsig) = self.env.decls.trait_sig(trait_core) else {
            return false;
        };
        let Some(impls) = self.env.decls.impls_of(trait_core) else {
            return false;
        };
        let lone_self = TypeParam::types(&tsig.tparams).count() == 1;
        let ints = IntTy::ALL.into_iter().map(ITy::Fixed).chain([ITy::Int]);
        lone_self
            && tsig.assoc_row.is_none()
            && ints.into_iter().all(|t| {
                (impls.candidates(Head::of(&t).as_ref()).iter()).any(|i| {
                    TypeParam::types(&i.tparams).next().is_none() && ITy::from_ty(&i.target_ty) == t
                })
            })
    }

    /// Whether each bound `P: canon(Tr<τ̄>)` of an impl over `tparams`, instantiated `inst`, whose
    /// `P` inference knows resolves (`cap_resolves`, `depth` impls deep; none checked at 0).
    fn impl_bounds_resolve(
        &mut self,
        tparams: &[TypeParam],
        inst: &Inst,
        span: Span,
        depth: usize,
    ) -> bool {
        if depth == 0 {
            return true;
        }
        for tp in tparams {
            for b in &tp.bound.canon {
                let p = self.infer.resolve(&inst.ty(&Ty::Param(tp.name.clone())));
                if matches!(p, ITy::Var(_)) {
                    continue;
                }
                let mut want = vec![p];
                want.extend(b.args.iter().map(|(a, _)| inst.ty(a)));
                let want = self.env.decls.effect_iargs(&b.effect, want);
                if !self.cap_resolves(&b.effect, &want, span, depth - 1) {
                    return false;
                }
            }
        }
        true
    }

    /// Determines the parameters of an impl over `tparams`, instantiated `inst`, that its target
    /// leaves open through its trait bounds (Core W's `Index::determine`, decision 4065): each
    /// bound `P: canon(Tr<τ̄>)` with `P` known resolves `Tr<P, τ̄>`, in scope or canonically,
    /// which unifies `τ̄`; until no bound is left whose `P` is unknown, or none progresses.
    pub(super) fn determine_through_bounds(
        &mut self,
        tparams: &[TypeParam],
        inst: &Inst,
        span: Span,
    ) {
        let pending = (tparams.iter())
            .flat_map(|tp| {
                let p = inst.ty(&Ty::Param(tp.name.clone()));
                (tp.bound.canon.iter()).map(move |b| (p.clone(), &b.effect[..], &b.args[..]))
            })
            .collect();
        self.determine(pending, inst, span);
    }

    /// `determine_through_bounds` of a callee's type parameters before all its arguments are
    /// lowered, its capability parameters that are bounds on a trait of associated types alone
    /// (`T: Tr` with no row) included: a closure literal's parameters (`each: fn(I::Item)`,
    /// `F: Fn(I::Item)`) have types where its body reads them.
    pub(super) fn determine_items(
        &mut self,
        tparams: &[TypeParam],
        caps: &[crate::syntax::CapParam],
        inst: &Inst,
        span: Span,
    ) {
        self.determine_through_bounds(tparams, inst, span);
        let decls = &self.env.decls;
        let pending = (caps.iter())
            .filter_map(|c| {
                let ((p, _), items) = c.effect_args.split_first()?;
                let assoc = decls.trait_sig(&c.effect)?.assoc.len();
                let only_items = assoc != 0 && assoc == items.len();
                only_items.then(|| (inst.ty(p), &c.effect[..], items))
            })
            .collect();
        self.determine(pending, inst, span);
    }

    /// Resolves each `(P, Tr, τ̄)` of `pending` with `P` known, until none progresses.
    fn determine(&mut self, mut pending: Vec<TraitAt<'_>>, inst: &Inst, span: Span) {
        while !pending.is_empty() {
            let before = pending.len();
            let mut open = Vec::new();
            for (p, tr, args) in pending {
                let p = self.infer.resolve(&p);
                if matches!(p, ITy::Var(_)) {
                    open.push((p, tr, args));
                    continue;
                }
                let mut want = vec![p];
                want.extend(args.iter().map(|(a, _)| inst.ty(a)));
                let want = self.env.decls.effect_iargs(tr, want);
                let infer = &mut self.infer;
                let in_scope =
                    resolve_cap_param(&self.caps, tr, &want, None, &[], span, &mut |w, g| {
                        infer.trial_unify_up_to_regions(w, g)
                    })
                    .is_ok();
                if !in_scope {
                    self.match_canonical_impl(tr, &want, span);
                }
            }
            if open.len() == before {
                break;
            }
            pending = open;
        }
    }

    /// The named region a value of type `t` lives in, where its type says (`Buf<T> in heap`, a
    /// `Box`, an `Rc`, a `dyn` box); `None` for the ambient `_`, an unsolved variable or a type
    /// that takes no region.
    fn self_region(&self, t: &ITy) -> Option<String> {
        let r = match self.infer.shallow_resolve(t) {
            ITy::Named(_, Some(r), _) | ITy::Boxed(r, _) | ITy::Rc(_, r, _) | ITy::Dyn(r, ..) => r,
            _ => return None,
        };
        match self.infer.resolve_reg(r) {
            IRegion::Named(n) if n != AMBIENT => Some(n),
            _ => None,
        }
    }

    /// The canonical installation of `Tr<X, …>` when no capability for it is in scope (surface.md
    /// §10): `canon Tr<want_args>` supplied, per effect of the trait's row, the capability §7
    /// resolves for it.
    pub(super) fn resolve_canonical_trait_impl(
        &mut self,
        trait_core: &str,
        want_args: &[ITy],
        span: Span,
        installed: &mut Vec<InstalledImpl>,
    ) -> Option<CapArg> {
        if !self.match_canonical_impl(trait_core, want_args, span) {
            return None;
        }
        let tsig = self.env.decls.trait_sig(trait_core)?.clone();
        let targs: Vec<(ITy, Span)> = (want_args.iter())
            .map(|t| (self.infer.resolve(t), span))
            .collect();
        let (inst, row): (Inst, Vec<ICapParam>) = match &tsig.assoc_row {
            None => (
                self.instantiate(&tsig.tparams, targs.clone()),
                tsig.row.iter().map(ICapParam::from_cap_param).collect(),
            ),
            // An associated row's effects are `Self`'s, resolved where it is installed (§10): in
            // this item's names, of which a type parameter may have one of the trait's.
            Some(_) => {
                let effects = self.assoc_row_of(trait_core, &targs[0].0, span)?;
                let row = (effects.iter())
                    .map(|e| ICapParam::from_cap_param(&row_cap_param(e, span)))
                    .collect();
                (self.instantiate(&[], Vec::new()), row)
            }
        };
        // R-Canon clause 8: the installation's row capabilities bind the handler's region, so a
        // region effect the trait row names with no region serves the region `Self` is in
        // (`b.clone()` of a `Buf<T> in heap` takes the `Alloc in heap`), else the ambient one.
        let row = match self.self_region(&targs[0].0) {
            Some(r) => (row.into_iter())
                .map(|cp| match cp.region {
                    None if Env::is_region_effect(&cp.effect) => ICapParam {
                        region: Some(IRegion::Named(r.clone())),
                        ..cp
                    },
                    _ => cp,
                })
                .collect(),
            None => row,
        };
        let caps = self.resolve_callee_caps(&row, &inst, None, span, installed);
        let cap_name = self.fresh_h(trait_core);
        installed.push(InstalledImpl {
            cap_name: cap_name.clone(),
            effect: trait_core.to_string(),
            targs,
            caps,
        });
        Some(CapArg {
            kind: CapArgKind::Name(cap_name),
            span,
        })
    }

    /// The capability arguments of a call of a callee with `cap_params` at `inst`: `explicit`
    /// when written, else each resolved from scope (surface.md §7) or a canonical trait impl.
    pub(super) fn resolve_callee_caps(
        &mut self,
        cap_params: &[ICapParam],
        inst: &Inst,
        explicit: Option<&[CapArg]>,
        span: Span,
        installed: &mut Vec<InstalledImpl>,
    ) -> Vec<CapArg> {
        if let Some(cs) = explicit {
            return cs.to_vec();
        }
        // A trait capability whose `Self` is still open (`Sum<Self::Item>` beside the
        // `Iterator<Self_, Item>` that determines `Item`) resolves after the others.
        let (open, settled): (Vec<usize>, Vec<usize>) =
            (0..cap_params.len()).partition(|&i| self.open_trait_self(&cap_params[i], inst));
        let mut slots: Vec<Vec<CapArg>> = vec![Vec::new(); cap_params.len()];
        for i in settled.into_iter().chain(open) {
            let cp = &cap_params[i];
            slots[i] = match self.env.rows.slot(&cp.effect).cloned() {
                // A row the callee is generic in: one capability per effect of the row its
                // argument type has (design decision 74).
                Some((tp, tr)) => {
                    let ty = self.infer.resolve(&inst.ty(&Ty::Param(tp)));
                    let row = self.row_of_ity(&tr, &ty, span).unwrap_or_default();
                    let mut out = Vec::new();
                    for e in row {
                        let mut cp = ICapParam::from_cap_param(&row_cap_param(&e, span));
                        cp.region = self.caps.served_apart(&e).map(|r| IRegion::Named(r.into()));
                        out.extend(self.resolve_callee_cap(&cp, inst, span, installed));
                    }
                    out
                }
                None => (self.resolve_callee_cap(cp, inst, span, installed))
                    .into_iter()
                    .collect(),
            };
        }
        slots.into_iter().flatten().collect()
    }

    /// `ty`'s associated row as an implementer of `trait_` (design decision 74), its type
    /// parameters' as this item has them; `S-Type` when no impl gives it one, unless `ty` is an
    /// error already reported (`(0..n).map(f).sum()`, whose `map` is `S-Cap`).
    pub(super) fn row_of_ity(&mut self, trait_: &str, ty: &ITy, span: Span) -> Option<Vec<String>> {
        let t = self.infer.zonk_lossy(ty);
        let row = self.env.rows.row_here(trait_, &t);
        if row.is_none() && !matches!(t, Ty::Error) {
            let tr = self
                .env
                .decls
                .trait_sig(trait_)
                .map_or(trait_, |t| &t.surface_name);
            let msg = format!(
                "the row of `{}` as `{tr}` is not known here: its type must be one with an impl of `{tr}`, or a type parameter bounded by it",
                crate::syntax::SurfaceTy(&t)
            );
            self.err(SRule::Type, span, msg);
        }
        row
    }

    /// The trait row of `trait_`'s instance at `self_ty`'s associated row, in Core W's order.
    fn assoc_row_of(&mut self, trait_: &str, self_ty: &ITy, span: Span) -> Option<Vec<String>> {
        let row = self.row_of_ity(trait_, self_ty, span)?;
        Some(super::super::rows::inst_trait_row(self.env, trait_, &row))
    }

    /// Whether `cp` is a trait's capability whose `Self` argument is an unsolved variable.
    fn open_trait_self(&self, cp: &ICapParam, inst: &Inst) -> bool {
        self.env.decls.is_trait(&cp.effect)
            && (cp.effect_args.first()).is_some_and(|(t, _)| {
                let t = self.infer.resolve(&inst.ity(t));
                matches!(t, ITy::Var(_)) && !self.infer.is_literal(&t)
            })
    }

    /// The capability argument of callee capability parameter `cp` at `inst`, from scope or a
    /// canonical trait impl; `None`, reported, when neither has one.
    fn resolve_callee_cap(
        &mut self,
        cp: &ICapParam,
        inst: &Inst,
        span: Span,
        installed: &mut Vec<InstalledImpl>,
    ) -> Option<CapArg> {
        {
            let raw_args: Vec<ITy> = (cp.effect_args.iter())
                .map(|(t, _)| self.infer.resolve(&inst.ity(t)))
                .collect();
            let want_args = self.env.decls.effect_iargs(&cp.effect, raw_args);
            // A callee region parameter inference has already tied to a region selects by that region.
            let solved = match &cp.region {
                Some(IRegion::Named(r)) if inst.rparams.contains(r) => {
                    match inst.rmap.get(r).map(|v| self.infer.resolve_reg(v)) {
                        Some(IRegion::Named(s)) => Some(s),
                        _ => None,
                    }
                }
                _ => None,
            };
            let cp_reg_str = match (&solved, &cp.region) {
                (Some(s), _) => Some(s.as_str()),
                (None, Some(IRegion::Named(r))) => Some(r.as_str()),
                _ => None,
            };
            let rparams = if solved.is_some() {
                &[][..]
            } else {
                &inst.rparams[..]
            };
            // A literal `Self` stays open where each type it may settle to has the impl
            // (`literal_serves`); any other literal argument settles to its default first.
            let want_args: Vec<ITy> = (want_args.iter().enumerate())
                .map(
                    |(i, t)| match i == 0 && self.literal_serves(&cp.effect, t) {
                        true => t.clone(),
                        false => self.infer.default_literal(t),
                    },
                )
                .collect();
            let infer = &mut self.infer;
            match resolve_cap_param(
                &self.caps,
                &cp.effect,
                &want_args,
                cp_reg_str,
                rparams,
                span,
                &mut |want, got| infer.trial_unify_up_to_regions(want, got),
            ) {
                Ok(ca) => {
                    if Env::is_region_effect(&cp.effect) {
                        let param_slot = match &cp.region {
                            Some(IRegion::Named(r)) => r.as_str(),
                            _ => AMBIENT,
                        };
                        let supplied = self.cap_arg_region(&ca).map(str::to_string);
                        if let (Some(sr), Some(rvar)) = (supplied, inst.rmap.get(param_slot)) {
                            self.infer.unify_reg(rvar, &IRegion::Named(sr));
                        }
                    }
                    Some(ca)
                }
                Err(err) => {
                    if self.env.decls.is_trait(&cp.effect)
                        && let Some(ca) = self
                            .resolve_canonical_trait_impl(&cp.effect, &want_args, span, installed)
                    {
                        Some(ca)
                    } else {
                        let serves = match cp_reg_str {
                            Some(r) if r != AMBIENT && !rparams.iter().any(|p| p == r) => r,
                            _ => self.caps.ambient_region(),
                        };
                        let serves = Env::is_region_effect(&cp.effect).then(|| serves.to_string());
                        self.push_missing(err, &cp.effect, None, &want_args, serves.as_deref());
                        None
                    }
                }
            }
        }
    }
}

/// A capability parameter of effect `e`, no arguments: one effect of an associated row.
fn row_cap_param(e: &str, span: Span) -> crate::syntax::CapParam {
    crate::syntax::CapParam {
        name: String::new(),
        effect: e.to_string(),
        region: None,
        bound: Default::default(),
        span,
        binder: None,
        effect_args: Vec::new(),
        reserve: false,
    }
}
