//! Well-formedness of types and type arguments (W-Type, W-TypeArity, R-TypeBound) and whether a
//! type may be destroyed where it is used. A destroyable check reads a drop row, which may
//! ghost-check a drop body, so this is walk code.

use super::*;

impl<'p> Checker<'p> {
    /// W-Name at `span`: a `canon` or `reflect` (`bound`) bound of `tp` names no effect.
    fn unknown_bound_trait(&mut self, tp: &TypeParam, bound: &str, effect: &str, span: Span) {
        let msg = format!(
            "`{bound}({effect})` on `{}` names unknown effect `{effect}`",
            tp.name
        );
        self.err(Rule::Name, span, msg);
    }

    pub(super) fn check_tparams_wf(
        &mut self,
        tparams: &'p [TypeParam],
        item_caps: Option<(&str, &[CapParam])>,
        allow_region: bool,
        what: &str,
    ) {
        for (i, tp) in tparams.iter().enumerate() {
            if tp.bound.sort == ParamSort::Region {
                if !allow_region {
                    self.err(
                        Rule::Type,
                        tp.span,
                        format!("{what} cannot declare region parameter `{}`", tp.name),
                    );
                }
                continue;
            }
            if let Some((dflt, dspan)) = &tp.default {
                // A default sees only the parameters before it, which a use substitutes.
                let some = ScopeTParams::owned(tparams[..i].to_vec());
                let all = std::mem::replace(&mut self.scope.tparams, some);
                self.check_ty_wf(dflt, *dspan);
                self.resolve_written(None, Site::Effect, dflt, *dspan);
                self.scope.tparams = all;
            }
            for c in &tp.bound.canon {
                for (a, s) in &c.args {
                    self.check_ty_wf(a, *s);
                }
                let Some(e) = self.idx.effect_decl(c.effect.as_str()) else {
                    self.unknown_bound_trait(tp, "canon", &c.effect, c.span);
                    continue;
                };
                let (n, got) = (TypeParam::types(&e.tparams).count(), 1 + c.args.len());
                if self.canon_bound_args(c, &Ty::Unit, &[], AMBIENT).len() != n {
                    let (e, t) = (&c.effect, &tp.name);
                    let msg = format!(
                        "`{t}: canon({e}…)` gives `{e}` {got} type arguments, `{t}` first, but `{e}` takes {n}"
                    );
                    self.err(Rule::TypeArity, c.span, msg);
                }
            }
            for (n, s) in tp.bound.reflect.iter().flat_map(|r| &r.traits) {
                if self.idx.effect_decl(n.as_str()).is_none() {
                    self.unknown_bound_trait(tp, "reflect", n, *s);
                }
            }
            if tp.bound.copy {
                if let Some(d) = tp.bound.destr
                    && d != Destr::Forget
                {
                    self.err(
                        Rule::Kinds,
                        tp.span,
                        format!("bitcopy type parameter `{}` cannot be `{d}`", tp.name),
                    );
                }
                if tp.bound.fix {
                    self.err(
                        Rule::Kinds,
                        tp.span,
                        format!("bitcopy type parameter `{}` cannot be `fix`", tp.name),
                    );
                }
                if tp.bound.drops.as_ref().is_some_and(|ds| !ds.is_empty()) {
                    self.err(
                        Rule::Kinds,
                        tp.span,
                        format!(
                            "bitcopy type parameter `{}` has no drop glue, so its `drops` bound must be empty",
                            tp.name
                        ),
                    );
                }
            }
            // A struct's or enum's instance takes its drop row from its type arguments
            // (R-DropRow clause 2), so its type parameters take no `drops` bound.
            if tp.bound.drops.is_some() && matches!(what, "a struct" | "an enum") {
                let msg = format!(
                    "type parameter `{}` of {what} takes no `drops` bound: an instance's drop row is computed from its type arguments",
                    tp.name
                );
                self.err(Rule::TypeBound, tp.span, msg);
                continue;
            }
            if let Some(ds) = &tp.bound.drops {
                for (c, cspan) in ds {
                    match item_caps {
                        Some((item, caps)) => {
                            if !caps.iter().any(|cp| cp.name == *c) {
                                // Name the item whose row lacks the capability, and the edit (an
                                // `impl`'s bound reaches a method only where its row names it).
                                self.err(
                                    Rule::Name,
                                    *cspan,
                                    format!(
                                        "`drops {{{c}}}` on `{}` names no capability parameter of `{item}`, whose row has no `{c}`: add `{c}` to its row (`with {c}`)",
                                        tp.name
                                    ),
                                );
                            }
                        }
                        None => {
                            if !self.idx.effect_decl(c.as_str()).is_some() {
                                self.err(
                                    Rule::Name,
                                    *cspan,
                                    format!(
                                        "`drops {{{c}}}` on `{}` names unknown effect `{c}`",
                                        tp.name
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    pub(super) fn check_cap_params_wf(&mut self, caps: &[CapParam]) {
        for cp in caps {
            let Some(eff_decl) = self.idx.effect_decl(cp.effect.as_str()) else {
                self.err(
                    Rule::Name,
                    cp.span,
                    format!("unknown effect `{}`", cp.effect),
                );
                continue;
            };
            if !(eff_decl.tparams.is_empty() && cp.effect_args.is_empty()) {
                let what = format!("effect `{}`", cp.effect);
                let targs = TypeArgs::Written(&cp.effect_args);
                self.type_args_ok(None, &what, &eff_decl.tparams, targs, cp.span);
            }
            if cp.region.is_some() && !self.idx.carries_region(&cp.effect) {
                self.err(
                    Rule::Type,
                    cp.span,
                    format!(
                        "`{}` does not serve a region and its ops name no `_`, so it takes no `[region]`",
                        cp.effect
                    ),
                );
            }
        }
    }

    /// W-Name/W-Type/W-TypeArity/R-TypeBound for a written type; false when it names an
    /// unknown type, so callers can avoid mismatches that only follow from it.
    pub(super) fn check_ty_wf(&mut self, ty: &Ty, span: Span) -> bool {
        self.check_ty_wf_in(ty, None, span)
    }

    /// W-Name's message for unknown type `n`, with the type meant where `n` is Rust's name for
    /// one Weir spells otherwise (`Vec`, `string`) or differs from a built-in or declared type
    /// by case alone (`bool`, `str`, `int`, `Usize`); docs/coming-from-rust.md lists them.
    fn unknown_type(&self, n: &str) -> String {
        let rust = match n {
            "Vec" => Some("Buf"),
            "string" => Some("String"),
            _ => None,
        };
        let meant = rust.map(str::to_string).or_else(|| {
            let mut names =
                (crate::syntax::TYPE_KEYWORDS.iter().copied()).chain(self.idx.type_names());
            names
                .find(|t| *t != n && t.eq_ignore_ascii_case(n))
                .map(str::to_string)
        });
        match meant.as_deref() {
            Some("Buf") => format!(
                "unknown type `{n}`; did you mean `Buf`? Weir's growable array is `std::buf::Buf` (`use std::buf::{{Buf}};`)"
            ),
            Some(t) => format!("unknown type `{n}`; did you mean `{t}`?"),
            None => format!("unknown type `{n}`"),
        }
    }

    pub(super) fn check_ty_wf_in(&mut self, ty: &Ty, ctx: Option<&Ctx>, span: Span) -> bool {
        let keep = matches!(ty, Ty::Named(_, None, args) if !args.is_empty());
        if keep {
            let m = &mut self.wf_memo;
            if (m.stamp, m.unit) != (self.scope.tparams.stamp, self.checking) {
                m.stamp = self.scope.tparams.stamp;
                m.unit = self.checking;
                m.ok.iter_mut().for_each(FxSet::clear);
            }
            if m.ok[usize::from(ctx.is_some())].contains(ty) {
                return true;
            }
        }
        let marks = self.wf_marks.get();
        let ok = self.check_ty_wf_walk(ty, ctx, span);
        if keep && ok && self.wf_marks.get() == marks && wf_plain(ty) {
            self.wf_memo.ok[usize::from(ctx.is_some())].insert(ty.clone());
        }
        ok
    }

    fn check_ty_wf_walk(&mut self, ty: &Ty, ctx: Option<&Ctx>, span: Span) -> bool {
        self.poll_cancel();
        // A pointee (`Box`, `Ptr`, `Mutex`, …); a borrow stores nothing, a struct's or enum's
        // arguments are its type arguments, and a `fn` type's are what it is called with.
        if !matches!(
            ty,
            Ty::Borrow(..) | Ty::Named(..) | Ty::Fn(..) | Ty::Dyn(..)
        ) && let Some((_, a)) = ty.args().find(|(_, a)| Index::is_layout(a))
        {
            let a = a.clone();
            self.layout_not_stored(&a, span, &format!("`{ty}`"));
        }
        // W-Type: a brand names a binder's region, so it is written only on the owner a binder
        // holds or one behind a borrow or `Ptr`; a by-value part of a type is storage no binder
        // names (R-Owner, `Ty::stored_brands`).
        let branded = |a: &&Ty| matches!(a, Ty::Owner(_, Some(_), _));
        let stray = match ty {
            Ty::Owner(_, _, ts) => ts.iter().find(branded),
            Ty::Borrow(..) | Ty::Ptr(..) => None,
            _ => ty.args().map(|(_, a)| a).find(branded),
        };
        if let Some(a) = stray {
            let msg = format!(
                "`{a}` is branded inside `{ty}`: a brand is written only on an owner a binder holds or one behind a borrow"
            );
            self.err(Rule::Type, span, msg);
        }
        // W-Type: a `Group` is never a type argument, only an op's parameter or result, a
        // handler's field or `&Group` (R-Held clause 11).
        let grouped = match ty {
            Ty::Owner(_, _, ts) => ts.contains(&Ty::Group),
            Ty::Borrow(..) => false,
            _ => ty.args().any(|(_, a)| *a == Ty::Group),
        };
        if grouped {
            let msg = format!(
                "`{ty}` holds a `Group` as a type argument: a group is only an op's parameter or result or a handler's field, so that the `with` whose `finally` joins its tasks outlives it"
            );
            self.err(Rule::Type, span, msg);
        }
        match ty {
            Ty::Slice(..) => {
                self.err(
                    Rule::Type,
                    span,
                    "`Slice T` is unsized: write it behind `&` or `&mut`",
                );
                false
            }
            Ty::Borrow(_, t, _) if matches!(**t, Ty::Slice(..)) => {
                let Ty::Slice(elem) = &**t else {
                    return true;
                };
                self.check_ty_wf_in(elem, ctx, span)
            }
            Ty::Param(n) => {
                // By name first; the scan only where its first parameter is no type's.
                let first = tp_lookup(self.scope.tparams.tps(), n);
                if !first.is_some_and(|tp| tp.bound.sort == ParamSort::Type)
                    && !TypeParam::types(&self.scope.tparams).any(|tp| tp.name == *n)
                {
                    self.err(Rule::Name, span, self.unknown_type(n));
                    return false;
                }
                true
            }
            Ty::Named(n, h, args) => {
                let Some((tparams, homed)) = (self.idx.struct_decl(n))
                    .map(|s| (&s.tparams, self.idx.homed(n)))
                    .or_else(|| {
                        self.idx
                            .enum_decl(n)
                            .map(|e| (&e.tparams, self.idx.homed(n)))
                    })
                else {
                    self.err(Rule::Name, span, self.unknown_type(n));
                    return false;
                };
                if h.is_some() && !homed {
                    self.err(
                        Rule::Type,
                        span,
                        format!(
                            "`{}` has no home-relative fields, so it takes no region",
                            n.as_str()
                        ),
                    );
                }
                let ok = args
                    .iter()
                    .fold(true, |ok, t| self.check_ty_wf_in(t, ctx, span) & ok);
                let nt = TypeParam::types(tparams).count();
                if args.len() != nt {
                    self.err(
                        Rule::TypeArity,
                        span,
                        format!(
                            "`{}` takes {nt} type arguments, {} given",
                            n.as_str(),
                            args.len()
                        ),
                    );
                } else if ok && !args.is_empty() {
                    let what = format!("`{}`", n.as_str());
                    let targs = TypeArgs::InType(args);
                    self.type_args_ok(ctx, &what, tparams, targs, span);
                }
                ok
            }
            Ty::Atomic(t) => {
                let ok = self.check_ty_wf_in(t, ctx, span);
                if ok && !t.atomic_elem() {
                    self.err(
                        Rule::Type,
                        span,
                        format!(
                            "`Atomic[{t}]` requires an integer, `Bool` or `Ptr[r] T` element type, found `{t}`"
                        ),
                    );
                }
                ok
            }
            // R-Array: a literal or `const` length up to the byte limit, of any sized `T` but a
            // `fn` value, which has no summary to store (W-FnValue).
            Ty::Array(n, t) => {
                let ok = self.check_ty_wf_in(t, ctx, span);
                if matches!(**t, Ty::Fn(_)) {
                    let msg = format!("`{ty}` stores `fn` values: box them (`Box[r] dyn fn…`)");
                    self.err(Rule::Type, span, msg);
                    return false;
                }
                match n.value() {
                    Some(v) if i128::from(v) > BYTES_MAX => {
                        let msg = format!("`{ty}` has more than {BYTES_MAX} elements");
                        self.err(Rule::Type, span, msg);
                        false
                    }
                    _ => ok,
                }
            }
            Ty::Mutex(t) => {
                let ok = self.check_ty_wf_in(t, ctx, span);
                if ok && self.is_fix(t) {
                    self.err(
                        Rule::Type,
                        span,
                        format!("`Mutex[{t}]` requires a movable element type; `{t}` is `fix`"),
                    );
                }
                ok
            }
            Ty::Boxed(_, t)
            | Ty::Borrow(_, t, _)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Cont(t, _)
            | Ty::Queue(t, _)
            | Ty::Slots(t, _) => self.check_ty_wf_in(t, ctx, span),
            // Its regions, its capabilities' included, are the written type's (`resolve_written`).
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                if let Some(b) = &f.limit {
                    self.check_bound_names(b, span);
                    // The closure performs each op of a capability parameter's effect on what
                    // its caller supplies, from outside it: the envelope's names admit each such
                    // effect, as a bounded function's admit its declared ones (R-Residual).
                    let env = self.idx.resolve_bound(b);
                    for cp in &f.caps {
                        if !env.admits(crate::bound::Charge::Effect(&cp.effect), &self.idx) {
                            let msg = format!(
                                "this callback type declares `{}: {}`, which its envelope `{b}` excludes",
                                cp.name, cp.effect
                            );
                            self.err(Rule::Envelope, span, msg);
                        }
                    }
                }
                self.check_cap_params_wf(&f.caps);
                self.check_declared_bounds(&f.caps, unit::InsideSite::Callback);
                (f.params.iter().chain([&f.ret]))
                    .fold(true, |ok, t| self.check_ty_wf_in(t, ctx, span) & ok)
            }
            Ty::Owner(_, _, ts) => ts
                .iter()
                .fold(true, |ok, t| self.check_ty_wf_in(t, ctx, span) & ok),
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Error
            | Ty::NewQueue
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::NewSlots
            | Ty::Answer(_)
            | Ty::Fixed(_)
            | Ty::Float(_) => true,
            Ty::Simd(n, lane) | Ty::Mask(n, lane) => {
                let what = if matches!(ty, Ty::Simd(..)) {
                    "Simd"
                } else {
                    "Mask"
                };
                match n.value() {
                    Some(v) if simd::shape_ok(v, *lane) => true,
                    Some(v) => {
                        let msg = format!(
                            "`{what}[{v}] {}`: the lane count is a power of two and the vector at most {SIMD_MAX_BYTES} bytes",
                            lane.name()
                        );
                        self.err(Rule::Type, span, msg);
                        false
                    }
                    None => true,
                }
            }
        }
    }

    /// Checks type arguments `targs` written in code against `tparams` (`type_args_in`): the
    /// arguments, their regions resolved and defaults filled; `None` when their number is wrong.
    pub(super) fn check_type_args(
        &mut self,
        ctx: &Ctx,
        what: &str,
        tparams: &[TypeParam],
        targs: &[(Ty, Span)],
        supplied_caps: Option<Supplied<'_>>,
        span: Span,
    ) -> Option<Vec<Ty>> {
        let targs = TypeArgs::Written(targs);
        let args = self.type_args_in(Some(ctx), what, tparams, targs, supplied_caps, span)?;
        Some(args.into_iter().map(Cow::into_owned).collect())
    }

    /// Whether type arguments `targs` have the number `tparams` takes (`type_args_in`).
    pub(super) fn type_args_ok(
        &mut self,
        ctx: Option<&Ctx>,
        what: &str,
        tparams: &[TypeParam],
        targs: TypeArgs<'_>,
        span: Span,
    ) -> bool {
        (self.type_args_in(ctx, what, tparams, targs, None, span)).is_some()
    }

    /// Checks that type arguments `targs` satisfy `tparams` (W-TypeArity, R-TypeBound), with
    /// their regions resolved in `ctx` if given. Written arguments are checked well-formed
    /// here; arguments in a type were checked by the walk of that type (`check_ty_wf_in`), so
    /// each level of a nested generic type is checked once, not once per enclosing level.
    /// `supplied_caps`: for a `fn`/`handler` call or installation, `(param_name, CapInfo)` for
    /// each cap param, against which the arguments' drop rows are checked, and the region the
    /// callee's `_` is here, in which its `canon` bounds resolve; a struct's or enum's arguments
    /// have no drop-row bound (their instance's drop row is computed from them).
    pub(super) fn type_args_in<'t>(
        &mut self,
        ctx: Option<&Ctx>,
        what: &str,
        tparams: &[TypeParam],
        targs: TypeArgs<'t>,
        supplied_caps: Option<Supplied<'_>>,
        span: Span,
    ) -> Option<Vec<Cow<'t, Ty>>> {
        // A type's arguments are walked, and polled, before its own bound checks run here.
        self.poll_cancel();
        let non_reg = || TypeParam::types(tparams);
        let mut args: Vec<Cow<'t, Ty>> = Vec::with_capacity(targs.len());
        for i in 0..targs.len() {
            let (t, s) = (targs.ty(i), targs.at(i, span));
            if let TypeArgs::Written(_) = targs {
                self.check_ty_wf_in(t, ctx, s);
            }
            self.layout_not_stored(t, s, &format!("a type argument of {what}"));
            args.push(match ctx {
                Some(ctx) => Cow::Owned(self.written_regions(ctx, t, s)),
                None => Cow::Borrowed(t),
            });
        }
        if non_reg()
            .nth(args.len())
            .is_some_and(|tp| tp.default.is_some())
        {
            let mut full: Vec<Ty> = args.iter().map(|a| Ty::clone(a)).collect();
            fill_type_defaults(tparams, &mut full);
            args.extend(full.drain(args.len()..).map(Cow::Owned));
        }
        let n = non_reg().count();
        if args.len() != n {
            self.err(
                Rule::TypeArity,
                span,
                format!("{what} takes {n} type arguments, {} given", targs.len()),
            );
            return None;
        }
        // A `canon(E<τ̄>)` bound's `τ̄` may name the other parameters.
        let sub: Vec<(String, Ty)> = if tparams
            .iter()
            .any(|tp| tp.bound.canon.iter().any(|c| !c.args.is_empty()))
        {
            non_reg()
                .zip(&args)
                .map(|(tp, a)| (tp.name.clone(), Ty::clone(a)))
                .collect()
        } else {
            Vec::new()
        };
        for (i, (tp, arg)) in non_reg().zip(&mut args).enumerate() {
            // A parameter stands for a sized type: W-Type told of any other.
            if has_error(arg) || !arg.is_sized() {
                continue;
            }
            let at = targs.at(i, span);
            let served = supplied_caps.map_or(AMBIENT, |s| s.2);
            let misses = self.bound_misses(tp, arg, &sub, None, served);
            if let Some(reflect::Miss::Never) = misses.first() {
                self.err(Rule::TypeBound, at, misses[0].msg(tp, arg, what));
                *arg = Cow::Owned(Ty::Error);
                continue;
            }
            let arg: &Ty = arg;
            // A kind first, then the pool, then what resolves (`reflect`, `canon`).
            let (kinds, resolved): (Vec<_>, Vec<_>) =
                misses.iter().partition(|m| m.rule() == Rule::TypeBound);
            let report = |m: &reflect::Miss<'_>| {
                let surface = m.surface_msg((tp, tparams), arg, what);
                (m.rule(), m.msg(tp, arg, what), surface)
            };
            for (rule, msg, surface) in kinds.into_iter().map(report) {
                self.err_surface(rule, at, msg, surface);
            }
            self.check_targ_drops(ctx, what, (tp, arg, at), supplied_caps);
            for m in resolved {
                if let reflect::Miss::Canon(e, args, why) = m
                    && self.wants_absent(e, args, why)
                {
                    continue;
                }
                let (rule, msg, surface) = report(m);
                if rule == Rule::Canon {
                    self.err_lacking(at, msg, surface, m.root(), served);
                } else {
                    self.err_surface(rule, at, msg, surface);
                }
            }
            // A function installing `canon E<T>` at its bounded `T` reaches the handler serving
            // each instance where it is instantiated, not every one (`reach_canons`).
            for c in &tp.bound.canon {
                let args = self.canon_bound_args(c, arg, &sub, served);
                self.reach_canons(&c.effect, &args);
            }
        }
        Some(args)
    }

    /// R-TypeBound clause 6: at a call or `with`, destroying `arg` (for `tp`) needs only the
    /// capabilities supplied for `tp`'s `drops` bound; an undeclared bound is checked only for
    /// the parameters the body destroys (clause 9). A struct's or enum's arguments have none.
    fn check_targ_drops(
        &mut self,
        ctx: Option<&Ctx>,
        what: &str,
        (tp, arg, at): (&TypeParam, &Ty, Span),
        supplied_caps: Option<Supplied<'_>>,
    ) {
        let Some((supplied, destroyed, _)) = supplied_caps else {
            return;
        };
        // A function's undeclared bound constrains only what its body destroys.
        if tp.bound.drops.is_none() && destroyed.is_some_and(|d| !d.contains(&tp.name)) {
            return;
        }
        let allowed_names: Vec<&str> = match &tp.bound.drops {
            Some(ds) => ds.iter().map(|(c, _)| c.as_str()).collect(),
            None => Vec::new(),
        };
        // A bound naming no capability parameter of the callee is its declaration's W-Name,
        // which says it: its callers get no line of their own (`check_tparams_wf`).
        if (allowed_names.iter()).any(|c| !supplied.iter().any(|(n, _)| n == c)) {
            return;
        }
        let rule = if allowed_names.is_empty() {
            Rule::TypeBound
        } else {
            Rule::DropRow
        };
        let pool: Vec<CapInfo> = (supplied.iter())
            .filter(|(n, _)| allowed_names.contains(n))
            .map(|&(_, c)| self.drops_supply(c))
            .collect();
        let by = format!("`{}`'s `drops` bound on {what}", tp.name);
        let reported = self.diags.len();
        let (dr, glue) = self.destroyable_unseen(ctx, arg, &pool, (rule, at, &by));
        // An undeclared bound's failure is the callee's to fix: its surface reading names the
        // callee and the bound and row atom to write there, where the callee is the author's.
        let file = tp.span.file;
        let library = self.idx.program().library(file);
        if tp.bound.drops.is_none() && !library {
            // Every line `destroyable_unseen` reports here is `rule`, R-TypeBound at a pool.
            let t = &tp.name;
            for d in &mut self.diags[reported..] {
                if d.surface.is_none() {
                    d.surface = Some(format!(
                        "{}: {what} destroys values of `{t}` and has no `drops` bound on `{t}`; give it `Alloc` in its row (`with Alloc`) and `{t}` the bound `drops {{Alloc}}`, on it or on its `impl`, or the capability this names if it is another",
                        d.msg
                    ));
                }
            }
        }
        if let Some(ctx) = ctx {
            self.note_pool(ctx, &dr, &pool);
            // The call or `with` instantiating `tp` meets what that glue does over the pool
            // (`instantiate`, `pool_glue_met`).
            ctx.pool_glue.borrow_mut().push((arg.clone(), glue, at));
        }
    }

    /// `destroyable_by` for code that destroys a value of type `arg` as an abstract type
    /// parameter (a callee, a handler, drop glue, raw storage's reclaim), to which its glue is
    /// unseen code handed `pool` (`Unseen::Glue`, R-Unseen): so no glue it runs may do by itself
    /// what the pool's view does not admit (R-TypeBound clause 11). Returns the drop row and
    /// what that glue does over the pool (`GlueUse`: its loans and R-NoReentry pairs, which
    /// `supply_glue` judged where they are decided), for the code handing it the value to meet.
    pub(super) fn destroyable_unseen(
        &mut self,
        ctx: Option<&Ctx>,
        arg: &Ty,
        pool: &[CapInfo],
        at: (Rule, Span, &str),
    ) -> (droprow::DropRow<'p>, GlueUse) {
        self.destroyable_viewed(ctx, arg, pool, Unseen::Glue(pool).view(), at)
    }

    /// `destroyable_unseen` whose glue is held to `view`: a canonical declaration's is empty
    /// whatever its pool (R-TypeBound clause 11).
    pub(super) fn destroyable_viewed(
        &mut self,
        ctx: Option<&Ctx>,
        arg: &Ty,
        pool: &[CapInfo],
        view: unseen::Acts,
        (rule, at, by): (Rule, Span, &str),
    ) -> (droprow::DropRow<'p>, GlueUse) {
        let (dr, mut glue) = self.destroyable_by(ctx, arg, pool, (rule, at, by));
        for (g, own) in std::mem::take(&mut glue.own) {
            if let Some(act) = own.beyond(view) {
                self.err(rule, at, drops::unseen_msg(arg, &g, act, by));
            }
        }
        (dr, glue)
    }

    /// Destroying a value of type `arg` here needs only the capabilities of `pool`, which the
    /// code it is handed to may take in any order (R-DropRow clauses 9, 14–16, R-TypeBound
    /// clauses 6–7 and 10): each region it frees through a `Free` (not an owner's
    /// release) and each capability parameter of each glue it runs resolves in the pool
    /// (`supply_frees`, `supply_glue`), and each `drops` capability of a declared type
    /// parameter of this unit in `arg` is in the pool, a `Free` up to its region (`pool_holds`).
    /// Failures are `rule` at `at`, naming the pool as `by`. Returns the drop row and what the
    /// glue instances tell the destroy site.
    pub(super) fn destroyable_by(
        &mut self,
        ctx: Option<&Ctx>,
        arg: &Ty,
        pool: &[CapInfo],
        (rule, at, by): (Rule, Span, &str),
    ) -> (droprow::DropRow<'p>, GlueUse) {
        let dr = self.drop_row(arg);
        for pname in &dr.params {
            let Some(ptp) = tp_lookup(self.scope.tparams.tps(), pname).cloned() else {
                continue;
            };
            for (cname, _) in ptp.bound.drops.iter().flatten() {
                let found = match ctx {
                    Some(ctx) => (ctx.drops_bound_cap(cname)).is_some_and(|b| pool_holds(pool, b)),
                    // No unit in view: a canonical declaration's own parameter, whose atoms name
                    // effects (R-Canon clause 11), each held by a pool capability of that effect,
                    // an `Alloc` by the `Free` a `drops` bound reads it as (`drops_supply`).
                    None => pool.iter().any(|p| {
                        self.idx.includes(&p.sig.effect, cname)
                            || p.sig.role == Role::Free && self.idx.role(cname) == Role::Alloc
                    }),
                };
                if !found {
                    let msg =
                        format!("destroying `{arg}` uses `{cname}`, which {by} does not supply");
                    self.err(rule, at, msg);
                }
            }
        }
        let what = format!("destroying `{arg}`");
        let blame = droprow::Blame {
            rule,
            at,
            what: &what,
            by: Some(by),
        };
        self.supply_frees(ctx, &dr.frees, droprow::Supply::Pool(pool), blame);
        let glue = self.supply_glue(ctx, &dr.glue, droprow::Supply::Pool(pool), blame);
        (dr, glue)
    }

    /// R-TypeBound clause 10, raw stores: `what` writes its `tp`, instantiated with `arg`, into
    /// raw storage in region `r`, which reclaims what it holds with `free⟨r⟩` alone (as `Buf`'s
    /// glue does with its `Free[home]`): `arg` must be destroyable by that `Free` alone
    /// (`destroyable_by`). An undeclared parameter of this unit in `arg` is written there in turn.
    pub(super) fn check_raw_store(
        &mut self,
        ctx: &mut Ctx,
        what: &str,
        (tp, arg): (&TypeParam, &Ty),
        r: &str,
        span: Span,
    ) {
        let by = format!(
            "the `Free` serving `{r}`, all that reclaims the raw storage {what} writes its `{}` into,",
            tp.name
        );
        let pool = [self.owner_cap(Role::Free, r.to_string(), BTreeSet::new())];
        let at = (Rule::TypeBound, span, by.as_str());
        let (dr, _) = self.destroyable_unseen(Some(ctx), arg, &pool, at);
        self.note_destroyed(ctx, &dr, Some(r));
    }
}
