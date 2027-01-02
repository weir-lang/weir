//! Pass 4b: `impl` blocks. An inherent method becomes a function `T__m`, an inherent const a
//! `const`, a trait impl a handler `Tr__T` with its `canon` declaration; the bodies wait for
//! passes 5 and 7.

use super::sigs::{binders, lower_item_caps};
use super::*;
use crate::surface::lower::env::decls::Decls as EnvDecls;
use crate::syntax::Destr;

/// Lowers `impl` blocks' signatures: an inherent method is a function `T__m`, an inherent const
/// a `const` `T__N` appended to `consts`, a trait impl a handler `Tr__T` and its `canon`
/// declaration (a named impl a handler only, `= H` a `canon` declaration only); returns the
/// bodies pass 5 and 7 lower and the `canon` declarations. A named impl is registered before
/// any `= H` names it.
pub(super) fn lower_impls<'a>(
    env: &mut Env,
    sources: &SourceMap,
    impls: &[ImplDecl<'a>],
    consts: &mut Vec<Decl<'a, ast::Const>>,
) -> (
    Vec<InherentMethodTask<'a>>,
    Vec<TraitImplTask<'a>>,
    Vec<(ItemId, CanonDecl)>,
) {
    let mut inherent_tasks = Vec::new();
    let mut trait_impl_tasks = Vec::new();
    let mut canons = Vec::new();
    // Each impl's Core W handler name: `Tr__{head}`, numbered after the first with that name.
    let mut handler_names: HashMap<String, usize> = HashMap::new();

    let (aliased, rest): (Vec<_>, Vec<_>) = impls.iter().partition(|i| i.ast.alias.is_some());
    for i in rest.into_iter().chain(aliased) {
        let (fid, imp, span) = (i.file, i.ast, i.span);
        match &imp.trait_ {
            Some(_) if i.taken == [false] => {
                leave_out_trait_impl(env, i, &mut handler_names);
                continue;
            }
            None if !i.taken.contains(&true) => {
                leave_out_members(env, i);
                continue;
            }
            Some(_) | None => {}
        }
        for tp in &imp.tparams {
            env.scope.add_tparam_binder(TParamBinder {
                scope: span,
                name: tp.name.name.clone(),
                at: tp.name.span,
            });
            env.nav
                .record_decl(Target::TypeParam(tp.name.span), tp.name.span);
        }
        let impl_tp_names = TpNames::of_ast(&imp.tparams);
        // `I::X` may appear in the trait's arguments and associated types, lowered before
        // the impl's capabilities.
        env.register_bounds(&imp.tparams, span);
        unknown_impl_drops(env, imp);
        let target_ty = lower_ty(env, &imp.ty, TyScope::new(&impl_tp_names));
        let head_opt = ty_head(&ITy::from_ty(&target_ty)).map(str::to_string);
        let ty_owner = (head_opt.as_ref())
            .filter(|h| env.decls.is_struct(h) || env.decls.is_enum(h) || env.decls.is_trait(h))
            .and_then(|h| env.scope.home_file(h))
            .or_else(|| {
                // The prelude's `Option`, `Result`, `char` and `Str` have their inherent
                // methods in std (surface.md §11, decisions 4230, 4975).
                let module = PRELUDE_TYPE_MODULES
                    .iter()
                    .find(|(t, _)| head_opt.as_deref() == Some(*t))?
                    .1;
                env.scope.file_of_module(module)
            });

        match &imp.trait_ {
            None => {
                let named =
                    (imp.name.as_ref().map(|h| h.span)).or(imp.alias.as_ref().map(|h| h.span()));
                if let Some(at) = named {
                    let msg =
                        "a named impl, and an impl naming one, implement a trait: write `Tr for`";
                    env.err(SRule::Name, at, msg);
                    continue;
                }
                // Inherent impl: must be in the module of its type (`S-Coherence`, surface.md §11).
                if ty_owner != Some(fid) {
                    env.err(
                        SRule::Coherence,
                        span,
                        "inherent `impl` must be written in the module of its type",
                    );
                }
                let Some(head) = head_opt else {
                    env.err(
                        SRule::Coherence,
                        imp.ty.span,
                        "invalid target type for inherent `impl`",
                    );
                    continue;
                };
                // Each associated const is the Core W `const` `{head}__N`, numbered after the
                // methods; an `impl` with parameters has none (`assoc::expand_impls`).
                let const_ids = &i.ids[imp.methods.len()..];
                let const_taken = &i.taken[imp.methods.len()..];
                for (((pub_c, c), &id), &taken) in imp.consts.iter().zip(const_ids).zip(const_taken)
                {
                    if !imp.tparams.is_empty() {
                        break;
                    }
                    let cname = format!("{head}__{}", c.name.name);
                    if !taken {
                        env.decls.leave_out([cname]);
                        continue;
                    }
                    env.nav
                        .record_decl(Target::Item(cname.clone()), c.name.span);
                    if !env.scope.claim_item_name(&cname) {
                        let msg = format!("`{}` is declared more than once", c.name.name);
                        env.err(SRule::Name, c.name.span, msg);
                    }
                    let written =
                        c.ty.as_ref()
                            .expect("an impl's `const` is written with its type");
                    let ty = lower_ty(env, written, TyScope::new(&impl_tp_names));
                    env.decls.declare_const(cname.clone(), ty);
                    env.decls.declare_const_init(&cname, &c.init, Some(&head));
                    env.decls.declare_inherent_const(
                        head.clone(),
                        c.name.name.clone(),
                        InherentConst {
                            core: cname.clone(),
                            file: fid,
                            public: *pub_c,
                        },
                    );
                    consts.push(Decl {
                        id,
                        file: fid,
                        cname,
                        public: *pub_c,
                        test: false,
                        ast: c,
                        span: c.span,
                    });
                }
                for (((pub_m, m), &item_id), &taken) in imp.methods.iter().zip(&i.ids).zip(&i.taken)
                {
                    (env.decls).file_consumer(&head, m, *pub_m);
                    if !taken {
                        (env.decls).leave_out_member(&head, m, *pub_m);
                        continue;
                    }
                    let task = inherent_method(env, &head, &target_ty, imp, *pub_m, m, item_id);
                    inherent_tasks.push(task);
                }
            }
            Some((tr_id, tr_targs)) => {
                for w in imp.methods.iter().filter_map(|(_, m)| m.wheres.first()) {
                    let msg = "a trait impl's method takes its trait method's bounds: write the `where` on the trait";
                    env.err(SRule::Type, w.span, msg);
                }
                // Trait impl: `impl<σ̄> Tr<τ̄> for T { ... }` -> `handler Tr__T<σ̄> for Tr<T, τ̄> { ... }`
                // and `canon<σ̄'> Tr<T, τ̄> = Tr__T<σ̄>;`.
                let tr_core = env
                    .lookup_qual(fid, tr_id)
                    .unwrap_or_else(|| tr_id.name.name.clone());
                let Some(tr_sig) = env.decls.trait_sig(&tr_core).cloned() else {
                    env.unknown_qual(fid, tr_id, "trait", "");
                    continue;
                };
                let mut effect_args = vec![(target_ty.clone(), imp.ty.span)];
                let mut lowered_tr_args = Vec::new();
                for a in tr_targs {
                    let sc = TyScope::new(&impl_tp_names).with_self(Some(&target_ty));
                    let lt = lower_ty(env, a, sc);
                    effect_args.push((lt.clone(), a.span));
                    lowered_tr_args.push(lt);
                }
                // An impl `= H` takes its associated types from `H`'s, below.
                if imp.alias.is_none() {
                    let sc = TyScope::new(&impl_tp_names).with_self(Some(&target_ty));
                    let Some(assoc) = super::assoc::impl_assoc_args(env, imp, &tr_core, span, sc)
                    else {
                        continue;
                    };
                    for (t, at) in assoc {
                        lowered_tr_args.push(t.clone());
                        effect_args.push((t, at));
                    }
                }
                let item_id = i.ids[0];
                if imp.name.is_none() && imp.alias.is_none() {
                    let ids = &i.ids[1..i.ids.len() - 1 - imp.overrides.len()];
                    let head = head_opt.as_deref();
                    let at = (&tr_core, &*tr_sig, &target_ty, span);
                    inherent_tasks.extend(static_methods(env, at, imp, head, ids));
                } else if let Some(m) = generic_methods(imp).next() {
                    let msg = "a named impl, and an impl naming one, implements no method with type parameters of its own: write the method in an `impl Tr for T` of the type";
                    env.err(SRule::Type, m.name.span, msg);
                }
                // A named generic impl is canonical for no type: it is a handler only.
                if let Some(h) = &imp.name {
                    let handler_name = env.scope.mangle(fid, &h.name);
                    let caps = impl_caps(env, imp, span, &target_ty, clause_methods(imp));
                    let named = TraitImplInfo {
                        handler_name: handler_name.clone(),
                        target_ty: target_ty.clone(),
                        tparams: caps.tparams.clone(),
                        trait_args: lowered_tr_args,
                        span,
                        unwritten: false,
                    };
                    (env.decls).declare_named_impl(handler_name.clone(), tr_core.clone(), named);
                    insert_impl_handler(env, &handler_name, &tr_core, imp, effect_args, caps, span);
                    trait_impl_tasks.push(TraitImplTask {
                        item_id,
                        handler_name,
                        self_ty: target_ty,
                        imp,
                    });
                    continue;
                }
                let head = match &target_ty {
                    Ty::Param(p) if impl_tp_names.contains(p) => None,
                    t => Head::of(&ITy::from_ty(t)),
                };
                // The note names an overlapping impl of the duplicate's own file first: a
                // module's own collision is not blamed on a file that imports it, whose impl was
                // lowered earlier (a doc test's block, cli::testing::judge).
                let other = (env.decls.impls_of(&tr_core)).and_then(|impls| {
                    (impls.candidates(head.as_ref()).into_iter())
                        .filter(|other| impl_targets_overlap(&target_ty, &impl_tp_names, other))
                        .min_by_key(|other| other.span.file != span.file)
                        .map(|other| {
                            let borrowed = served_as_any_borrow(&target_ty, other).cloned();
                            (other.span, borrowed)
                        })
                });
                // Coherence module rule (surface.md §10, §11): written in the module of `Tr` or of
                // `X`; no module may hold one for a borrow every borrow's impl serves.
                let served = matches!(other, Some((_, Some(_))));
                if tr_sig.file != fid && ty_owner != Some(fid) && !served {
                    let written = (sources.text(imp.ty.span.file))
                        .and_then(|t| t.get(imp.ty.span.lo as usize..imp.ty.span.hi as usize))
                        .map_or_else(|| target_ty.to_string(), str::to_string);
                    env.err(
                        SRule::Coherence,
                        span,
                        format!(
                            "`impl {tr_id} for {written}` must be written in the module of `{tr_id}` or of `{written}`"
                        ),
                    );
                }
                if let Some((other, borrowed)) = other {
                    let mut msg = format!("duplicate `impl` of `{tr_id}` for `{target_ty}`");
                    if let Some(x) = borrowed {
                        msg.push_str(&format!(
                            ": every borrow has the `{tr_id}` of what it borrows, so write `impl {tr_id} for {x}`"
                        ));
                    }
                    let mut e = SurfaceError::new(SRule::Coherence, span, msg);
                    // Both sides of the collision: a reader, and a doc test's `error` block whose
                    // own impl is the earlier one, needs the other (cli::testing::judge).
                    if other != Span::default() {
                        e.notes
                            .push((other, "the other `impl` is here".to_string()));
                    }
                    env.report.push(e);
                    continue;
                }
                let (handler_name, handler_span, targs, tparams, canon_caps) = match &imp.alias {
                    // `impl<σ̄> Tr for X = H;`: `H` at `X`, the canonical impl (systems.md §12.5).
                    Some(h) => {
                        let ItemCaps { caps, tparams, .. } =
                            impl_caps(env, imp, span, &target_ty, std::iter::empty());
                        let Some((handler, targs)) =
                            named_impl_targs(env, fid, h, &tr_core, &target_ty)
                        else {
                            continue;
                        };
                        let named = &(env.decls.named_impl(&handler).expect("declared")).1;
                        let tys: Vec<Ty> = targs.iter().map(|(t, _)| t.clone()).collect();
                        let sub = subst_for(&named.tparams, &tys);
                        let own = named.trait_args.len() - tr_sig.assoc.len();
                        for t in &named.trait_args[own..] {
                            let t = t.subst_ty(&sub);
                            lowered_tr_args.push(t.clone());
                            effect_args.push((t, h.span()));
                        }
                        (handler, h.span(), targs, tparams, caps)
                    }
                    None => {
                        let base = format!("{tr_core}__{}", head_opt.as_deref().unwrap_or("Ty"));
                        let n = handler_names.entry(base.clone()).or_default();
                        *n += 1;
                        // A module segment never starts with a digit, so `__{n}` names no other item.
                        let handler_name = if *n == 1 {
                            base
                        } else {
                            format!("{base}__{n}")
                        };
                        // A message names the handler as its `impl` is written (decision 4537).
                        let ty = crate::syntax::SurfaceTy(&target_ty);
                        env.records
                            .local(handler_name.clone(), format!("impl {tr_id} for {ty}"));
                        let row_params = super::rows::row_params(env, &imp.tparams);
                        let assoc = env.rows.has_row(&tr_core);
                        let own = assoc.then(|| {
                            env.rows
                                .enter_impl(&mut env.decls, &handler_name, &row_params)
                        });
                        if !assoc && let Some((p, _)) = row_params.first() {
                            let msg = format!(
                                "`{p}` is bounded by a trait with an associated row, which an impl of `{tr_id}`, a trait with none, cannot name: its canonical impl is one for all rows"
                            );
                            env.err(SRule::Type, span, msg);
                        }
                        let mut caps = impl_caps(env, imp, span, &target_ty, clause_methods(imp));
                        // A handler with no clause destroys nothing: a `drops` bound the impl
                        // writes serves its methods with type parameters, functions of their own
                        // (`static_methods`), and names no capability of the handler's.
                        if clause_methods(imp).next().is_none() {
                            for tp in &mut caps.tparams {
                                tp.bound.drops = None;
                            }
                        }
                        narrow_impl_drops(&mut caps.tparams, imp, &caps.caps);
                        if let Some(own) = own {
                            if !caps.caps.iter().any(|c| c.effect == own) {
                                let mut taken: HashSet<String> =
                                    caps.caps.iter().map(|c| c.name.clone()).collect();
                                caps.caps.push(CapParam {
                                    name: choose_cap_name("row", &mut taken),
                                    effect: own.clone(),
                                    region: None,
                                    bound: BoundDecl::default(),
                                    span,
                                    binder: None,
                                    effect_args: Vec::new(),
                                    reserve: false,
                                });
                            }
                            let fixed = (caps.caps.iter())
                                .filter(|c| !env.decls.is_trait(&c.effect))
                                .filter(|c| !env.rows.is_stand_in(&c.effect))
                                .map(|c| c.effect.clone())
                                .collect();
                            let env0 = env.rows.current().rows.clone();
                            env.rows.leave();
                            env.rows.add_impl(
                                tr_core.clone(),
                                RowImpl {
                                    handler: handler_name.clone(),
                                    target: target_ty.clone(),
                                    tparams: caps.tparams.clone(),
                                    fixed: norm(fixed),
                                    params: row_params,
                                    env0,
                                    own,
                                    closure: false,
                                },
                            );
                        }
                        let (tparams, cap_params) = (caps.tparams.clone(), caps.caps.clone());
                        let targs = (TypeParam::types(&tparams))
                            .map(|tp| (Ty::Param(tp.name.clone()), tp.span))
                            .collect();
                        let (self_ty, regions) =
                            self_regions(env, &tr_core, &tr_sig, &target_ty, imp.ty.span);
                        caps.tparams.extend(regions);
                        // Its `canon` declaration's bounds are the handler's too, beside the
                        // capabilities: a body may then install a canonical impl at a type built
                        // from `T` (`Eq<Buf<T>>`, the impl's own `Eq<Tree<T>>`; R-Canon clause 5).
                        caps.tparams = canon_tparams(env, &caps.tparams, &caps.caps);
                        let mut handled = effect_args.clone();
                        handled[0].0 = self_ty.clone();
                        insert_impl_handler(env, &handler_name, &tr_core, imp, handled, caps, span);
                        trait_impl_tasks.push(TraitImplTask {
                            item_id,
                            handler_name: handler_name.clone(),
                            self_ty,
                            imp,
                        });
                        (handler_name, span, targs, tparams, cap_params)
                    }
                };
                let tparams = canon_tparams(env, &tparams, &canon_caps);
                let ids = &i.ids[i.ids.len() - 1 - imp.overrides.len()..];
                let mut overrides = Vec::new();
                for (m, &item_id) in imp.overrides.iter().zip(ids) {
                    let provided = format!("{tr_core}__{}", m.name.name);
                    let by = format!("{handler_name}__{}", m.name.name);
                    if env.decls.fn_sig(&provided).is_none() {
                        // Nothing the program writes names it (`materialise`).
                        env.decls.leave_out([by]);
                        continue;
                    }
                    if !env.scope.claim_item_name(&by) {
                        let msg = format!("method `{}` is declared more than once", m.name.name);
                        env.err(SRule::Name, m.name.span, msg);
                    }
                    env.nav.record_decl(Target::Item(by.clone()), m.name.span);
                    // `Option::m`, as an inherent method's; of a type with no name, `m`.
                    let shown = match &target_ty {
                        Ty::Named(n, ..) => {
                            let head = Ty::Named(n.clone(), None, Vec::new());
                            format!("{}::{}", crate::syntax::SurfaceTy(&head), m.name.name)
                        }
                        _ => m.name.name.to_string(),
                    };
                    env.records.local(by.clone(), shown);
                    let served = (&tparams[..], &effect_args[..]);
                    let (sig, self_ty) = override_sig(env, &provided, m, imp, served, &by);
                    env.decls.declare_fn(by.clone(), Arc::new(sig));
                    inherent_tasks.push(InherentMethodTask {
                        item_id,
                        file: fid,
                        core_name: by.clone(),
                        self_ty,
                        method: m,
                        provided: true,
                    });
                    overrides.push(Override {
                        provided,
                        by,
                        span: m.name.span,
                    });
                }
                canons.push((
                    *i.ids.last().expect("collect allocates the canon's id"),
                    CanonDecl {
                        tparams: tparams.clone(),
                        effect: tr_core.clone(),
                        effect_span: tr_id.span(),
                        effect_args,
                        handler: handler_name.clone(),
                        handler_span,
                        targs,
                        overrides,
                        span,
                    },
                ));
                env.decls.impls_mut(tr_core).push(TraitImplInfo {
                    handler_name,
                    target_ty,
                    tparams,
                    trait_args: lowered_tr_args,
                    span,
                    unwritten: false,
                });
            }
        }
    }
    (inherent_tasks, trait_impl_tasks, canons)
}

/// Each trait impl of `impls`, left out for an error of its own, by its trait effect and its
/// target without arguments (`Absent::impls`); what its head reports was reported with it.
pub(super) fn absent_impls(env: &mut Env, impls: &[(FileId, ast::Impl)]) -> Vec<(String, Ty)> {
    let reported = env.report.mark();
    let mut out = Vec::new();
    for (file, imp) in impls {
        let Some((tr, _)) = &imp.trait_ else {
            continue;
        };
        let Some(tr_core) = env.lookup_qual(*file, tr) else {
            continue;
        };
        let tps = TpNames::of_ast(&imp.tparams);
        let target = lower_ty(env, &imp.ty, TyScope::new(&tps));
        out.push((tr_core, target.erase_args()));
    }
    env.report.rollback(reported);
    out
}

/// `Clone` and its named impl for a `copy` type, `std::clone`'s.
pub(super) const CLONE: &str = "Clone__std__clone";
const COPY_CLONE: &str = "CopyClone__std__clone";

/// `canon Clone<X> = CopyClone<X>;` for each struct and enum of `d` declared `copy` that no
/// impl of `Clone` names (surface.md §10), registered as a written impl is, with its item's span: a
/// generic one where its type arguments are `copy`. None for a type `CopyClone` does not admit
/// (`copies_write`), nor where the program takes no `CopyClone`.
pub(super) fn copy_clones(env: &mut Env, d: &Decls<'_>) -> Vec<(Span, CanonDecl)> {
    if env.decls.named_impl(COPY_CLONE).is_none() {
        return Vec::new();
    }
    let structs = (d.structs.iter()).map(|s| (s.span, &s.cname, &s.ast.name, &s.ast.attrs));
    let enums = (d.enums.iter()).map(|e| (e.span, &e.cname, &e.ast.name, &e.ast.attrs));
    let mut out = Vec::new();
    for (item, cname, name, attrs) in structs.chain(enums) {
        if !TypeAttrs::of(attrs).copy {
            continue;
        }
        let head = Head::Named(cname.clone());
        let written = (env.decls.impls_of(CLONE))
            .is_some_and(|impls| !impls.candidates(Some(&head)).is_empty());
        let (tparams, held) = named_parts(&env.decls, cname).expect("declared");
        let mut writes = Writes {
            decls: &env.decls,
            seen: FxSet::default(),
        };
        if written || (held.iter()).any(|t| writes.walk(t, false)) {
            continue;
        }
        let mut tparams = tparams.to_vec();
        for tp in &mut tparams {
            // `copy` is `forget`, movable and without glue: what the declaration admits beyond
            // that (`T: linear`, `T: fix`) is no bound a `copy` parameter writes.
            let bound = &mut tp.bound;
            bound.copy = true;
            bound.fix = false;
            bound.drops = None;
            bound.destr = bound.destr.filter(|d| *d == Destr::Forget);
            bound.span.get_or_insert(tp.span);
        }
        let home = env.decls.is_homed(cname).then_some(AMBIENT);
        let ty = super::super::closure::Closure::self_ty(cname, &tparams, home, None);
        env.decls.impls_mut(CLONE.to_string()).push(TraitImplInfo {
            handler_name: COPY_CLONE.to_string(),
            target_ty: ty.clone(),
            tparams: tparams.clone(),
            trait_args: Vec::new(),
            span: name.span,
            unwritten: true,
        });
        let canon = CanonDecl {
            tparams,
            effect: CLONE.to_string(),
            effect_span: name.span,
            effect_args: vec![(ty.clone(), name.span)],
            handler: COPY_CLONE.to_string(),
            handler_span: name.span,
            targs: vec![(ty, name.span)],
            overrides: Vec::new(),
            span: name.span,
        };
        out.push((item, canon));
    }
    out
}

/// The type parameters of struct or enum `name` and the types its values hold.
fn named_parts<'e>(decls: &'e EnvDecls, name: &str) -> Option<(&'e [TypeParam], Vec<&'e Ty>)> {
    if let Some(s) = decls.struct_decl(name) {
        return Some((&s.tparams, s.fields.iter().map(|f| &f.ty).collect()));
    }
    let e = decls.enum_decl(name)?;
    let held = (e.variants.iter()).flat_map(|v| v.fields.iter().map(|(t, _)| t));
    Some((&e.tparams, held.collect()))
}

/// Whether copies of a value write one storage, which `T: copy` admits no type of (R-TypeBound
/// clause 8), as the checker's `copies_write` answers: it reaches an `&mut` or a region handle.
struct Writes<'e> {
    decls: &'e EnvDecls,
    /// The instances entered, each with whether it was behind a shared borrow.
    seen: FxSet<(Ty, bool)>,
}

impl Writes<'_> {
    /// `frozen`: `t` is behind a shared borrow, where an `&mut` is read as an `&` and only a
    /// `Mutex` that can be handed a borrow to keep is written.
    fn walk(&mut self, t: &Ty, frozen: bool) -> bool {
        match t {
            crate::syntax::region_handle_ty!() => true,
            Ty::Borrow(Mutability::Mut, t, _) => !frozen || self.walk(t, true),
            Ty::Borrow(Mutability::Shared, t, _) => self.walk(t, true),
            Ty::Mutex(t) => frozen && may_borrow(self.decls, t) || self.walk(t, false),
            Ty::Boxed(_, t) | Ty::Array(_, t) | Ty::Slice(t) => self.walk(t, frozen),
            Ty::Named(..) => {
                self.enter(t, frozen) && held(self.decls, t).iter().any(|t| self.walk(t, frozen))
            }
            crate::syntax::scalar_ty!()
            | Ty::Param(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }

    /// Whether instance `t` is met for the first time, among at most `INSTANCES`.
    fn enter(&mut self, t: &Ty, frozen: bool) -> bool {
        self.seen.len() < INSTANCES && self.seen.insert((t.clone(), frozen))
    }
}

/// Whether a value of type `t`, or of one its type parameters take, may hold a borrow.
pub(in crate::surface::lower) fn may_borrow(decls: &EnvDecls, t: &Ty) -> bool {
    fn holds(decls: &EnvDecls, t: &Ty, seen: &mut FxSet<Ty>) -> bool {
        match t {
            Ty::Borrow(..) | Ty::Param(_) | Ty::Dyn(..) | Ty::Fn(_) => true,
            Ty::Named(..) => {
                seen.len() < INSTANCES
                    && seen.insert(t.clone())
                    && held(decls, t).iter().any(|t| holds(decls, t, seen))
            }
            _ => t.args().any(|(_, a)| holds(decls, a, seen)),
        }
    }
    holds(decls, t, &mut FxSet::default())
}

/// The types a value of named type `t` holds, at its arguments.
fn held(decls: &EnvDecls, t: &Ty) -> Vec<Ty> {
    let Ty::Named(n, _, args) = t else {
        return Vec::new();
    };
    let Some((tparams, held)) = named_parts(decls, n) else {
        return Vec::new();
    };
    let sub = subst_for(tparams, args);
    held.into_iter().map(|t| t.subst_ty(&sub)).collect()
}

/// The instances `Writes` enters at most: more only where a type's use is expansive, which
/// W-Type refuses (clause 13).
const INSTANCES: usize = 1000;

/// Records what trait impl `i`, which the declaration passes do not take (`materialise`), would
/// declare: its handler's name, numbered as lowering numbers it so that the impls after it keep
/// theirs, and the functions its methods with type parameters are, with their receivers.
fn leave_out_trait_impl(env: &mut Env, i: &ImplDecl, handler_names: &mut HashMap<String, usize>) {
    let (fid, imp) = (i.file, i.ast);
    let Some((tr_id, _)) = &imp.trait_ else {
        return;
    };
    let head = written_head(env, imp);
    if let Some(h) = &head {
        for m in generic_methods(imp) {
            let core = format!("{h}__{}", m.name.name);
            env.decls.leave_out_method(core);
        }
    }
    if let Some(h) = &imp.name {
        env.decls.leave_out([env.scope.mangle(fid, &h.name)]);
        return;
    }
    let Some(tr_core) = (imp.alias.is_none())
        .then(|| env.lookup_qual(fid, tr_id))
        .flatten()
    else {
        return;
    };
    let base = format!("{tr_core}__{}", head.as_deref().unwrap_or("Ty"));
    let n = handler_names.entry(base.clone()).or_default();
    *n += 1;
    env.decls.leave_out([match *n {
        1 => base,
        n => format!("{base}__{n}"),
    }]);
}

/// Records the methods and consts of inherent impl `i`, none of which the declaration passes
/// take (`materialise`).
fn leave_out_members(env: &mut Env, i: &ImplDecl) {
    let imp = i.ast;
    let Some(head) = written_head(env, imp) else {
        return;
    };
    for (public, m) in &imp.methods {
        (env.decls).file_consumer(&head, m, *public);
        (env.decls).leave_out_member(&head, m, *public);
    }
    if imp.tparams.is_empty() {
        env.decls.leave_out(
            imp.consts
                .iter()
                .map(|(_, c)| format!("{head}__{}", c.name.name)),
        );
    }
}

/// Each `_` of `t` made a region parameter of its own (`__s0`, `__s1`, …), with those
/// parameters, declared at `span`.
pub(super) fn own_regions(t: &Ty, span: Span) -> (Ty, Vec<TypeParam>) {
    let n = std::cell::Cell::new(0usize);
    let next = |r: &str| match r == AMBIENT {
        true => format!("__s{}", n.replace(n.get() + 1)),
        false => r.to_string(),
    };
    let renamed = t.map_regions(&next);
    let params = (0..n.get())
        .map(|i| TypeParam {
            name: format!("__s{i}"),
            bound: TypeBoundDecl {
                sort: ParamSort::Region,
                span: Some(span),
                ..TypeBoundDecl::default()
            },
            default: None,
            span,
        })
        .collect();
    (renamed, params)
}

/// The head `ty_head` gives the target of `imp`, an impl the declaration passes do not take: a
/// named type's resolved by its path alone, whose lowering would ask after every name std
/// declares (`lower_ty`), any other type's as lowered.
fn written_head(env: &mut Env, imp: &ast::Impl) -> Option<String> {
    match &imp.ty.kind {
        ast::TyKind::Named { path, .. } => {
            let param =
                matches!(&path[..], [one] if imp.tparams.iter().any(|t| t.name.name == one.name));
            (!param)
                .then(|| env.resolve_item_path(path))
                .flatten()
                .map(|i| i.name)
        }
        _ => {
            let tps = TpNames::of_ast(&imp.tparams);
            let ty = lower_ty(env, &imp.ty, TyScope::new(&tps));
            ty_head(&ITy::from_ty(&ty)).map(str::to_string)
        }
    }
}

/// A canonical impl's `Self` with each region it names, elided or written, made a region
/// parameter of the impl's handler of its own (`__s0`, `__s1`, …), and those parameters, where
/// core.md R-Canon clause 8 needs them: resolution binds a region `Self` names twice, or the
/// `_` that the trait's row capabilities serve or its methods' other types name, so an
/// instance with other regions there would not resolve. Only for a trait whose methods read
/// `Self` alone: one that makes, consumes or writes a `Self` (`&mut self`) keeps `_`, so
/// that the handler is region-bound where the row serves `_` (clause 8: the installation's
/// row capabilities then serve the instance's region, and a method may grow `self`), and
/// Core W's R-Canon reports an installation it does not resolve at. Elsewhere `Self` stays as
/// written, so its parts pass to helpers typed in `_`.
fn self_regions(
    env: &Env,
    tr_core: &str,
    tr_sig: &TraitSig,
    target: &Ty,
    span: Span,
) -> (Ty, Vec<TypeParam>) {
    fn owned_self(t: &Ty) -> bool {
        match t {
            Ty::Borrow(..) => false,
            Ty::Param(p) => p == "Self_",
            _ => t.args().any(|(_, a)| owned_self(a)),
        }
    }
    let ops = env.decls.effect(tr_core).map_or(&[][..], |e| &e.ops[..]);
    let mut rs = Vec::new();
    target.regions(&mut rs);
    let twice = (rs.iter().enumerate()).any(|(i, r)| rs[..i].contains(r));
    let mut sig = Vec::new();
    for o in ops {
        o.params.iter().for_each(|p| p.ty.regions(&mut sig));
        o.ret.regions(&mut sig);
    }
    let ambient = rs.iter().any(|r| r == AMBIENT)
        && (!tr_sig.row.is_empty() || sig.iter().any(|r| r == AMBIENT));
    let makes =
        (ops.iter()).any(|o| owned_self(&o.ret) || o.params.iter().any(|p| owned_self(&p.ty)));
    let writes = |t: &Ty| matches!(t, Ty::Borrow(Mutability::Mut, s, _) if owned_self(s));
    let grows = !tr_sig.row.is_empty()
        && !twice
        && !sig.iter().any(|r| r == AMBIENT)
        && (ops.iter()).any(|o| o.params.iter().any(|p| writes(&p.ty)));
    if makes || grows || (!twice && !ambient) {
        return (target.clone(), Vec::new());
    }
    let n = std::cell::Cell::new(0usize);
    let renamed = target.map_regions(&|_| {
        let i = n.get();
        n.set(i + 1);
        format!("__s{i}")
    });
    let params = (0..n.get())
        .map(|i| TypeParam {
            name: format!("__s{i}"),
            bound: TypeBoundDecl {
                sort: ParamSort::Region,
                span: Some(span),
                ..TypeBoundDecl::default()
            },
            default: None,
            span,
        })
        .collect();
    (renamed, params)
}

/// An impl's methods with type parameters of their own: no op of its trait (`complete_trait`).
pub(super) fn generic_methods(imp: &ast::Impl) -> impl Iterator<Item = &ast::Fn> {
    (imp.methods.iter().map(|(_, m)| m)).filter(|m| !m.tparams.is_empty())
}

/// A trait impl's methods that are clauses of its handler: those without type parameters.
pub(super) fn clause_methods(imp: &ast::Impl) -> impl Iterator<Item = &ast::Fn> {
    (imp.methods.iter().map(|(_, m)| m)).filter(|m| m.tparams.is_empty())
}

/// Method `m` of `imp` as the function `{head}__{m}` of its target type `target_ty` (surface.md
/// §10): its signature lowered and registered as `head`'s method, its body a task.
fn inherent_method<'a>(
    env: &mut Env,
    head: &str,
    target_ty: &Ty,
    imp: &ast::Impl,
    public: bool,
    m: &'a ast::Fn,
    item_id: ItemId,
) -> InherentMethodTask<'a> {
    let fid = m.name.span.file;
    let core_fn = format!("{head}__{}", m.name.name);
    env.nav
        .record_decl(Target::Item(core_fn.clone()), m.name.span);
    if !env.scope.claim_item_name(&core_fn) {
        env.err(
            SRule::Name,
            m.name.span,
            format!("method `{}` is declared more than once", m.name.name),
        );
    }
    let mut combined_tps = imp.tparams.clone();
    combined_tps.extend(m.tparams.clone());
    let scope = Span {
        hi: m.body.span.hi,
        ..m.name.span
    };
    let params = super::rows::row_params(env, &combined_tps);
    env.rows.enter_fn(&mut env.decls, &core_fn, &params);
    let mut sig = lower_fn_sig(
        env,
        m,
        &combined_tps,
        Some(target_ty),
        public,
        &core_fn,
        [scope, m.name.span, m.body.span],
    );
    narrow_impl_drops(&mut sig.tparams, imp, &sig.caps);
    env.rows.leave();
    env.decls.declare_inherent_method(
        head.to_string(),
        m.name.name.clone(),
        InherentMethod {
            core_fn: core_fn.clone(),
            recv: m.recv.map(|r| r.kind),
            type_tparams: TpNames::of_ast(&imp.tparams).len(),
            method_tparams: TpNames::of_ast(&m.tparams).len(),
            file: fid,
            public,
        },
    );
    env.decls.declare_fn(core_fn.clone(), Arc::new(sig));
    InherentMethodTask {
        item_id,
        file: fid,
        core_name: core_fn,
        self_ty: target_ty.clone(),
        method: m,
        provided: false,
    }
}

/// Reports each bare atom of a `drops` bound `imp` writes on its type parameters that names no
/// effect and no capability binder of one of its methods' rows: `S-Name`, once at the atom, as
/// on a `struct`'s parameter. `narrow_impl_drops` would drop such an atom from every method,
/// its misspelling accepted. A qualified atom (`m::E`, `I::E`) is resolved, and reported, where
/// each method's bounds are lowered (`lower_bounds`).
fn unknown_impl_drops(env: &mut Env, imp: &ast::Impl) {
    let binders: HashSet<&str> = (imp.methods.iter())
        .flat_map(|(_, m)| m.row.iter().filter_map(|ra| ra.name.as_ref()))
        .map(|n| n.name.as_str())
        .collect();
    for tp in &imp.tparams {
        let ast::TParamKind::Type(bounds) = &tp.kind else {
            continue;
        };
        for b in bounds {
            let ast::TBound::Drops(atoms, _) = b else {
                continue;
            };
            for a in atoms.iter().filter(|a| a.module.is_empty()) {
                let file = a.name.span.file;
                if !binders.contains(a.name.name.as_str())
                    && env.resolve_effect_atom_in(file, a).is_none()
                {
                    env.unknown_qual(file, a, "effect", " in `drops`");
                }
            }
        }
    }
}

/// Narrows the `drops` bounds `imp` writes on its type parameters, as copied onto one of its
/// items (a method, or a trait impl's handler) whose capabilities are `caps`, to the atoms naming
/// one of them, a bound left empty becoming unwritten (surface.md §10): an atom the item's row
/// cannot supply is never usable in it. The item's own type parameters' bounds are its author's.
fn narrow_impl_drops(tparams: &mut [TypeParam], imp: &ast::Impl, caps: &[CapParam]) {
    let of_impl = |tp: &TypeParam| imp.tparams.iter().any(|p| p.name.name == tp.name);
    for tp in tparams.iter_mut().filter(|tp| of_impl(tp)) {
        if let Some(ds) = &mut tp.bound.drops
            && !ds.is_empty()
        {
            ds.retain(|(c, _)| caps.iter().any(|k| k.name == *c));
            if ds.is_empty() {
                tp.bound.drops = None;
            }
        }
    }
}

/// The methods with type parameters of trait impl `imp` of `tr` (`of`) for `target_ty` (at `span`),
/// each the function of its target type its trait's method declares (`StaticMethodSig`),
/// called on the type (`Stack::from_iter(it)`) as an inherent method is, with ids `ids`.
/// `S-Name` for one the trait does not declare or the impl leaves out, `S-Type` for one whose
/// shape differs from the trait's, `S-Coherence` for a target with no head type to hold it.
fn static_methods<'a>(
    env: &mut Env,
    (of, tr, target_ty, span): (&String, &TraitSig, &Ty, Span),
    imp: &'a ast::Impl,
    head: Option<&str>,
    ids: &[ItemId],
) -> Vec<InherentMethodTask<'a>> {
    let trn = &tr.surface_name;
    for sm in &tr.statics {
        if !generic_methods(imp).any(|m| m.name.name == sm.name) {
            let msg = format!(
                "this impl of `{trn}` lacks `{}`, a method of `{trn}` with type parameters",
                sm.name
            );
            env.err(SRule::Name, span, msg);
        }
    }
    let mut out = Vec::new();
    for (m, &item_id) in generic_methods(imp).zip(ids) {
        let Some(sm) = tr.statics.iter().find(|s| s.name == m.name.name) else {
            let msg = format!(
                "`{trn}` declares no method `{}` with type parameters: an impl's method takes the type parameters its trait's method declares",
                m.name.name
            );
            env.err(SRule::Name, m.name.span, msg);
            continue;
        };
        let recv = m.recv.map(|r| r.kind);
        if (sm.tparams, sm.params, sm.recv) != (m.tparams.len(), m.params.len(), recv) {
            let msg = format!(
                "`{}` of `{trn}` takes {} type parameters, {} parameters and {} receiver: its impl takes the same",
                m.name.name,
                sm.tparams,
                sm.params,
                if sm.recv.is_some() { "a" } else { "no" }
            );
            env.err(SRule::Type, m.name.span, msg);
        }
        let Some(head) = head else {
            let msg = "a method with type parameters is a function of the impl's type, which needs a struct, enum or built-in type to name it by";
            env.err(SRule::Coherence, m.name.span, msg);
            continue;
        };
        let task = inherent_method(env, head, target_ty, imp, true, m, item_id);
        (env.records).trait_method(
            format!("{head}__{}", m.name.name),
            of.clone(),
            sm.row.clone(),
        );
        out.push(task);
    }
    out
}

/// The capability parameters and type parameters of `imp`'s handler: the rows of `methods`
/// (identical bare atoms once), then one per trait bound of its type parameters.
fn impl_caps<'m>(
    env: &mut Env,
    imp: &ast::Impl,
    span: Span,
    target_ty: &Ty,
    methods: impl Iterator<Item = &'m ast::Fn>,
) -> ItemCaps {
    let mut combined_row: Vec<ast::RowAtom> = Vec::new();
    let methods: Vec<&ast::Fn> = methods.collect();
    for w in methods.iter().filter_map(|m| m.limit.as_ref()) {
        refuse_within(env, w, RowSite::TraitImpl);
    }
    // A bare atom an earlier method already wrote is the impl's one capability: atoms compare
    // by what they name, their spans being each method's own. Within one method a repeat
    // stays for `lower_row` to refuse.
    let bare_key = |ra: &ast::RowAtom| {
        let bare = ra.name.is_none()
            && ra.targs.is_empty()
            && ra.region.is_none()
            && ra.bound.is_empty()
            && !ra.reserve;
        bare.then(|| ra.atom.to_string())
    };
    for m in &methods {
        let earlier = combined_row.len();
        for ra in &m.row {
            let dup = bare_key(ra).is_some_and(|k| {
                combined_row[..earlier]
                    .iter()
                    .any(|e| bare_key(e).as_ref() == Some(&k))
            });
            if !dup {
                combined_row.push(ra.clone());
            }
        }
    }
    lower_item_caps(
        env,
        &combined_row,
        &imp.tparams,
        &[],
        span,
        Some(target_ty),
        binders(&imp.tparams, std::iter::empty()),
        RowSite::TraitImpl,
    )
}

/// Registers the handler an impl of trait `tr_core` lowers to: each clause at its op's kind.
fn insert_impl_handler(
    env: &mut Env,
    handler_name: &str,
    tr_core: &str,
    imp: &ast::Impl,
    effect_args: Vec<(Ty, Span)>,
    caps: ItemCaps,
    span: Span,
) {
    let ops = env.decls.effect(tr_core).map_or(&[][..], |ed| &ed.ops[..]);
    let op_ix = first_index(ops, |o| &o.name);
    let clause_kinds = clause_methods(imp)
        .map(|m| {
            let declared = op_ix.get(m.name.name.as_str()).map(|&i| &ops[i]);
            (m.name.name.clone(), declared.map_or(Kind::Tail, |o| o.kind))
        })
        .collect();
    env.decls.declare_handler(
        handler_name.to_string(),
        Arc::new(HandlerSig {
            name: handler_name.to_string(),
            tparams: caps.tparams,
            caps: caps.caps,
            fields: Vec::new(),
            effect: tr_core.to_string(),
            effect_args,
            attrs: HandlerAttrs::default(),
            foreign: None,
            finally_cap: None,
            span,
            clause_kinds,
            forwarded: Default::default(),
            answer: HandlerAnswer::Open,
        }),
    );
}

/// A `canon` declaration's type parameters: the impl's, each trait bound `T: Tr<τ̄>` (a
/// capability parameter of `Tr<T, τ̄>` in `caps`) written as Core W's `T: canon(Tr<τ̄>)`.
fn canon_tparams(env: &Env, tparams: &[TypeParam], caps: &[CapParam]) -> Vec<TypeParam> {
    let mut out = tparams.to_vec();
    for c in caps.iter().filter(|c| env.decls.is_trait(&c.effect)) {
        let Some((Ty::Param(p), _)) = c.effect_args.first() else {
            continue;
        };
        if let Some(tp) = out.iter_mut().find(|tp| tp.name == *p) {
            tp.bound.canon.push(CanonBound {
                effect: c.effect.clone(),
                args: c.effect_args[1..].to_vec(),
                span: c.span,
            });
            tp.bound.span.get_or_insert(tp.span);
        }
    }
    out
}

/// `H` of `impl Tr for X = H;`: its Core W name and its type arguments at `X`, matching the
/// named impl's target against `X`; `S-Name` when `H` is no named impl of `Tr`, `S-Type` when
/// its target has no instance `X`.
fn named_impl_targs(
    env: &mut Env,
    file: FileId,
    h: &ast::QualName,
    tr_core: &str,
    target: &Ty,
) -> Option<(String, Vec<(Ty, Span)>)> {
    let found = env.lookup_qual(file, h);
    let named = (found.as_ref()).and_then(|core| env.decls.named_impl(core));
    let Some((_, named)) = named.filter(|(tr, _)| tr == tr_core).cloned() else {
        let trait_name = env
            .decls
            .trait_sig(tr_core)
            .map_or(tr_core, |t| &t.surface_name);
        let msg = format!("`{h}` is no named impl of `{trait_name}`");
        env.err(SRule::Name, h.span(), msg);
        return None;
    };
    let mut sub = Vec::new();
    if !crate::check::match_pattern(&named.target_ty, target, &named.tparams, &mut sub) {
        let msg = format!(
            "`{h}` implements its trait for `{}`, of which `{target}` is no instance",
            named.target_ty
        );
        env.err(SRule::Type, h.span(), msg);
        return None;
    }
    let targs: Vec<(Ty, Span)> = TypeParam::types(&named.tparams)
        .map(|p| {
            let t = (sub.iter().find(|(n, _)| *n == p.name)).map_or(Ty::Error, |(_, t)| t.clone());
            (t, h.span())
        })
        .collect();
    let at: Vec<Ty> = targs.iter().map(|(t, _)| t.clone()).collect();
    env.check_reflect_vis(&named.tparams, &at, h.span());
    Some((named.handler_name, targs))
}

/// Whether `target` and `other`, a duplicate's two targets, are `&X` and `&T` of any `T`: the
/// borrowed type `X`, whose impl serves its borrows through the other.
fn served_as_any_borrow<'t>(target: &'t Ty, other: &TraitImplInfo) -> Option<&'t Ty> {
    let (Ty::Borrow(Mutability::Shared, x, _), Ty::Borrow(Mutability::Shared, t, _)) =
        (target, &other.target_ty)
    else {
        return None;
    };
    let any =
        matches!(&**t, Ty::Param(p) if TypeParam::types(&other.tparams).any(|tp| tp.name == *p));
    (any && !matches!(**x, Ty::Param(_))).then_some(x)
}

/// Whether one type is an instance of both `target` (of an impl over type parameters `tps`) and
/// `other`'s target, regions aside and each parameter a sized type: the two impls overlap
/// (`S-Coherence`).
fn impl_targets_overlap(target: &Ty, tps: &[String], other: &TraitImplInfo) -> bool {
    if *target == other.target_ty {
        return true;
    }
    // An erroneous or empty target unifies with every type; it overlaps only itself.
    if [target, &other.target_ty]
        .iter()
        .any(|t| matches!(t, Ty::Error | Ty::Never))
    {
        return false;
    }
    let mut infer = InferTable::new();
    let mut fresh = |tp: &String| (tp.clone(), infer.fresh_var(Span::default(), false));
    let own: Vec<(String, ITy)> = tps.iter().map(&mut fresh).collect();
    let others: Vec<(String, ITy)> = TypeParam::types(&other.tparams)
        .map(|tp| fresh(&tp.name))
        .collect();
    let a = subst_ty_to_ity(target, &own);
    let b = subst_ty_to_ity(&other.target_ty, &others);
    infer.unify_up_to_regions(&a, &b)
        && (own.iter().chain(&others)).all(|(_, t)| infer.shallow_resolve(t).is_sized())
}
