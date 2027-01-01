//! Pass 4: the signatures of functions, provided methods, externs, handlers and effect-generic
//! templates, with the capabilities, type parameters and fact constants an item declares, and a
//! header's committed signature (`header_sig`).

use super::super::pattern::{self, Pat};
use super::super::unused::BinderId;
use super::*;
use crate::syntax::{ExternLink, FactConst, FactTerm, StaticStore};

/// The effects `atoms` (an extern's row) name in `file`; an `S-Name` for each naming none.
fn lower_extern_row(
    env: &mut Env,
    file: FileId,
    atoms: &[ast::QualName],
    name: &ast::Ident,
) -> Vec<String> {
    let mut out = Vec::new();
    for at in atoms {
        match env.resolve_row_atom_in(file, at) {
            Some(eff) => out.push(eff),
            None if env.resolve_bound_in(file, at).is_some() => {
                let msg = crate::surface::EXTERN_TAKES_NO_LIMIT;
                env.err(SRule::Name, at.span(), msg);
            }
            None => {
                let why = env.qual_why(file, at);
                let msg = format!("extern `{}` names unknown effect `{at}`{why}", name.name);
                env.err(SRule::Name, at.span(), msg);
            }
        }
    }
    out
}

/// An extern's declaration, its body empty until pass 7 lowers it.
pub(super) fn lower_extern_sig(env: &mut Env, d: &Decl<'_, ast::Extern>) -> ExternDecl {
    let x = d.ast;
    let names = param_names(env, &x.params);
    let rename = |n: &str| core_param_name(&names, n);
    let mut params = Vec::new();
    for (p, core) in x.params.iter().zip(&names) {
        let pty = match &p.ty {
            Some(t) => lower_ty(
                env,
                t,
                TyScope::new(&TpNames::default()).with_values(&rename),
            ),
            None => Ty::Error,
        };
        env.nav.record_decl(Target::Local(p.name.span), p.name.span);
        params.push(Param {
            name: core.1.clone(),
            ty: pty,
            held: false,
            keep: false,
            group: None,
            mutable: false,
            out: p.out,
            span: p.span,
            ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
        });
    }
    let (ret, ret_span) = match &x.ret {
        Some(r) => (
            lower_ty(
                env,
                r,
                TyScope::new(&TpNames::default()).with_values(&rename),
            ),
            r.span,
        ),
        None => (Ty::Unit, d.span),
    };
    // Naming storage asserts nothing: an access is the `unsafe` block's that makes it.
    if let Some(ast::Storage { thread, external }) = x.storage {
        let store = StaticStore {
            thread,
            external,
            sym: x.link.clone(),
        };
        return ExternDecl::of_static(d.cname.clone(), store, ret, ret_span, d.span);
    }
    // A declared row, `link`'s `{}` included, is a trust assertion (R-NoAmbient clause 1).
    if x.row.is_some() || x.link.is_some() {
        env.gate_unsafe(x.name.span, "an extern's declared row");
    }
    // A bare `link` declares the row `{}`; a row before it is an authority extern's (W-Link).
    let row = match &x.row {
        Some(atoms) => Some(lower_extern_row(env, d.file, atoms, &x.name)),
        None => x.link.as_ref().map(|_| Vec::new()),
    };
    ExternDecl {
        abi: x.abi,
        name: d.cname.clone(),
        params,
        ret,
        ret_span,
        row,
        link: match &x.through {
            Some(p) => Some(ExternLink::Pointer(rename(&p.name))),
            None => x.link.clone().map(ExternLink::Symbol),
        },
        body: (x.body.as_ref()).map(|b| crate::syntax::Block {
            stmts: Vec::new(),
            tail: None,
            span: b.span,
            end: b.end,
            id: Default::default(),
        }),
        span: d.span,
    }
}

/// `S-Name` for each `where X: bounds` the parser left (it joins those naming a type parameter
/// of the item to its bounds, surface.md §10): `X` is no type parameter of the item.
fn unbound_wheres(env: &mut Env, tps: &[ast::TParam], wheres: &[ast::WherePred]) {
    for w in wheres.iter().filter(|w| w.name.is_none()) {
        let o = &w.owner.name;
        let msg = match tps.iter().find(|tp| tp.name.name == *o).map(|tp| &tp.kind) {
            Some(ast::TParamKind::Region) => {
                format!("`{o}` is a region: a `where` bounds only a type parameter")
            }
            Some(ast::TParamKind::Type(_)) => {
                format!(
                    "`{o}` is a parameter of the enclosing `impl`: bound it in the `impl`'s list"
                )
            }
            None => format!(
                "`{o}` is no type parameter of this item: a `where {o}: …` bounds one of its own"
            ),
        };
        env.err(SRule::Name, w.owner.span, msg);
    }
}

/// Lowers row `row`, type parameters `tps` (scoped over `scope`) and `where` predicates `wheres`
/// of an item whose other binders are `taken`; `site` the item's kind of row.
#[allow(clippy::too_many_arguments)]
pub(super) fn lower_item_caps(
    env: &mut Env,
    row: &[ast::RowAtom],
    tps: &[ast::TParam],
    wheres: &[ast::WherePred],
    scope: Span,
    self_ty: Option<&Ty>,
    mut taken: HashSet<String>,
    site: RowSite,
) -> ItemCaps {
    unbound_wheres(env, tps, wheres);
    let names = TpNames::of_ast(tps);
    let (mut caps, atom_to_caps) = lower_row(
        env,
        row,
        TyScope::new(&names).with_self(self_ty),
        &mut taken,
        site,
    );
    let mut trait_caps = Vec::new();
    let mut tparams = lower_tparams_full(
        env,
        tps,
        scope,
        Some(&atom_to_caps),
        Some((&mut trait_caps, &mut taken)),
        self_ty,
    );
    let bound_site = BoundSite {
        scope,
        tp_names: &names,
        atom_to_caps: Some(&atom_to_caps),
        self_ty,
    };
    let mut where_caps = Some((&mut trait_caps, &mut taken));
    super::assoc::lower_wheres(env, wheres, &mut tparams, bound_site, &mut where_caps);
    // A bound on a trait with a row, written or associated, is `canon`, no capability
    // (surface.md §10).
    trait_caps.retain(|c| {
        let rowful = (env.decls.trait_sig(&c.effect)).is_some_and(|t| t.rowful());
        let at = match c.effect_args.first() {
            Some((Ty::Param(p), _)) if rowful => tparams.iter_mut().find(|tp| tp.name == *p),
            _ => None,
        };
        let Some(tp) = at else { return true };
        tp.bound.canon.push(CanonBound {
            effect: c.effect.clone(),
            args: c.effect_args[1..].to_vec(),
            span: c.span,
        });
        tp.bound.span.get_or_insert(tp.span);
        false
    });
    caps.extend(trait_caps);
    ItemCaps {
        caps,
        tparams,
        atom_to_caps,
    }
}

/// The names `tps` and `others` bind: what a generated capability name must avoid.
pub(super) fn binders<'a>(
    tps: &[ast::TParam],
    others: impl Iterator<Item = &'a ast::Ident>,
) -> HashSet<String> {
    (tps.iter().map(|tp| tp.name.name.clone()))
        .chain(others.map(|id| id.name.clone()))
        .collect()
}

pub(super) fn lower_handler_sig(env: &mut Env, d: &Decl<'_, ast::Handler>) -> HandlerSig {
    let h = d.ast;
    if let Some(w) = &h.within {
        refuse_within(env, w, RowSite::Handler);
    }
    let tps = TpNames::of_ast(&h.tparams);
    let taken = binders(&h.tparams, h.fields.iter().map(|p| &p.name));
    let ItemCaps {
        caps,
        tparams,
        atom_to_caps,
        ..
    } = lower_item_caps(
        env,
        &h.row,
        &h.tparams,
        &[],
        d.span,
        None,
        taken,
        RowSite::Handler,
    );
    let mut fields = Vec::new();
    for p in &h.fields {
        let pty = match &p.ty {
            Some(t) => lower_ty(env, t, TyScope::new(&tps)),
            None => Ty::Error,
        };
        env.nav.record_decl(
            Target::Field(d.cname.clone(), p.name.name.clone()),
            p.name.span,
        );
        fields.push(Param {
            name: p.name.name.clone(),
            ty: pty,
            held: false,
            keep: false,
            group: None,
            mutable: p.mutable,
            out: p.out,
            span: p.span,
            ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
        });
    }
    let effect = env
        .resolve_effect_atom_in(d.file, &h.effect)
        .or_else(|| {
            let other = env.lookup_qual(d.file, &h.effect)?;
            env.decls.named_row(&other).is_none().then_some(other)
        })
        .unwrap_or_else(|| {
            env.unknown_qual(d.file, &h.effect, "effect", "");
            h.effect.name.name.clone()
        });
    let effect_args: Vec<(Ty, Span)> = (h.effect_args.iter())
        .map(|t| (lower_ty(env, t, TyScope::new(&tps)), t.span))
        .collect();
    let answer = match &h.answer {
        Some(t) => HandlerAnswer::Declared(lower_ty(env, t, TyScope::new(&tps))),
        None => HandlerAnswer::Open,
    };
    let mut attrs = handler_attrs(&h.attrs, h.serves.as_ref());
    if let Some(reg_from) = &mut attrs.region_from
        && let Some(first) = atom_to_caps.get(reg_from).and_then(|cs| cs.first())
    {
        *reg_from = first.clone();
    }
    // `finally[c]` shadows a capability `c` of the row, which its body may still take by effect.
    let finally_cap = (h.finally.as_ref())
        .and_then(|fin| fin.cap.as_ref())
        .map(|c| choose_cap_name(&c.name, &mut caps.iter().map(|c| c.name.clone()).collect()));
    let given = effect_args.iter().map(|(t, _)| t.clone()).collect();
    let site = forward::Site {
        effect: &effect,
        args: &env.decls.effect_args(&effect, given),
        caps: &caps,
    };
    let forwarded = forward::forwards(env, h, &site);
    let ops = env.decls.effect(&effect).map_or(&[][..], |ed| &ed.ops[..]);
    let op_ix = first_index(ops, |o| &o.name);
    let passed = (forwarded.ops.iter()).map(|n| (n.clone(), ops[op_ix[n.as_str()]].kind));
    let clause_kinds = (h.clauses.iter())
        .map(|cl| {
            let declared = op_ix.get(cl.op.name.as_str()).map(|&i| &ops[i]);
            let dflt = declared.map_or(Kind::Tail, |o| o.kind);
            (cl.op.name.clone(), cl.kind.map_or(dflt, |(k, _)| k))
        })
        .chain(passed)
        .collect();
    HandlerSig {
        name: d.cname.clone(),
        tparams,
        caps,
        fields,
        effect,
        effect_args,
        attrs,
        foreign: handler_foreign(&h.attrs),
        finally_cap,
        span: d.span,
        clause_kinds,
        forwarded,
        answer,
    }
}

/// Registers effect-generic handler `t` (surface.md §3): reports each restriction it breaks,
/// lowers the row its instances copy (a handler's row, `E`'s atom aside) and, when it keeps
/// them, the signature of its generic function `f`, `H__each`, whose row has `E`'s atom as a
/// capability of `Forward<A, R>`. Returns the function's Core W name.
pub(super) fn register_template(
    env: &mut Env,
    t: &Decl<'_, ast::Handler>,
    f: Option<&ast::Fn>,
) -> String {
    let h = t.ast;
    if let Some(w) = &h.within {
        refuse_within(env, w, RowSite::Handler);
    }
    let e = h.effect_param.as_deref().expect("a template");
    let mut valid = generic::check_template(env, h);
    let each = env.scope.mangle(t.file, &format!("{}__each", h.name.name));
    env.scope.claim_item_name(&each);
    let e_atom = h.row.iter().find(|a| generic::names_param(a, e));
    let others: Vec<ast::RowAtom> = (h.row.iter())
        .filter(|a| !generic::names_param(a, e))
        .cloned()
        .collect();
    // The row is lowered twice, as the instances' and as the generic function's: an error in it
    // is reported by the first, and the second is not lowered.
    let before = env.report.mark();
    let ItemCaps { caps, .. } = lower_item_caps(
        env,
        &others,
        &[],
        &[],
        t.span,
        None,
        HashSet::new(),
        RowSite::Handler,
    );
    valid &= env.report.clean_since(before);
    let base = e_atom.and_then(|a| a.name.as_ref()).unwrap_or(e);
    let mut taken: HashSet<String> = caps.iter().map(|c| c.name.clone()).collect();
    let cap = choose_cap_name(&base.name, &mut taken);
    let at = e_atom.map_or(0, |a| caps.iter().filter(|c| c.span.lo < a.span.lo).count());
    match (f, e_atom, generic::generic_clause(h)) {
        (Some(f), Some(a), Some(cl)) if valid => {
            let before = env.report.mark();
            let mut sig = lower_fn_sig(env, f, &f.tparams, None, false, &each, [cl.span; 3]);
            let written = |t: Option<&ast::Ty>| t.map_or(cl.span, |t| t.span);
            valid = env.report.clean_since(before)
                && generic::check_op_param(
                    env,
                    &sig.params[0].ty,
                    written(cl.params[0].ty.as_ref()),
                );
            if valid {
                let mut taken: HashSet<String> = (sig.caps.iter().map(|c| c.name.clone()))
                    .chain(sig.tparams.iter().map(|tp| tp.name.clone()))
                    .chain(sig.params.iter().map(|p| p.name.clone()))
                    .collect();
                let name = choose_cap_name(&base.name, &mut taken);
                let args = [
                    (sig.params[1].ty.clone(), written(cl.params[1].ty.as_ref())),
                    (sig.ret.clone(), written(cl.ret.as_ref())),
                ];
                let fwd = generic::forward_cap(env, a, name, args);
                sig.caps.insert(at.min(sig.caps.len()), fwd);
                env.decls.declare_fn(each.clone(), Arc::new(sig));
            }
        }
        _ => valid = false,
    }
    let template = Template {
        surface: h.name.name.clone(),
        valid,
        each: each.clone(),
        caps,
        at,
        cap,
        bound: e_atom.map(|a| a.bound.clone()).unwrap_or_default(),
        attrs: handler_attrs(&h.attrs, None),
    };
    env.decls
        .declare_template(t.cname.clone(), Arc::new(template));
    env.records.generated_item(GeneratedItem {
        core: each.clone(),
        template: t.cname.clone(),
        of: None,
    });
    each
}

fn recv_ty(kind: ast::RecvKind, self_ty: &Ty) -> Ty {
    match kind {
        ast::RecvKind::Value => self_ty.clone(),
        ast::RecvKind::Shared => Ty::Borrow(Mutability::Shared, Box::new(self_ty.clone()), None),
        ast::RecvKind::Mut => Ty::Borrow(Mutability::Mut, Box::new(self_ty.clone()), None),
    }
}

/// The Core W parameter of a method's `self` receiver.
pub(super) fn self_param(recv: &ast::Recv, self_ty: &Ty) -> Param {
    Param {
        name: SELF_PARAM.to_string(),
        ty: recv_ty(recv.kind, self_ty),
        held: false,
        keep: false,
        group: None,
        mutable: false,
        out: false,
        span: recv.span,
        ty_span: recv.span,
    }
}

/// The signature of provided method `m` of trait `tr_core` (declared `t`), the generic function
/// `core_fn`: its type parameters `Self_`, the trait's, its associated types, then `m`'s own;
/// its capabilities `m`'s row, its bounds', and last the trait's own capability `Tr<Self_, …>`,
/// whose row is a trait bound's (decision 3862).
pub(super) fn provided_sig(
    env: &mut Env,
    tr_core: &str,
    t: &ast::Trait,
    m: &ast::Fn,
    public: bool,
    core_fn: &str,
    self_ty: &Ty,
) -> (FnSig, ProvidedMethod) {
    let own: Vec<ast::TParam> = (t.tparams.iter())
        .map(|tp| ast::TParam {
            kind: match &tp.kind {
                ast::TParamKind::Type(bs) => ast::TParamKind::Type(
                    (bs.iter())
                        .filter(|b| !matches!(b, ast::TBound::Trait(..)))
                        .cloned()
                        .collect(),
                ),
                ast::TParamKind::Region => ast::TParamKind::Region,
            },
            ..tp.clone()
        })
        .collect();
    let mut tps = own.clone();
    tps.extend(m.tparams.iter().cloned());
    let scope = Span {
        lo: m.name.span.lo,
        hi: m.body.span.hi,
        ..m.name.span
    };
    let mut sig = lower_fn_sig(
        env,
        m,
        &tps,
        Some(self_ty),
        public,
        core_fn,
        [scope, m.name.span, m.body.span],
    );
    let tsig = (env.decls.trait_sig(tr_core).expect("declared")).clone();
    // The trait's parameters are named as its effect's: `Self_`, its own, its associated types.
    let trait_params: Vec<TypeParam> = (tsig.tparams.iter())
        .filter(|tp| tp.name == "Self_" || tsig.assoc.contains(&tp.name))
        .cloned()
        .collect();
    let (self_param, assoc_params) = trait_params.split_at(1);
    // `where Self::X: …` left its bound on a parameter named `X` after the others (`lower_wheres`).
    let (bounded, rest): (Vec<TypeParam>, Vec<TypeParam>) =
        (sig.tparams.drain(own.len()..)).partition(|tp| tsig.assoc.contains(&tp.name));
    let mut tparams = self_param.to_vec();
    tparams.append(&mut sig.tparams);
    tparams.extend(assoc_params.iter().map(|x| {
        (bounded.iter().find(|b| b.name == x.name)).map_or_else(|| x.clone(), |b| b.clone())
    }));
    tparams.extend(rest);
    sig.tparams = tparams;
    let mut taken: HashSet<String> = (sig.caps.iter().map(|c| c.name.clone()))
        .chain(sig.params.iter().map(|p| p.name.clone()))
        .chain(sig.tparams.iter().map(|tp| tp.name.clone()))
        .collect();
    let effect_args: Vec<(Ty, Span)> = TypeParam::types(&tsig.tparams)
        .map(|tp| (Ty::Param(tp.name.clone()), m.name.span))
        .collect();
    // `Self: Tr` with an associated row is `canon`, as a function's rowful bound is (§10).
    if tsig.assoc_row.is_some() {
        let self_tp = &mut sig.tparams[0];
        self_tp.bound.canon.push(crate::syntax::CanonBound {
            effect: tr_core.to_string(),
            args: effect_args[1..].to_vec(),
            span: m.name.span,
        });
        self_tp.bound.span.get_or_insert(self_tp.span);
    } else {
        let row: Option<Vec<_>> = (tsig.clause_row.as_ref()).map(|r| {
            r.iter()
                .cloned()
                .map(crate::syntax::BoundRowAtom::Name)
                .collect()
        });
        sig.caps.push(CapParam {
            name: choose_cap_name(&tsig.surface_name, &mut taken),
            effect: tr_core.to_string(),
            region: None,
            bound: BoundDecl {
                span: row.is_some().then_some(m.name.span),
                row,
                ..BoundDecl::default()
            },
            span: m.name.span,
            binder: None,
            effect_args,
            reserve: false,
        });
    }
    let provided = ProvidedMethod {
        trait_: tr_core.to_string(),
        core_fn: core_fn.to_string(),
        recv: m.recv.map(|r| r.kind),
        trait_tparams: TypeParam::types(&tsig.tparams).count(),
        method_tparams: m
            .tparams
            .iter()
            .filter(|tp| matches!(tp.kind, ast::TParamKind::Type(_)))
            .count(),
    };
    (sig, provided)
}

/// The signature of method `m` of impl `imp`, written for provided method `provided` of its
/// trait, and what `Self` is in it: function `by`, generic in the impl's parameters (as its
/// `canon` declaration's, `tparams`, bounds and all), each region of `Self` and `m`'s own. Its
/// capabilities, facts and limit are the provided method's where the impl serves `effect_args`,
/// and so is each type it writes that differs from the provided method's in regions alone; what
/// differs else is R-Override's.
pub(super) fn override_sig(
    env: &mut Env,
    provided: &str,
    m: &ast::Fn,
    imp: &ast::Impl,
    (tparams, effect_args): (&[TypeParam], &[(Ty, Span)]),
    by: &str,
) -> (FnSig, Ty) {
    let of = (env.decls.fn_sig(provided).expect("declared")).clone();
    let at = m.name.span;
    let (self_ty, regions) = super::impls::own_regions(&effect_args[0].0, at);
    let own: Vec<ast::TParam> = (imp.tparams.iter())
        .map(|tp| ast::TParam {
            kind: match &tp.kind {
                ast::TParamKind::Type(bs) => ast::TParamKind::Type(
                    (bs.iter())
                        .filter(|b| !matches!(b, ast::TBound::Trait(..)))
                        .cloned()
                        .collect(),
                ),
                ast::TParamKind::Region => ast::TParamKind::Region,
            },
            ..tp.clone()
        })
        .collect();
    let mut tps = own.clone();
    tps.extend(m.tparams.iter().cloned());
    let scope = Span {
        lo: at.lo,
        hi: m.body.span.hi,
        ..at
    };
    if let Some(w) = &m.limit {
        refuse_within(env, w, RowSite::TraitImpl);
    }
    let spans = [scope, at, m.body.span];
    let mut sig = lower_fn_sig(env, m, &tps, Some(&self_ty), of.public, by, spans);
    let rest = sig.tparams.split_off(own.len().min(sig.tparams.len()));
    // The provided method's parameters here: the trait's, then its own by place.
    let theirs = TypeParam::types(&of.tparams).map(|p| p.name.clone());
    let served = [self_ty.clone()].into_iter();
    let served = served.chain(effect_args[1..].iter().map(|(t, _)| t.clone()));
    let mine = TypeParam::types(&rest).map(|p| Ty::Param(p.name.clone()));
    let sub: Vec<(String, Ty)> = theirs.zip(served.chain(mine)).collect();
    let mut caps: Vec<CapParam> = (of.caps.iter())
        .map(|c| CapParam {
            effect_args: (c.effect_args.iter())
                .map(|(t, _)| (t.subst_ty(&sub), at))
                .collect(),
            span: at,
            ..c.clone()
        })
        .collect();
    // One the provided method does not perform stays, for R-Override to refuse where written.
    let more = |c: &CapParam| !of.caps.iter().any(|x| x.effect == c.effect);
    caps.extend(sig.caps.into_iter().filter(more));
    sig.caps = caps;
    let theirs = |t: &Ty, got: &mut Ty| {
        let want = t.subst_ty(&sub);
        if want.eq_up_to_regions(got) {
            *got = want;
        }
    };
    for (p, q) in of.params.iter().zip(&mut sig.params) {
        theirs(&p.ty, &mut q.ty);
    }
    theirs(&of.ret, &mut sig.ret);
    sig.tparams = regions;
    sig.tparams.extend(tparams.iter().cloned());
    sig.tparams.extend(rest);
    sig.requires.clone_from(&of.requires);
    sig.ensures.clone_from(&of.ensures);
    sig.limit.clone_from(&of.limit);
    (sig, self_ty)
}

/// Lowers the signature of function or inherent method `f` named `name`: its row, its type
/// parameters `tps`, its parameters (a receiver of `self_ty` first) and its return. `scope` is
/// the type parameters' scope, `at` stands for an unwritten return or bound, `span` is the sig's.
pub(super) fn lower_fn_sig(
    env: &mut Env,
    f: &ast::Fn,
    tps: &[ast::TParam],
    self_ty: Option<&Ty>,
    public: bool,
    name: &str,
    [scope, at, span]: [Span; 3],
) -> FnSig {
    let tp_names = TpNames::of_ast(tps);
    let taken = binders(tps, f.params.iter().map(|p| &p.name));
    let slot = LimitSlot {
        within: f.limit.as_ref().map(|w| w.expr.span),
        portable: None,
        paren_ret: (f.ret.as_ref()).filter(|_| f.ret_ends_fn).map(|r| r.span),
    };
    let ItemCaps { caps, tparams, .. } = lower_item_caps(
        env,
        &f.row,
        tps,
        &f.wheres,
        scope,
        self_ty,
        taken,
        RowSite::Fn(slot),
    );
    let names = param_names(env, &f.params);
    // A method's `requires`, `ensures` and result origins name its receiver `self`, Core W's
    // `__self`.
    let rename = |n: &str| match n {
        "self" if f.recv.is_some() => SELF_PARAM.to_string(),
        n => core_param_name(&names, n),
    };
    let sc = TyScope::new(&tp_names)
        .with_self(self_ty)
        .with_values(&rename);
    let mut params = Vec::new();
    if let (Some(recv), Some(st)) = (&f.recv, self_ty) {
        params.push(self_param(recv, st));
    }
    for (p, core) in f.params.iter().zip(&names) {
        let ty = match &p.ty {
            Some(t) => lower_ty(env, t, sc),
            None => Ty::Error,
        };
        params.push(Param {
            name: core.1.clone(),
            ty,
            held: false,
            keep: false,
            group: None,
            mutable: false,
            out: p.out,
            span: p.span,
            ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
        });
    }
    let (ret, ret_span) = match &f.ret {
        Some(r) => (lower_ty(env, r, sc), r.span),
        None => (Ty::Unit, at),
    };
    let limit = (f.limit.as_ref()).map(|w| lower_bound_expr(env, &w.expr));
    let limit_span = f.limit.as_ref().map_or(at, |w| w.expr.span);
    let value = |env: &mut Env, id: &ast::Ident| {
        if let Some(p) = f.params.iter().find(|p| p.name.name == id.name) {
            env.nav.record_use(id.span, Target::Local(p.name.span));
        }
        rename(&id.name)
    };
    let param = |n: &str| f.params.iter().any(|p| p.name.name == n);
    let requires = lower_facts(env, &f.requires, &value);
    let ensures = lower_ensures(env, &f.ensures, (&value, &param), &ret);
    FnSig {
        public,
        name: name.to_string(),
        export: f.export.clone(),
        tparams,
        caps,
        params,
        ret,
        ret_span,
        limit,
        limit_span,
        requires,
        ensures,
        span,
    }
}

/// What names the root of a fact term's place in Core W: a parameter's Core name (`self`'s
/// `__self`), or a field's own.
pub(super) type ValueName<'a> = &'a dyn Fn(&mut Env, &ast::Ident) -> String;

/// The binder a destructuring guard's payload takes in Core W, whose `V(x) =>` binds one name;
/// messages show it as `payload`.
const PAYLOAD: &str = "__payload";

/// Facts `facts` (a `requires` or an `invariant`) as Core W writes them.
pub(super) fn lower_facts(
    env: &mut Env,
    facts: &[ast::Fact],
    value: ValueName<'_>,
) -> Vec<crate::syntax::Require> {
    (facts.iter())
        .map(|f| lower_fact(env, f, value, None))
        .collect()
}

/// Result facts as Core W writes them for a signature returning `ret`, its parameters' places
/// named by `value` and its parameters those `param` holds: one atom per fact of a chain, under
/// the chain's guard, its variant by its Core name and each name its pattern binds by the field
/// path to it from the binder (R-EnsureFact clause 1). A guard or an atom reported here is left
/// out.
pub(super) fn lower_ensures(
    env: &mut Env,
    chains: &[ast::EnsureChain],
    (value, param): (ValueName<'_>, &dyn Fn(&str) -> bool),
    ret: &Ty,
) -> Vec<crate::syntax::Ensure> {
    let mut out = Vec::new();
    for ch in chains {
        let Some(g) = &ch.guard else {
            for f in &ch.facts {
                let fact = lower_fact(env, f, value, None);
                out.push(crate::syntax::Ensure { guard: None, fact });
            }
            continue;
        };
        let Some((variant, p)) = guard_payload(env, g, ret) else {
            continue;
        };
        let ty = payload_ty(env, ret, &variant);
        let reported = env.report.mark();
        let mut errors = Vec::new();
        let pat = pattern::resolve(env, p, None, Some(&ty), &mut errors);
        let mut names = Vec::new();
        if errors.is_empty() && env.report.clean_since(reported) {
            guard_names(
                env,
                &pat,
                (&ty, p.span()),
                &mut Vec::new(),
                &mut names,
                &mut errors,
            );
        }
        if !errors.is_empty() || !env.report.clean_since(reported) {
            for (rule, at, msg) in errors {
                env.err(rule, at, msg);
            }
            continue;
        }
        // A guard's name no atom reads is an unused binder (design decision 91), its pattern's
        // shape read as a `match` arm's is (a shorthand field's fix is `x: _x`); one a fact's
        // constant part writes is S-Name's alone.
        env.uses.shape(p);
        let spoken: Vec<&str> = (ch.facts.iter())
            .flat_map(|f| [&f.lhs, &f.rhs])
            .flat_map(|t| &t.consts)
            .filter_map(|(_, k)| match k {
                ast::TermConst::Unreachable(id) => Some(id.name.as_str()),
                _ => None,
            })
            .collect();
        for n in &mut names {
            env.nav.record_decl(Target::Local(n.id.span), n.id.span);
            let judged = env.uses.judged(n.id.span.file) && !n.id.name.starts_with('_');
            n.bound = judged.then(|| env.uses.bind(n.id.span));
            let written = spoken.contains(&n.id.name.as_str())
                || (ch.facts.iter()).any(|f| env.uses.spoken_in(f.span).any(|w| w == n.id.name));
            if let (Some(b), true) = (n.bound, written) {
                env.uses.read(b);
            }
        }
        // Core W refuses a binder naming a parameter or `result` (R-EnsureFact clause 1), so a
        // pattern binding one is given that name to be refused there.
        let binder = match p {
            ast::Pattern::Binder(id) => id.name.clone(),
            _ => match (names.iter()).find(|n| n.id.name == "result" || param(&n.id.name)) {
                Some(n) => n.id.name.clone(),
                None => {
                    env.records
                        .local(PAYLOAD.to_string(), "payload".to_string());
                    PAYLOAD.to_string()
                }
            },
        };
        let guard = crate::syntax::PayloadGuard { variant, binder };
        for f in &ch.facts {
            let mark = env.report.mark();
            let fact = lower_fact(env, f, value, Some((&guard.binder, &names)));
            if env.report.clean_since(mark) {
                let guard = Some(guard.clone());
                out.push(crate::syntax::Ensure { guard, fact });
            }
        }
    }
    out
}

/// Guard `V(p)`'s or `V { f: p }`'s variant, by its Core name when it is one of `ret`'s, and its
/// payload pattern `p`. `None`, reported, for a guard of other than one payload pattern, or in
/// another form than the variant is declared in.
fn guard_payload<'p>(
    env: &mut Env,
    g: &'p ast::Pattern,
    ret: &Ty,
) -> Option<(String, &'p ast::Pattern)> {
    let (path, span, given): (_, _, Vec<(Option<&ast::Ident>, &ast::Pattern)>) = match g {
        ast::Pattern::Variant {
            path,
            args: Some(args),
            span,
        } => (path, *span, args.iter().map(|p| (None, p)).collect()),
        ast::Pattern::Struct {
            path, fields, span, ..
        } => {
            let given = fields.iter().map(|(f, p)| (Some(f), p)).collect();
            (path, *span, given)
        }
        _ => {
            let msg =
                "a guard is `V(p) =>` or `V { f: p } =>`: a variant and its payload's pattern";
            env.err(SRule::Parse, g.span(), msg);
            return None;
        }
    };
    let v = path.last().expect("a variant pattern names its variant");
    // The guard names a variant of the result's enum as a pattern would, by its surface
    // name: a module's variants have mangled Core names.
    let core = match ret {
        Ty::Named(en, _, _) => env.decls.variant_core(en, &v.name),
        _ => None,
    };
    let core = core.map_or_else(|| v.name.clone(), str::to_string);
    let names: Vec<String> = (env.decls.variant(&core))
        .and_then(|(en, i)| Some(env.decls.enum_decl(en)?.variants.get(*i)?.names.clone()))
        .unwrap_or_default();
    let ([(field, p)], 0 | 1) = (given.as_slice(), names.len()) else {
        let msg = format!(
            "a guard binds the one payload of its variant, and `{}` {} {}: a variant of more than one payload takes no guard (R-EnsureFact clause 1); return a tuple or a struct as its one payload",
            v.name,
            if names.len() > 1 {
                "has"
            } else {
                "is written with"
            },
            names.len().max(given.len()),
        );
        env.err(SRule::Type, span, msg);
        return None;
    };
    let msg = match (field, names.first()) {
        (None, None) => return Some((core, p)),
        (Some(f), Some(n)) if f.name == *n => {
            env.nav
                .record_use(f.span, Target::Field(core.clone(), n.clone()));
            return Some((core, p));
        }
        (Some(f), Some(_)) => format!("variant `{}` has no field `{}`", v.name, f.name),
        (None, Some(n)) => format!(
            "variant `{0}` names its field, so its guard does: `{0} {{ {n} }} =>`",
            v.name
        ),
        (Some(_), None) => format!(
            "variant `{0}` has its field by position: its guard is `{0}(…) =>`",
            v.name
        ),
    };
    env.err(SRule::Name, field.map_or(span, |f| f.span), msg);
    None
}

/// The one payload's type of variant `v` (a Core name) of `ret`, at `ret`'s type arguments;
/// `Error` where there is none, which Core W reports (R-EnsureFact clause 1).
fn payload_ty(env: &Env, ret: &Ty, v: &str) -> ITy {
    let Ty::Named(en, _, args) = ret else {
        return ITy::Error;
    };
    let Some(decl) = env.decls.enum_decl(en) else {
        return ITy::Error;
    };
    let fields = (env.decls.variant_index(en, v)).map(|i| &decl.variants[i].fields[..]);
    let Some([(t, _)]) = fields else {
        return ITy::Error;
    };
    let args: Vec<ITy> = args.iter().map(ITy::from_ty).collect();
    subst_ty_to_ity(t, &subst_for(&decl.tparams, &args))
}

/// A name a guard's payload pattern binds: where, the fields from the payload to it, its type,
/// and its binder's id when its file is judged (`unused::Uses`).
struct GuardName<'p> {
    id: &'p ast::Ident,
    path: Vec<String>,
    ty: ITy,
    bound: Option<BinderId>,
}

/// The names resolved guard payload pattern `p` binds, matched against `ty` at the fields
/// `path` (`at` where `p` gives no span): the type errors a `let` of the pattern reports, and
/// an `S-Match` at a pattern that is no name, `_`, `x @ p`, tuple or struct pattern.
fn guard_names<'p>(
    env: &Env,
    p: &'p Pat,
    (ty, at): (&ITy, Span),
    path: &mut Vec<String>,
    out: &mut Vec<GuardName<'p>>,
    errors: &mut Vec<(SRule, Span, String)>,
) {
    let mut ty = ty;
    while let ITy::Borrow(_, inner, _) = ty {
        ty = inner;
    }
    let mut bind = |id| {
        out.push(GuardName {
            id,
            path: path.clone(),
            ty: ty.clone(),
            bound: None,
        })
    };
    match p {
        Pat::Any(None) => {}
        Pat::Any(Some(id)) => bind(id),
        Pat::At(id, p) => {
            bind(id);
            guard_names(env, p, (ty, at), path, out, errors);
        }
        Pat::Struct {
            st,
            written,
            span,
            fields,
            args,
        } => {
            let tys: Vec<ITy> = match ty {
                ITy::Named(n, _, targs) if n == st => {
                    let decl = env.decls.struct_decl(st).expect("a resolved struct");
                    let sub = subst_for(&decl.tparams, targs);
                    (decl.fields.iter())
                        .map(|f| subst_ty_to_ity(&f.ty, &sub))
                        .collect()
                }
                ITy::Error | ITy::Var(_) => vec![ITy::Error; args.len()],
                other => {
                    let msg = format!("a `{written}` pattern where `{other}` is matched");
                    errors.push((SRule::Type, *span, msg));
                    return;
                }
            };
            for ((f, a), t) in fields.iter().zip(args).zip(&tys) {
                path.push(f.clone());
                guard_names(env, a, (t, *span), path, out, errors);
                path.pop();
            }
        }
        Pat::Array { span, .. } | Pat::Slice { span, .. } => {
            let msg = "a guard reads the payload's fields, and an array's elements are none: bind the array by a name";
            errors.push((SRule::Match, *span, msg.to_string()));
        }
        Pat::Ctor { .. }
        | Pat::Int { .. }
        | Pat::Char { .. }
        | Pat::Bool(..)
        | Pat::Str { .. }
        | Pat::Or(_) => {
            let msg = "this guard pattern may not match the payload: a guard binds the whole payload, as a `let` does, by names, `_`, `x @ p`, tuples and struct patterns of them";
            errors.push((SRule::Match, p.span().unwrap_or(at), msg.to_string()));
        }
    }
}

/// Fact `f` as Core W writes it, under the guard binding `payload` with its names, if any.
fn lower_fact(
    env: &mut Env,
    f: &ast::Fact,
    value: ValueName<'_>,
    payload: Option<(&str, &[GuardName<'_>])>,
) -> crate::syntax::Require {
    crate::syntax::Require {
        lhs: lower_term(env, &f.lhs, value, payload),
        op: f.op,
        rhs: lower_term(env, &f.rhs, value, payload),
        span: f.span,
    }
}

/// Term `t` as Core W writes it: its place from a root `value` names, `result`, or a guard's
/// name by its path from the payload binder, and each `const` by its Core name (W-Const clause
/// 3). A guard's name read alone that is no integer is `S-Type`; a path that is no `const`, and
/// a name no constant reads, `S-Name`.
fn lower_term(
    env: &mut Env,
    t: &ast::Term,
    value: ValueName<'_>,
    payload: Option<(&str, &[GuardName<'_>])>,
) -> FactTerm {
    let path = match &t.place {
        None => Vec::new(),
        Some(p) => {
            let mut path = match &p.root {
                ast::PlaceRoot::Value(id) => vec![value(env, id)],
                ast::PlaceRoot::Result(_) => vec!["result".to_string()],
                ast::PlaceRoot::Payload(id) => {
                    let (binder, names) = payload.expect("a payload name has its guard");
                    let n = (names.iter())
                        .find(|n| n.id.name == id.name)
                        .expect("a guard's names are its pattern's");
                    env.nav.record_use(id.span, Target::Local(n.id.span));
                    if let Some(b) = n.bound {
                        env.uses.read(b);
                    }
                    let int = matches!(n.ty, ITy::Int | ITy::Fixed(_) | ITy::Error | ITy::Var(_));
                    if p.fields.is_empty() && !int {
                        let msg = format!(
                            "`{}` binds a `{}`, and a fact compares integers (R-EnsureFact clause 1)",
                            id.name, n.ty
                        );
                        env.err(SRule::Type, id.span, msg);
                    }
                    std::iter::once(binder.to_string())
                        .chain(n.path.iter().cloned())
                        .collect()
                }
            };
            path.extend(p.fields.iter().map(|f| f.name.clone()));
            path
        }
    };
    let consts = (t.consts.iter())
        .filter_map(|(sign, k)| {
            let name = match k {
                ast::TermConst::Named(path) => env.resolve_const(path)?,
                ast::TermConst::Lifted(id) => (env.const_named(id.span.file, &id.name))
                    .expect("a lifted `const` is an item of its file")
                    .to_string(),
                ast::TermConst::Unreachable(id) => {
                    let msg = format!("`{}` is no constant{FACT_TERM}", id.name);
                    env.err(SRule::Name, id.span, msg);
                    return None;
                }
            };
            Some(FactConst {
                sign: *sign,
                name: name.into(),
                value: None,
            })
        })
        .collect();
    FactTerm {
        path,
        offset: t.offset,
        consts,
    }
}

/// Why a name of the clause or a type parameter is no constant, for an `S-Name` at it.
pub(super) const FACT_TERM: &str = "; a fact term's constant part is read at module scope: a term is a parameter's path, added once, plus constants, which may name `const`s and the module's types (`i + N`, not `i * N`, `N - i` or `T::N`)";

/// Each of `params` with its Core W name (`Env::local_name`): a region owner, or a borrow of
/// one, keeps its name, and a `_` after the first, which binds nothing, has one of its own.
fn param_names(env: &Env, params: &[ast::Param]) -> Vec<(String, String)> {
    let owner = |t: &ast::TyKind| {
        matches!(
            t,
            ast::TyKind::Arena | ast::TyKind::Tracked(_) | ast::TyKind::Pool(_)
        )
    };
    let mut blank = false;
    (params.iter().enumerate())
        .map(|(i, p)| {
            if p.name.name == "_" && std::mem::replace(&mut blank, true) {
                return ("_".to_string(), format!("__p{i}"));
            }
            let is_owner = p.ty.as_ref().is_some_and(|t| match &t.kind {
                ast::TyKind::Borrow { ty, .. } => owner(&ty.kind),
                k => owner(k),
            });
            let core = env.local_name(&p.name.name, is_owner, Some(p.name.span.file));
            (p.name.name.clone(), core)
        })
        .collect()
}

/// The Core W name of value `name` among parameters `names` (`param_names`), else `name`.
fn core_param_name(names: &[(String, String)], name: &str) -> String {
    (names.iter().find(|(s, _)| s == name)).map_or_else(|| name.to_string(), |(_, c)| c.clone())
}

/// The signature committed header `header` with its `bound` lines declares for the function
/// `src` lowers (surface.md §11): Core W text with each capability's bound written in place,
/// parsed as a function. The bound lines print only what is narrower than the bound admitting
/// every handler of the effect, `pub` defaults included, so an opt-in a line lacks the attribute
/// of is declared, and an op a line names no kind for keeps its declared kind (decision 3820);
/// but `cross` on an effect other than `Spawn`, whose line writes it where it is declared.
/// Spans are `src`'s. `None` when it does not parse.
pub(super) fn header_sig(env: &Env, src: &FnSig, header: &str, lines: &[String]) -> Option<FnSig> {
    // The mark is the declaration's (`ast::Fn::evaluable`); the signature is the rest.
    let (_, header) = crate::check::interface_fn_mark(header);
    let head = header
        .strip_prefix("pub ")?
        .trim_start_matches("unsafe ")
        .strip_prefix("fn ")?
        .strip_prefix(src.name.as_str())?;
    // The type parameters, then the capability list, each balanced.
    let skip = |s: &str, open: char, close: char| -> usize {
        if !s.starts_with(open) {
            return 0;
        }
        let mut depth = 0;
        for (i, c) in s.char_indices() {
            if c == open {
                depth += 1;
            } else if c == close {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
        }
        s.len()
    };
    let t = skip(head, '<', '>');
    let (tps, rest) = head.split_at(t);
    let c = skip(rest, '[', ']');
    let rest = &rest[c..];
    let bounds: Vec<&str> = (lines.iter())
        .filter_map(|l| l.strip_prefix("bound "))
        .filter_map(|l| l.split_once(": "))
        .map(|(_, b)| b)
        .collect();
    let names: Vec<&str> = (lines.iter())
        .filter_map(|l| l.strip_prefix("bound "))
        .filter_map(|l| l.split_once(": "))
        .map(|(n, _)| n)
        .collect();
    let caps = match names.is_empty() {
        true => String::new(),
        false => format!(
            "[{}]",
            (names.iter().zip(&bounds))
                .map(|(n, b)| format!("{n}: {b}"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    let text = format!("pub fn {}{tps}{caps}{rest} {{ loop {{ () }} }}", src.name);
    let mut prog = Program::default();
    let mut sm = SourceMap::default();
    crate::syntax::parse_into(&mut prog, &mut sm, FileId::USER, "header", &text).ok()?;
    let mut f = prog.fns.pop()?;
    // Every span the parse made is the scratch text's: the function's own stands for them.
    f.spans_mut(&mut |s| *s = src.span);
    let mut caps = f.caps;
    for (cap, was) in caps
        .iter_mut()
        .zip(src.caps.iter().map(Some).chain(std::iter::repeat(None)))
    {
        for o in BoundOptIn::ALL {
            if o != BoundOptIn::Cross
                && !cap.bound.attrs.contains(&o.instead_of())
                && !cap.bound.opt_in.contains(&o)
            {
                cap.bound.opt_in.push(o);
            }
        }
        if let Some(e) = env.decls.effect(&cap.effect) {
            for op in &e.ops {
                if !cap.bound.kinds.iter().any(|(n, _)| *n == op.name) {
                    cap.bound.kinds.push((op.name.clone(), op.kind));
                }
            }
        }
        let at = was.map_or(src.span, |w| w.span);
        cap.span = at;
        cap.binder = was.and_then(|w| w.binder);
        cap.bound.span = was.and_then(|w| w.bound.span);
    }
    let mut params = f.params;
    for (p, was) in params
        .iter_mut()
        .zip(src.params.iter().map(Some).chain(std::iter::repeat(None)))
    {
        p.span = was.map_or(src.span, |w| w.span);
    }
    Some(FnSig {
        public: true,
        name: src.name.clone(),
        export: src.export.clone(),
        tparams: f.tparams,
        caps,
        params,
        ret: f.ret,
        ret_span: src.ret_span,
        limit: f.limit,
        limit_span: src.limit_span,
        requires: f.requires,
        ensures: f.ensures,
        span: src.span,
    })
}
