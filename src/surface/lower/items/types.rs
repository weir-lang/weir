//! Passes 2a to 3: the type-level items. Effect and trait headers, then structs and enums (with
//! their homes settled by the driver), then each effect's and trait's ops, parents first.

use super::sigs::{lower_ensures, lower_facts, self_param};
use super::*;

/// Registers effect (or trait) `name`'s header: its type parameters, no ops yet.
pub(super) fn insert_effect_header(
    env: &mut Env,
    name: String,
    span: Span,
    tparams: Vec<TypeParam>,
) {
    let ed = EffectDecl {
        name: name.clone(),
        parents: Vec::new(),
        ops: Vec::new(),
        span,
        tparams,
    };
    env.decls.declare_effect_unfiled(name, Arc::new(ed));
}

/// A struct's declaration, homes unfilled (`env.homed` is not known yet), without its drop glue
/// body; its drop row goes to `env.drop_caps`.
pub(super) fn lower_struct_decl(env: &mut Env, d: &Decl<'_, ast::Struct>) -> StructDecl {
    let s = d.ast;
    let tparams = lower_tparams(env, &s.tparams, d.span, None);
    let tps = TpNames::of(&tparams);
    let TypeAttrs {
        destr,
        fix,
        affine,
        copy,
    } = TypeAttrs::of(&s.attrs);
    let on_abort = (s.on_abort.as_ref()).map(|oa| {
        env.lookup_in_file(d.file, oa)
            .unwrap_or_else(|| env.scope.mangle(d.file, &oa.name))
    });
    let tys = lower_fields(env, d.file, &d.cname, &s.fields, &tps);
    let fields = (s.fields.iter().zip(tys))
        .map(|(f, ty)| Param {
            name: f.name.name.clone(),
            ty,
            held: false,
            keep: false,
            group: None,
            mutable: false,
            out: false,
            span: f.span,
            ty_span: f.ty.as_ref().map_or(f.span, |t| t.span),
        })
        .collect();
    if let Some(drop) = &s.drop {
        let mut taken: HashSet<String> = tps.iter().cloned().collect();
        if let Some(w) = &drop.within {
            refuse_within(env, w, RowSite::Drop);
        }
        let (caps, _) = lower_row(
            env,
            &drop.row,
            TyScope::new(&tps),
            &mut taken,
            RowSite::Drop,
        );
        env.decls.set_drop_caps(d.cname.clone(), caps);
    }
    let value = |env: &mut Env, id: &ast::Ident| {
        let target = Target::Field(d.cname.clone(), id.name.clone());
        env.nav.record_use(id.span, target);
        id.name.clone()
    };
    let invariant = lower_facts(env, &s.invariant, &value);
    let unsafe_portable = s.unsafe_portable.as_ref().map(|(names, at)| {
        env.gate_unsafe(*at, "an `unsafe portable` assertion");
        names.iter().map(|n| n.name.clone()).collect()
    });
    StructDecl {
        exported: s.exported,
        name: d.cname.clone(),
        shown: shown_name(&d.cname, &s.name.name),
        destr,
        fix,
        affine,
        copy,
        align: s.align,
        unsafe_portable,
        invariant,
        fields,
        on_abort,
        drop: None,
        span: d.span,
        tparams,
    }
}

/// The types of the named fields `fields` of `owner`, a struct or a variant of `file` by its Core
/// W name, each declared for navigation; their defaults go to `env.decls`.
fn lower_fields(
    env: &mut Env,
    file: FileId,
    owner: &str,
    fields: &[ast::Param],
    tps: &TpNames,
) -> Vec<Ty> {
    let mut defaults = Vec::new();
    let tys = (fields.iter())
        .map(|f| {
            // `f: τ = e`: its lifted `const`, an item of the type's module (surface.md §3).
            if let Some(c) = &f.default {
                let core = (env.lookup_in_file(file, c))
                    .unwrap_or_else(|| env.scope.mangle(file, &c.name));
                defaults.push((f.name.name.clone(), core));
            }
            let target = Target::Field(owner.to_string(), f.name.name.clone());
            env.nav.record_decl(target, f.name.span);
            match &f.ty {
                Some(t) => lower_ty(env, t, TyScope::new(tps).in_field()),
                None => Ty::Error,
            }
        })
        .collect();
    if !defaults.is_empty() {
        env.decls.set_field_defaults(owner.to_string(), defaults);
    }
    tys
}

/// An enum's declaration, homes unfilled (`env.homed` is not known yet).
pub(super) fn lower_enum_decl(env: &mut Env, d: &Decl<'_, ast::Enum>) -> EnumDecl {
    let e = d.ast;
    let tparams = lower_tparams(env, &e.tparams, d.span, None);
    let tps = TpNames::of(&tparams);
    let TypeAttrs {
        destr,
        fix,
        affine,
        copy,
    } = TypeAttrs::of(&e.attrs);
    let mut variants = Vec::new();
    let mut conversions: Vec<usize> = Vec::new();
    for (i, v) in e.variants.iter().enumerate() {
        let name = env.scope.variant_core_name(d.file, &d.cname, &v.name.name);
        let mut names = Vec::new();
        let fields: Vec<(Ty, Span)> = match &v.payload {
            ast::Payload::Positional(tys) => (tys.iter())
                .map(|t| (lower_ty(env, t, TyScope::new(&tps).in_field()), t.span))
                .collect(),
            ast::Payload::Named(fields) => {
                names.extend(fields.iter().map(|f| f.name.name.clone()));
                let tys = lower_fields(env, d.file, &name, fields, &tps);
                (tys.into_iter())
                    .zip(fields.iter().map(|f| f.span))
                    .collect()
            }
        };
        if v.converts && conversion_wf(env, e, v, &fields, &tps, &conversions, &variants) {
            conversions.push(i);
        }
        variants.push(VariantDecl {
            shown: shown_name(&name, &v.name.name),
            name,
            fields,
            names,
            span: v.span,
        });
    }
    if !conversions.is_empty() {
        env.decls.set_conversions(d.cname.clone(), conversions);
    }
    EnumDecl {
        exported: e.exported,
        name: d.cname.clone(),
        shown: shown_name(&d.cname, &e.name.name),
        destr,
        fix,
        affine,
        copy,
        align: e.align,
        variants,
        span: d.span,
        tparams,
    }
}

/// A declaration's `as N` in Core W: the name the program wrote, which reflection yields, when
/// elaboration gave it another (`Door__m`, `Door__0Open`; surface.md §11).
fn shown_name(core: &str, written: &str) -> Option<String> {
    (core != written).then(|| written.to_string())
}

/// Whether conversion variant `v` of `e` (`from V(X)`, its `fields` lowered, `tps` the enum's
/// type parameters) keeps surface.md §3's three rules, `S-Type` at the variant for each it breaks:
/// one field; a field naming none of `tps`, so the source type alone picks the variant; a field
/// type, up to regions, no earlier conversion variant of `e` (indices `earlier` into `lowered`) has.
fn conversion_wf(
    env: &mut Env,
    e: &ast::Enum,
    v: &ast::Variant,
    fields: &[(Ty, Span)],
    tps: &[String],
    earlier: &[usize],
    lowered: &[VariantDecl],
) -> bool {
    let (en, vn) = (&e.name.name, &v.name.name);
    let [(field, _)] = fields else {
        let msg = format!(
            "conversion variant `{en}::{vn}` has {} fields; `from` wraps one error, so it takes exactly one",
            fields.len()
        );
        env.err(SRule::Type, v.span, msg);
        return false;
    };
    let field = ITy::from_ty(field);
    if field.names_param(&|p| tps.iter().any(|t| t == p)) {
        let msg = format!(
            "conversion variant `{en}::{vn}`'s field names a type parameter of `{en}`; `?` picks a conversion by the error's type alone, so the field type must be fixed by the declaration"
        );
        env.err(SRule::Type, v.span, msg);
        return false;
    }
    let clash = (earlier.iter()).find(|&&j| {
        let other = ITy::from_ty(&lowered[j].fields[0].0);
        ITy::same_up_to_regions(std::slice::from_ref(&field), std::slice::from_ref(&other))
    });
    if let Some(&j) = clash {
        let other = &e.variants[j].name.name;
        let msg = format!(
            "`{en}::{other}` already converts this error type; one conversion variant per source type, so `?` has one variant to wrap by (write `.map_err(…)` where another is wanted)"
        );
        env.err(SRule::Type, v.span, msg);
        return false;
    }
    true
}

/// One effect an effect includes: its Core W name, its index in the declared effects, and the
/// span of the name written for it.
pub(super) struct Included {
    core: String,
    at: usize,
    span: Span,
}

/// Each of `effects`' parents (`effect E : P + Q`), in written order. Each is resolved as a
/// row's effect name is, in `E`'s file; it is a user effect, neither effect has type parameters,
/// and no effect includes itself through its parents (`S-Name` for a name naming no effect,
/// `S-Type` otherwise, and the parent is then dropped; an effect on a cycle includes none).
pub(super) fn effect_parents(
    env: &mut Env,
    effects: &[Decl<'_, ast::Effect>],
) -> Vec<Vec<Included>> {
    let mut parents = Vec::with_capacity(effects.len());
    for e in effects {
        let mut found = Vec::with_capacity(e.ast.parents.len());
        for p in &e.ast.parents {
            let child = &e.ast.name.name;
            let Some(core) = env.resolve_effect_atom_in(e.file, p) else {
                let why = env.qual_why(e.file, p);
                let msg = format!("effect `{child}` includes unknown effect `{p}`{why}");
                env.err(SRule::Name, p.span(), msg);
                continue;
            };
            let at = effects.iter().position(|pe| pe.cname == core);
            let problem = if env.decls.is_trait(&core) {
                Some(format!(
                    "`{}` is a trait; an effect includes only a declared effect",
                    p
                ))
            } else if at.is_none() {
                Some(format!(
                    "`{}` is a root effect of the prelude; an effect includes only a declared effect",
                    p
                ))
            } else if !e.ast.tparams.is_empty()
                || !(env.decls.effect(&core).expect("declared"))
                    .tparams
                    .is_empty()
            {
                Some(format!(
                    "effect `{child}` includes `{}`; an effect with type parameters neither includes nor is included",
                    p
                ))
            } else {
                None
            };
            match (problem, at) {
                (None, Some(at)) => found.push(Included {
                    core,
                    at,
                    span: p.span(),
                }),
                (problem, _) => env.err(SRule::Type, p.span(), problem.unwrap_or_default()),
            }
        }
        parents.push(found);
    }
    // An effect that reaches itself through its parents includes none; each parent it reaches
    // itself through is reported.
    let reaches = |from: usize, to: usize, parents: &[Vec<Included>]| {
        let mut seen = vec![false; parents.len()];
        let mut stack = vec![from];
        while let Some(i) = stack.pop() {
            if i == to {
                return true;
            }
            if !std::mem::replace(&mut seen[i], true) {
                stack.extend(parents[i].iter().map(|p| p.at));
            }
        }
        false
    };
    let mut cyclic = Vec::new();
    for (i, ps) in parents.iter().enumerate() {
        let through: Vec<Span> = (ps.iter())
            .filter(|p| reaches(p.at, i, &parents))
            .map(|p| p.span)
            .collect();
        if !through.is_empty() {
            cyclic.push((i, through));
        }
    }
    for (i, through) in &cyclic {
        let e = &effects[*i].ast;
        for p in (e.parents.iter()).filter(|p| through.contains(&p.span())) {
            let msg = format!(
                "effect `{}` includes `{p}`, which includes it: inclusion has no cycles",
                e.name.name
            );
            env.err(SRule::Type, p.span(), msg);
        }
    }
    for (i, _) in cyclic {
        parents[i].clear();
    }
    parents
}

/// `e`'s `default` as the bound it fills into a bare atom (no span: nothing is written there),
/// or `None` when it has none or the default pairs `migrates` with `any` or `cross` with
/// `local`, which no bound may (Core W's W-Type pairs, `S-Type` here, at the default).
pub(super) fn effect_default(env: &mut Env, e: &ast::Effect) -> Option<BoundDecl> {
    let b = e.default.as_ref()?;
    for o in &b.opt_in {
        if b.attrs.contains(&o.instead_of()) {
            let msg = format!(
                "the default of `{}` declares both `{}` and `{}`",
                e.name.name,
                o.keyword(),
                o.instead_of().keyword()
            );
            env.err(SRule::Type, b.span.expect("a parsed default"), msg);
            return None;
        }
    }
    Some(BoundDecl {
        span: None,
        ..b.clone()
    })
}

/// The indices of the effects whose parents are `parents`, each after its parents and otherwise
/// in declaration order.
pub(super) fn parent_first(parents: &[Vec<Included>]) -> Vec<usize> {
    fn visit(i: usize, parents: &[Vec<Included>], done: &mut [bool], out: &mut Vec<usize>) {
        if done[i] {
            return;
        }
        done[i] = true;
        for p in &parents[i] {
            visit(p.at, parents, done, out);
        }
        out.push(i);
    }
    let mut done = vec![false; parents.len()];
    let mut out = Vec::with_capacity(parents.len());
    for i in 0..parents.len() {
        visit(i, parents, &mut done, &mut out);
    }
    out
}

/// Effect `d`'s declaration: its header's type parameters, defaults homed, and its ops, after
/// those of `parents`, the effects it includes (completed first; `included_ops`).
pub(super) fn complete_effect(
    env: &mut Env,
    d: &Decl<'_, ast::Effect>,
    parents: &[Included],
) -> EffectDecl {
    let mut tparams = (env.decls.effect(&d.cname).expect("declared"))
        .tparams
        .clone();
    let tps = TpNames::of(&tparams);
    for (dflt, _) in tparams.iter_mut().filter_map(|tp| tp.default.as_mut()) {
        env.decls.fill_homes(dflt, &tps, AMBIENT);
    }
    let (mut ops, counts) = {
        let get = |n: &str| env.decls.effect(n).map(|e| &**e);
        let found: Vec<&EffectDecl> = (parents.iter())
            .map(|p| &**env.decls.effect(&p.core).expect("declared"))
            .collect();
        included_ops(&found, &get)
    };
    let parents = (parents.iter().zip(counts))
        .map(|(p, ops)| EffectParent {
            name: p.core.clone(),
            span: p.span,
            ops,
        })
        .collect();
    for op in &d.ast.ops {
        env.nav.record_decl(
            Target::Op(d.cname.clone(), op.name.name.clone()),
            op.name.span,
        );
        let mut params = Vec::new();
        for p in &op.params {
            let ty = lower_ty(env, &p.ty, TyScope::new(&tps));
            env.nav.record_decl(Target::Local(p.name.span), p.name.span);
            // `held(g)` names the op's parameter `g` (R-Held clause 11): a use of it, so that
            // references and rename reach it.
            if let Some(g) = &p.group
                && let Some(q) = op.params.iter().find(|q| q.name.name == g.name)
            {
                env.nav.record_use(g.span, Target::Local(q.name.span));
            }
            params.push(Param {
                name: p.name.name.clone(),
                ty,
                held: p.held,
                keep: p.keep,
                group: p.group.as_ref().map(|g| g.name.clone()),
                mutable: false,
                out: false,
                span: p.span,
                ty_span: p.ty.span,
            });
        }
        let (ret, ret_span) = match &op.ret {
            Some(r) => (lower_ty(env, r, TyScope::new(&tps)), r.span),
            None => (Ty::Unit, op.span),
        };
        let value = |_: &mut Env, id: &ast::Ident| id.name.clone();
        let param = |n: &str| op.params.iter().any(|p| p.name.name == n);
        let ensures = lower_ensures(env, &op.ensures, (&value, &param), &ret);
        ops.push(OpDecl {
            kind: op.kind.map_or(Kind::Tail, |(k, _)| k),
            name: op.name.name.clone(),
            params,
            ret,
            ret_span,
            row: None,
            terminates: false,
            ensures,
            span: op.span,
        });
    }
    EffectDecl {
        name: d.cname.clone(),
        parents,
        ops,
        span: d.span,
        tparams,
    }
}

/// Trait `d` as Core W declares it, and its signature: `trait Tr<τ̄> { fn m(&self, x: A) -> B
/// with E; }` is `effect Tr<Self_, τ̄> { k op m(__self: &Self_, x: A) -> B row { E }; }`, `k`
/// `fallible` when an effect of the method's row declares an op with an A edge, else `tail`
/// (decision 499).
pub(super) fn complete_trait(env: &mut Env, d: &Decl<'_, ast::Trait>) -> (EffectDecl, TraitSig) {
    let tparams = (env.decls.trait_sig(&d.cname).expect("declared"))
        .tparams
        .clone();
    let tps = TpNames::of(&tparams);
    let self_param_ty = Ty::Param("Self_".to_string());
    let mut ops = Vec::new();
    let mut method_sigs = Vec::new();
    let mut statics = Vec::new();
    let mut trait_row: Vec<CapParam> = Vec::new();
    let mut uses_row = Vec::new();
    for m in &d.ast.methods {
        env.nav.record_decl(
            Target::Op(d.cname.clone(), m.name.name.clone()),
            m.name.span,
        );
        // A method with type parameters of its own is no op (Core W ops take none): each impl's
        // is a function of its type (`lower_impls`), so only its shape is recorded.
        if !m.tparams.is_empty() {
            if m.terminates || !m.ensures.is_empty() {
                let msg = "a trait method with type parameters is no op of the trait, so no canonical clause of it is checked to terminate or to establish result facts: drop `terminates` and `ensures`";
                env.err(SRule::Type, m.span, msg);
            }
            let row = (m.row.iter())
                .filter(|a| {
                    !matches!(&a.atom.module[..], [of] if of.name.starts_with(char::is_uppercase))
                })
                .filter_map(|a| env.resolve_effect_atom_in(a.atom.name.span.file, &a.atom))
                .collect();
            statics.push(StaticMethodSig {
                row,
                name: m.name.name.clone(),
                tparams: m.tparams.len(),
                recv: m.recv.map(|r| r.kind),
                params: m.params.len(),
            });
            (env.decls).file_trait_static(m.name.name.clone(), d.cname.clone());
            continue;
        }
        // An op's result origins name its receiver `self`, Core W's `__self` (as a method's).
        let rename = |n: &str| match n {
            "self" if m.recv.is_some() => SELF_PARAM.to_string(),
            n => n.to_string(),
        };
        let sig_scope = TyScope::new(&tps)
            .with_self(Some(&self_param_ty))
            .with_values(&rename);
        let mut params = Vec::new();
        if let Some(recv) = &m.recv {
            params.push(self_param(recv, &self_param_ty));
        }
        for p in &m.params {
            let ty = match &p.ty {
                Some(t) => lower_ty(env, t, sig_scope),
                None => Ty::Error,
            };
            env.nav.record_decl(Target::Local(p.name.span), p.name.span);
            params.push(Param {
                name: p.name.name.clone(),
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
        let (ret, ret_span) = match &m.ret {
            Some(r) => (lower_ty(env, r, sig_scope), r.span),
            None => (Ty::Unit, m.span),
        };
        let mut taken: HashSet<String> = tps.iter().cloned().collect();
        let sc = TyScope::new(&tps).with_self(Some(&self_param_ty));
        // `Self::E`, the associated row, is each instance's own (`rows::inst_ops`).
        let assoc = (env.decls.trait_sig(&d.cname).expect("declared"))
            .assoc_row
            .clone();
        let names_row = |a: &ast::RowAtom| {
            (a.atom.module.iter().map(|m| m.name.as_str())).eq(["Self"])
                && Some(&a.atom.name.name) == assoc.as_ref()
        };
        uses_row.push(m.row.iter().any(names_row));
        let written: Vec<ast::RowAtom> = m.row.iter().filter(|a| !names_row(a)).cloned().collect();
        if let Some(w) = &m.within {
            refuse_within(env, w, RowSite::TraitMethod);
        }
        let (row_caps, _) = lower_row(env, &written, sc, &mut taken, RowSite::TraitMethod);
        let mut row: Vec<(String, Span)> = Vec::new();
        for c in row_caps {
            // An installation supplies a trait's row; a trait capability comes from the impl's
            // bounds instead (R-Canon clauses 2 and 5), so naming one here has no Core W form.
            if let Some(t) = env.decls.trait_sig(&c.effect) {
                let (t, m) = (&t.surface_name, &m.name.name);
                let of =
                    (c.effect_args.first()).map_or_else(|| "T".to_string(), |(a, _)| a.to_string());
                let msg = format!(
                    "the row of trait method `{m}` names trait `{t}`, which an installation cannot supply: bound the impl's type parameter instead (`impl<{of}: {t}>`), whose methods take `{t}` from the bound"
                );
                env.err(SRule::Type, c.span, msg);
                continue;
            }
            if !row.iter().any(|(e, _)| *e == c.effect) {
                row.push((c.effect.clone(), c.span));
            }
            if !trait_row.iter().any(|t| t.effect == c.effect) {
                trait_row.push(c);
            }
        }
        let aborts = row.iter().any(|(e, _)| {
            (env.decls.effect(e)).is_some_and(|ed| ed.ops.iter().any(|o| o.kind.edges().a))
        });
        let value = |_: &mut Env, id: &ast::Ident| rename(&id.name);
        let param = |n: &str| m.params.iter().any(|p| p.name.name == n);
        let ensures = lower_ensures(env, &m.ensures, (&value, &param), &ret);
        ops.push(OpDecl {
            kind: if aborts { Kind::Fallible } else { Kind::Tail },
            name: m.name.name.clone(),
            params: params.clone(),
            ret: ret.clone(),
            ret_span,
            // Written even when empty: a declared row makes the effect a trait effect (R-Canon
            // clause 2), whose ops R-HandOut clause 7 reads, with or without an impl in the program.
            row: Some(row),
            terminates: m.terminates,
            ensures,
            span: m.span,
        });
        method_sigs.push(TraitMethodSig {
            name: m.name.name.clone(),
            recv: m.recv.map(|r| r.kind),
            params,
            ret,
            konst: false,
        });
        (env.decls).file_trait_method(m.name.name.clone(), d.cname.clone());
    }
    // An associated const is a receiver-less `terminates` op (surface.md §10).
    for c in &d.ast.consts {
        env.nav.record_decl(
            Target::Op(d.cname.clone(), c.name.name.clone()),
            c.name.span,
        );
        let ret = lower_ty(
            env,
            &c.ty,
            TyScope::new(&tps).with_self(Some(&self_param_ty)),
        );
        ops.push(OpDecl {
            kind: Kind::Tail,
            name: c.name.name.clone(),
            params: Vec::new(),
            ret: ret.clone(),
            ret_span: c.ty.span,
            row: Some(Vec::new()),
            terminates: true,
            ensures: Vec::new(),
            span: c.span,
        });
        method_sigs.push(TraitMethodSig {
            name: c.name.name.clone(),
            recv: None,
            params: Vec::new(),
            ret,
            konst: true,
        });
        (env.decls).file_trait_method(c.name.name.clone(), d.cname.clone());
    }
    uses_row.resize(ops.len(), false);
    let assoc_row = (env.decls.trait_sig(&d.cname).expect("declared"))
        .assoc_row
        .clone();
    if assoc_row.is_some() {
        env.rows.set_trait_ops(d.cname.clone(), uses_row);
    }
    let ed = EffectDecl {
        name: d.cname.clone(),
        parents: Vec::new(),
        ops,
        span: d.span,
        tparams: tparams.clone(),
    };
    // A row capability's handler brings its own clause row into the installation's, which no
    // bound written here can name, so only a trait with an empty row gets one.
    let clause_row = (trait_row.is_empty() && assoc_row.is_none()).then(|| {
        let terminates = (d.ast.methods.iter())
            .filter(|m| m.tparams.is_empty())
            .all(|m| m.terminates);
        (!terminates)
            .then(|| crate::syntax::DIVERGE.to_string())
            .into_iter()
            .collect()
    });
    let sig = TraitSig {
        surface_name: d.ast.name.name.clone(),
        file: d.file,
        public: d.public,
        tparams,
        assoc: (env.decls.trait_sig(&d.cname).expect("declared"))
            .assoc
            .clone(),
        methods: method_sigs,
        statics,
        row: trait_row,
        clause_row,
        assoc_row,
    };
    (ed, sig)
}
