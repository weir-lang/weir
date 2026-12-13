//! Associated types, associated consts and provided methods (surface.md §10, "Associated items
//! and provided methods"). An associated type is a trailing parameter of the trait's effect,
//! determined by `Self` (decision 4065); a bound `I: Tr` adds the hidden type parameter `I__X`
//! for each associated type `X` it leaves open.

use std::collections::{HashMap, HashSet};

use super::super::{SRule, ast};
use super::env::Env;
use super::ty::{BoundSite, TyScope, lower_bounds, lower_ty};
use crate::syntax::{CapParam, FileId, Span, Ty, TypeBoundDecl, TypeParam};

/// The `where` predicates `wheres` of an item whose type parameters are `tparams` (surface.md
/// §10): `I::X: bounds` bounds the hidden parameter `I__X` its trait bound added, and `Self::X`
/// in a trait's provided method its associated type, left as a parameter `X` after `tparams` for
/// `provided_sig` to merge. A projection fixed to a type (`I: Tr<X = U>`, an impl's
/// `type X = U;`) is `S-Type`, as is a trait bound leaving an associated type open; a second
/// predicate on one projection is `S-Name`.
pub fn lower_wheres(
    env: &mut Env,
    wheres: &[ast::WherePred],
    tparams: &mut Vec<TypeParam>,
    site: BoundSite<'_>,
    trait_caps: &mut Option<(&mut Vec<CapParam>, &mut HashSet<String>)>,
) {
    let in_trait = site.self_ty == Some(&Ty::Param("Self_".to_string()));
    let mut seen: Vec<String> = Vec::new();
    for w in wheres {
        let Some(name) = &w.name else {
            continue;
        };
        let (o, x) = (&w.owner.name, &name.name);
        let target = match env.project(&w.owner, name) {
            Ty::Param(n) => n,
            Ty::Error => continue,
            _ => {
                let msg = format!(
                    "`{o}::{x}` is a type written here, not an open associated type: bound that type where it is declared"
                );
                env.err(SRule::Type, w.span, msg);
                continue;
            }
        };
        let declared = tparams.iter().find(|tp| tp.name == target);
        let open = match declared {
            Some(tp) => tp.name.contains("__"),
            None => in_trait && o == "Self",
        };
        if !open {
            let msg = format!(
                "`{o}::{x}` is the type parameter `{target}` here: write its bounds in its declaration"
            );
            env.err(SRule::Type, w.span, msg);
            continue;
        }
        if seen.contains(&target) {
            let msg = format!("`{o}::{x}` is bounded twice: join its bounds with `+`");
            env.err(SRule::Name, w.span, msg);
            continue;
        }
        seen.push(target.clone());
        let mut open_assoc = false;
        for b in &w.bounds {
            let ast::TBound::Trait(tr, _, fixed) = b else {
                continue;
            };
            let Some(core) = env.peek_trait(tr.name.span.file, tr) else {
                continue;
            };
            let assoc = (env.decls.trait_sig(&core).expect("declared"))
                .assoc
                .clone();
            if let Some(a) = (assoc.iter()).find(|a| !fixed.iter().any(|(n, _)| n.name == **a)) {
                let msg = format!(
                    "a `where` bound fixes each associated type of its trait: write `{tr}<{a} = …>`"
                );
                env.err(SRule::Type, tr.span(), msg);
                open_assoc = true;
            }
        }
        if open_assoc {
            continue;
        }
        let owner = ast::Ident {
            name: target.clone(),
            span: w.owner.span,
        };
        let bound = lower_bounds(env, &owner, &w.bounds, w.span, site, trait_caps);
        match tparams.iter_mut().find(|tp| tp.name == target) {
            Some(tp) => tp.bound = bound,
            None => tparams.push(TypeParam {
                name: target,
                bound,
                default: None,
                span: w.span,
            }),
        }
    }
}

/// Trait `t`'s associated types as its effect's trailing parameters, each bound to `Self::X`
/// over the trait (`span`); `S-Name` for one named twice or like a type parameter.
pub fn trait_assoc_params(env: &mut Env, t: &ast::Trait, span: Span) -> Vec<TypeParam> {
    let mut seen: HashSet<&str> = (t.tparams.iter()).map(|tp| tp.name.name.as_str()).collect();
    let mut out = Vec::new();
    for x in &t.types {
        if !seen.insert(&x.name) {
            let msg = format!("`{}` is declared twice in trait `{}`", x.name, t.name.name);
            env.err(SRule::Name, x.span, msg);
            continue;
        }
        env.scope
            .bind_assoc(span, "Self", &x.name, Ty::Param(x.name.clone()));
        out.push(TypeParam {
            name: x.name.clone(),
            bound: TypeBoundDecl::default(),
            default: None,
            span: x.span,
        });
    }
    out
}

/// The associated types trait impl `imp` of `tr_core` gives, in the trait's order, each bound to
/// `Self::X` over the impl (`span`): `S-Name` for one not the trait's, and `S-Name` and `None`
/// (the impl is not lowered, so nothing typed by the missing type reports again) for one
/// missing.
pub fn impl_assoc_args(
    env: &mut Env,
    imp: &ast::Impl,
    tr_core: &str,
    span: Span,
    sc: TyScope<'_>,
) -> Option<Vec<(Ty, Span)>> {
    let tsig = (env.decls.trait_sig(tr_core).expect("declared")).clone();
    for (x, _) in imp
        .types
        .iter()
        .filter(|(x, _)| !tsig.assoc.contains(&x.name))
    {
        let msg = format!(
            "`{}` declares no associated type `{}`",
            tsig.surface_name, x.name
        );
        env.err(SRule::Name, x.span, msg);
    }
    let missing: Vec<&String> = (tsig.assoc.iter())
        .filter(|x| !imp.types.iter().any(|(n, _)| n.name == **x))
        .collect();
    if let Some(x) = missing.first() {
        let msg = format!(
            "this impl of `{}` does not give its associated type `{x}`: write `type {x} = …;`",
            tsig.surface_name
        );
        env.err(SRule::Name, imp.ty.span, msg);
        return None;
    }
    let mut out = Vec::new();
    for x in &tsig.assoc {
        let Some((_, t)) = imp.types.iter().find(|(n, _)| n.name == *x) else {
            continue;
        };
        let ty = lower_ty(env, t, sc);
        env.scope.bind_assoc(span, "Self", x, ty.clone());
        out.push((ty, t.span));
    }
    Some(out)
}

/// A receiver-less method `fn name() -> ty { value }`: the clause of associated const `name`.
fn const_clause(name: &ast::Ident, ty: &ast::Ty, value: &ast::Expr) -> ast::Fn {
    ast::Fn {
        evaluable: crate::syntax::Evaluable::Implied,
        name: name.clone(),
        tparams: Vec::new(),
        recv: None,
        params: Vec::new(),
        ret: Some(ty.clone()),
        ret_ends_fn: false,
        limit: None,
        row: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        wheres: Vec::new(),
        body: ast::Block {
            stmts: Vec::new(),
            tail: Some(Box::new(value.clone())),
            span: value.span,
            end: Span {
                lo: value.span.hi,
                ..value.span
            },
        },
        inline: None,
    }
}

/// The trait impls of `items` (each by its file and item index) whose clauses differ from what
/// they write, by that index: each associated const a clause, written or the trait's default.
/// `S-Name` for an impl writing a provided method or a const its trait does not declare, for
/// associated items in an inherent impl, and for a `const _` in a trait or an impl.
pub fn expand_impls<'a>(
    env: &mut Env,
    items: impl Iterator<Item = ((usize, usize), FileId, &'a ast::Item)> + Clone,
) -> HashMap<(usize, usize), ast::Impl> {
    let mut traits: HashMap<String, &ast::Trait> = HashMap::new();
    for (_, file, item) in items.clone() {
        if let ast::ItemKind::Trait(t) = &item.kind {
            // Nothing could name it as `T::_`, so no impl could give it a value.
            for k in t.consts.iter().filter(|k| k.name.name == "_") {
                let msg = "a `const _` is an item of its module, never of a trait";
                env.err(SRule::Name, k.name.span, msg);
            }
            traits.insert(env.scope.mangle(file, &t.name.name), t);
        }
    }
    let mut out = HashMap::new();
    for ((fi, ii), file, item) in items {
        let ast::ItemKind::Impl(imp) = &item.kind else {
            continue;
        };
        // A `const _` is a check of its module: nothing could name it as `T::_`.
        for (_, c) in imp.consts.iter().filter(|(_, c)| is_check(c)) {
            let msg = "a `const _` is an item of its module, never of an `impl`";
            env.err(SRule::Name, c.name.span, msg);
        }
        let Some((tr_id, _)) = &imp.trait_ else {
            for (x, _) in &imp.types {
                let msg =
                    "an associated type belongs to a trait impl: `impl Tr for T { type X = U; }`";
                env.err(SRule::Name, x.span, msg);
            }
            // A Core W `const` has one value, so no type or region parameter may reach it.
            if !imp.tparams.is_empty() {
                for (_, c) in &imp.consts {
                    let msg = "an associated const of an `impl` with parameters has no single value: write it in an `impl` without `<…>`";
                    env.err(SRule::Type, c.name.span, msg);
                }
            }
            continue;
        };
        let Some(tr) = env
            .scope
            .peek_item(file, tr_id)
            .and_then(|c| traits.get(&c).copied())
        else {
            continue;
        };
        for (_, m) in &imp.methods {
            if tr.provided.iter().any(|p| p.name.name == m.name.name) {
                let msg = format!(
                    "`{}` is a provided method of `{}`, which no impl overrides",
                    m.name.name, tr.name.name
                );
                env.err(SRule::Name, m.name.span, msg);
            }
        }
        let mut extra = Vec::new();
        for (_, c) in imp.consts.iter().filter(|(_, c)| !is_check(c)) {
            if tr.consts.iter().any(|k| k.name.name == c.name.name) {
                let ty =
                    c.ty.as_ref()
                        .expect("an impl's `const` is written with its type");
                extra.push(const_clause(&c.name, ty, &c.init));
            } else {
                let msg = format!(
                    "`{}` declares no associated const `{}`",
                    tr.name.name, c.name.name
                );
                env.err(SRule::Name, c.name.span, msg);
            }
        }
        // An impl `= H` has no clauses: `H`'s are the canonical impl's.
        if imp.alias.is_none() {
            for k in &tr.consts {
                if let Some(d) = &k.default
                    && !imp.consts.iter().any(|(_, c)| c.name.name == k.name.name)
                {
                    extra.push(const_clause(&k.name, &k.ty, d));
                }
            }
        }
        if !extra.is_empty() {
            let mut e = imp.clone();
            e.methods.extend(extra.into_iter().map(|m| (false, m)));
            out.insert((fi, ii), e);
        }
    }
    out
}

/// Whether `c` is a `const _` (`ast::LiftedFrom::Check`).
pub(super) fn is_check(c: &ast::Const) -> bool {
    matches!(&c.lifted, Some(l) if l.from == ast::LiftedFrom::Check)
}
