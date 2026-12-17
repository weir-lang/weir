//! A `match`'s patterns resolved (surface.md §5 "Patterns"): each arm's AST pattern to a `Pat`,
//! its paths to the variants, structs and constants `env` declares, its literals checked against
//! the scrutinee's type, and its binders checked; and the enums the resolved patterns name.

use std::collections::HashSet;
use std::rc::Rc;

use super::super::super::SRule;
use super::super::super::read::ast::{self, Ident};
use super::super::env::{Env, first_index, subst_for};
use super::super::ity::{ITy, subst_ty_to_ity};
use super::{Enums, IntDom, MAX_SIDE, Pat, PatError};
use crate::surface::nav::Target;
use crate::syntax::{IntTy, Len, Span, encode_char};

/// The values of integer type `t`.
fn int_bounds(t: &ITy) -> Option<IntDom> {
    match t {
        ITy::Int => Some((i128::from(i64::MIN), i128::from(i64::MAX), "Int")),
        ITy::Fixed(it) => Some((it.min_val(), it.max_val(), it.name())),
        _ => None,
    }
}

/// Resolves one arm's pattern; reports through `env` (S-Name) and `errors`. `self_head` is
/// the Core W name of the type `Self` names, in an `impl`. `ty` is the scrutinee's type when an arm
/// writes a variant no name in scope is (`needs_type`): a variant `V` or `E::V` of the enum it
/// is then resolves by it (decision 4295).
pub(in crate::surface::lower) fn resolve(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let pat = resolve_inner(env, p, self_head, ty, errors);
    let mut seen = HashSet::new();
    check_binders(&pat, &mut seen, errors);
    pat
}

/// Whether `p` writes a variant `V` or `E::V` that no name in scope resolves, a bare prelude or
/// built-in name some enum also declares a variant of (`shadowed_variant`'s hint), an integer
/// pattern, whose coverage the type's values bound, or an array pattern, which is a slice's
/// at a view, so the scrutinee's type may (`resolve`).
pub(in crate::surface::lower) fn needs_type(env: &Env, p: &ast::Pattern) -> bool {
    match p {
        ast::Pattern::Variant { path, args, .. } => {
            !env.peek_variant_path(path)
                || matches!(path.as_slice(), [v] if env.scope.names_shadowed_builtin(&v.name))
                || args.iter().flatten().any(|a| needs_type(env, a))
        }
        ast::Pattern::Struct { fields, .. } => fields.iter().any(|(_, a)| needs_type(env, a)),
        // `()` checks it stands at `()` (decision 9440).
        ast::Pattern::Tuple(parts, _) if parts.is_empty() => true,
        ast::Pattern::Tuple(parts, _) => parts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::Array(..) | ast::Pattern::Reflect { binder: None, .. } => true,
        ast::Pattern::Or(alts, _) => alts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::At(_, p, _) => needs_type(env, p),
        ast::Pattern::Int(..) | ast::Pattern::Range { .. } => true,
        _ => false,
    }
}

/// An integer literal pattern's interval at `ty` (its suffix's, when it has one): `S-Type`
/// when the type is known and `v` lies outside it.
fn int_pat(
    (lo, hi): (i128, i128),
    suf: Option<IntTy>,
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let t = suf
        .map(ITy::Fixed)
        .or_else(|| ty.map(|t| strip_borrows(t).clone()));
    let dom = t.as_ref().and_then(int_bounds);
    if let (Some((min, max, _)), Some(t)) = (dom, &t)
        && let Some(v) = [lo, hi].into_iter().find(|v| !(min..=max).contains(v))
    {
        let msg = format!("integer literal `{v}` is out of range for `{t}` ({min}..={max})");
        errors.push((SRule::Type, span, msg));
        return Pat::Any(None);
    }
    Pat::Int {
        lo,
        hi,
        suf,
        dom,
        span,
    }
}

/// `lo..=hi` or `lo..hi`, both integers or both `char`s, or open at one end (`lo..`, `..=hi`,
/// `..hi`), which is then the type's bound: `S-Type` otherwise, and `S-Match` when no value lies
/// in it.
fn range_pat(
    (lo, hi, inclusive): (Option<&ast::Pattern>, Option<&ast::Pattern>, bool),
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let last = |v: i128| if inclusive { v } else { v - 1 };
    let dots = if inclusive { "..=" } else { ".." };
    let int = |p: &ast::Pattern| match p {
        ast::Pattern::Int(v, suf, _) => Some((*v, *suf)),
        _ => None,
    };
    let chr = |p: &ast::Pattern| match p {
        ast::Pattern::Char(c, _) => Some(i128::from(u32::from(*c))),
        _ => None,
    };
    let ends = || lo.into_iter().chain(hi);
    // The interval, whether it holds integers (and their suffix), and the range as written.
    let (int_suf, (a, b), written) = if ends().all(|p| int(p).is_some()) {
        let suf = ends().find_map(|p| int(p)?.1);
        let dom = (suf
            .map(ITy::Fixed)
            .or_else(|| ty.map(|t| strip_borrows(t).clone())))
        .as_ref()
        .and_then(int_bounds);
        let ab = match (lo.and_then(int), hi.and_then(int), dom) {
            (Some((a, _)), Some((b, _)), _) => (a, last(b)),
            (Some((a, _)), None, Some((_, max, _))) => (a, max),
            (None, Some((b, _)), Some((min, _, _))) => (min, last(b)),
            _ => {
                let msg = "an open range pattern ends at its type's bound, and the matched \
                           integer type is not known here: annotate it";
                errors.push((SRule::Type, span, msg.to_string()));
                return Pat::Any(None);
            }
        };
        let text =
            |p: Option<&ast::Pattern>| p.and_then(int).map_or(String::new(), |e| e.0.to_string());
        (Some(suf), ab, format!("{}{dots}{}", text(lo), text(hi)))
    } else if ends().all(|p| chr(p).is_some()) {
        let a = lo.and_then(chr).unwrap_or(0);
        let b = hi
            .and_then(chr)
            .map_or(i128::from(u32::from(char::MAX)), last);
        let show = |p: Option<&ast::Pattern>| {
            let c = p
                .and_then(chr)
                .and_then(|v| char::from_u32(u32::try_from(v).ok()?));
            c.map_or(String::new(), |c| format!("'{}'", encode_char(c)))
        };
        (None, (a, b), format!("{}{dots}{}", show(lo), show(hi)))
    } else {
        let msg = "a range pattern's ends are both integers or both `char`s";
        errors.push((SRule::Type, span, msg.to_string()));
        return Pat::Any(None);
    };
    if a > b {
        errors.push((
            SRule::Match,
            span,
            format!("range `{written}` matches no value"),
        ));
        return Pat::Any(None);
    }
    match int_suf {
        Some(suf) => int_pat((a, b), suf, span, ty, errors),
        None => Pat::Char { lo: a, hi: b, span },
    }
}

fn resolve_inner(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    match p {
        ast::Pattern::Wildcard(_) => Pat::Any(None),
        ast::Pattern::Binder(id) => Pat::Any(Some(id.clone())),
        ast::Pattern::Int(v, suf, span) => int_pat((*v, *v), *suf, *span, ty, errors),
        ast::Pattern::Range {
            lo,
            hi,
            inclusive,
            span,
        } => range_pat(
            (lo.as_deref(), hi.as_deref(), *inclusive),
            *span,
            ty,
            errors,
        ),
        ast::Pattern::At(b, p, _) => Pat::At(
            b.clone(),
            Rc::new(resolve_inner(env, p, self_head, ty, errors)),
        ),
        ast::Pattern::Char(c, span) => {
            let v = i128::from(u32::from(*c));
            Pat::Char {
                lo: v,
                hi: v,
                span: *span,
            }
        }
        ast::Pattern::Bool(b, span) => Pat::Bool(*b, *span),
        ast::Pattern::Str(s, span) => Pat::Str {
            value: s.as_bytes().into(),
            bytes: false,
            span: *span,
        },
        ast::Pattern::ByteStr(b, span) => Pat::Str {
            value: b.as_slice().into(),
            bytes: true,
            span: *span,
        },
        ast::Pattern::Or(alts, _) => Pat::Or(
            (alts.iter())
                .map(|a| Rc::new(resolve_inner(env, a, self_head, ty, errors)))
                .collect(),
        ),
        // `[v]` where `v` is no variant binder (`lower_match` took those): an array's.
        ast::Pattern::Reflect {
            variant,
            binder: None,
            span,
        } => {
            let parts = [ast::Pattern::Binder(variant.clone())];
            array_pat(env, (&parts, *span), self_head, ty, errors)
        }
        ast::Pattern::Reflect { span, .. } => {
            let msg = "a `[v](p)` pattern is a whole arm: `match &x { [v](p) => …, _ => … }`";
            errors.push((SRule::Match, *span, msg.to_string()));
            Pat::Any(None)
        }
        ast::Pattern::Array(parts, span) => array_pat(env, (parts, *span), self_head, ty, errors),
        ast::Pattern::Rest(..) => {
            unreachable!("the parser makes a rest an array pattern's element")
        }
        // `()`: the one value of `()`, so it tests nothing (decision 9275); against a known
        // type other than `()` it is S-Type (decision 9440).
        ast::Pattern::Tuple(parts, span) if parts.is_empty() => {
            if let Some(t) = ty.map(strip_borrows)
                && !matches!(t, ITy::Unit | ITy::Var(_) | ITy::Error | ITy::Never)
            {
                let msg = format!("the pattern `()` matches a value of type `()`, not `{t}`");
                errors.push((SRule::Type, *span, msg));
            }
            Pat::Any(None)
        }
        // `(p, q)`: the struct pattern `Tuple2 { _0: p, _1: q }` (decision 4486).
        ast::Pattern::Tuple(parts, span) => {
            let Some(core) = super::super::ty::tuple_core(env, parts.len(), *span) else {
                return Pat::Any(None);
            };
            let fields = (parts.iter().enumerate())
                .map(|(i, p)| {
                    // A component names no field in the text, so navigation there reaches its
                    // binder, not `TupleN._i`.
                    let at = p.span();
                    let name = ast::Ident {
                        name: format!("_{i}"),
                        span: Span { hi: at.lo, ..at },
                    };
                    (name, p.clone())
                })
                .collect();
            let st = ast::Pattern::Struct {
                path: vec![ast::Ident {
                    name: core.to_string(),
                    span: *span,
                }],
                fields,
                rest: false,
                span: *span,
            };
            match resolve_inner(env, &st, self_head, ty, errors) {
                Pat::Struct {
                    st,
                    span,
                    fields,
                    args,
                    ..
                } => Pat::Struct {
                    st,
                    written: format!("({})", vec!["_"; parts.len()].join(", ")),
                    span,
                    fields,
                    args,
                },
                other => other,
            }
        }
        ast::Pattern::Variant { path, args, span } => {
            let written = written(path);
            let reported = env.report.mark();
            // `Self::V` is a variant of the enum `Self` names, as `E::V` written out is.
            let self_variant = match (path.as_slice(), self_head) {
                ([s, v], Some(head)) if s.name == "Self" => env.type_variant(head, v),
                _ => None,
            };
            let resolved = self_variant
                .or_else(|| env.resolve_variant_path(path))
                .or_else(|| {
                    env.report
                        .clean_since(reported)
                        .then(|| env.variant_of_type(path, ty?))
                        .flatten()
                });
            // `None =>` where the scrutinee's enum has its own `None` (surface.md §11).
            if let [id] = path.as_slice()
                && resolved.as_ref().is_none_or(|(_, v)| *v == id.name)
                && let Some(e) = ty.and_then(|t| env.shadowed_variant(id, t))
            {
                env.report.push(e);
                return Pat::Any(None);
            }
            let Some((en, variant)) = resolved else {
                if env.report.clean_since(reported) {
                    let msg = format!("unknown variant `{written}`{}", env.variant_hint(path));
                    errors.push((SRule::Name, *span, msg));
                }
                return Pat::Any(None);
            };
            let decl = &(env.decls.enum_decl(&en).expect("declared"));
            let fields: Vec<_> = (env
                .decls
                .variant_index(&en, &variant)
                .map(|i| &decl.variants[i]))
            .map_or(&[][..], |v| &v.fields[..])
            .iter()
            .map(|(t, _)| t)
            .collect();
            let arity = fields.len();
            // Each field's type at the scrutinee's instance, for the variants inside.
            let field_tys: Vec<ITy> = match ty.map(strip_borrows) {
                Some(ITy::Named(n, _, targs)) if *n == en => {
                    let sub = subst_for(&decl.tparams, targs);
                    (fields.iter()).map(|t| subst_ty_to_ity(t, &sub)).collect()
                }
                _ => Vec::new(),
            };
            let args: Vec<Rc<Pat>> = (args.iter().flatten().enumerate())
                .map(|(i, a)| Rc::new(resolve_inner(env, a, self_head, field_tys.get(i), errors)))
                .collect();
            if args.len() != arity {
                let msg = format!(
                    "variant `{written}` has {arity} field{}; the pattern gives {}",
                    if arity == 1 { "" } else { "s" },
                    args.len()
                );
                errors.push((SRule::Match, *span, msg));
                return Pat::Any(None);
            }
            Pat::Ctor {
                en,
                variant,
                span: *span,
                args,
            }
        }
        ast::Pattern::Struct {
            path,
            fields,
            rest,
            span,
        } => {
            let written = written(path);
            let reported = env.report.mark();
            let st = match (path.as_slice(), self_head) {
                ([one], Some(s)) if one.name == "Self" => Some(s.to_string()),
                _ => env.resolve_item_path(path).map(|id| id.name),
            };
            let Some(decl) = st.as_ref().and_then(|s| env.decls.struct_decl(s)).cloned() else {
                if env.report.clean_since(reported) {
                    errors.push((SRule::Name, *span, format!("unknown struct `{written}`")));
                }
                return Pat::Any(None);
            };
            let st = st.expect("resolved");
            let mut args: Vec<Option<Rc<Pat>>> = vec![None; decl.fields.len()];
            // Each field's type at the scrutinee's instance, for the variants inside.
            let sub = match ty.map(strip_borrows) {
                Some(ITy::Named(n, _, targs)) if *n == st => Some(subst_for(&decl.tparams, targs)),
                _ => None,
            };
            let field_ix = first_index(&decl.fields, |f| &f.name);
            for (name, p) in fields {
                let at = field_ix.get(name.name.as_str()).copied();
                let field_ty = sub.as_ref().and_then(|sub| {
                    let f = &decl.fields[at?];
                    Some(subst_ty_to_ity(&f.ty, sub))
                });
                let pat = Rc::new(resolve_inner(env, p, self_head, field_ty.as_ref(), errors));
                match at {
                    Some(i) if args[i].is_none() => {
                        let target = Target::Field(st.clone(), name.name.clone());
                        env.nav.record_use(name.span, target);
                        env.check_field_vis(&st, &name.name, name.span);
                        args[i] = Some(pat);
                    }
                    Some(_) => {
                        let msg = format!("field `{}` is named twice in one pattern", name.name);
                        errors.push((SRule::Match, name.span, msg));
                    }
                    None => {
                        let msg = format!("struct `{written}` has no field `{}`", name.name);
                        errors.push((SRule::Name, name.span, msg));
                    }
                }
            }
            // Outside its module a struct's private fields are matched only by `..` (§11).
            let hidden = (env.scope.hidden_fields(&st, span.file))
                .map(|v| (v.private.clone(), env.scope.module_display(v.file)));
            let unnamed = |private: bool| -> Vec<String> {
                (decl.fields.iter().zip(&args))
                    .filter(|(f, a)| {
                        a.is_none()
                            && private == hidden.as_ref().is_some_and(|(h, _)| h.contains(&f.name))
                    })
                    .map(|(f, _)| format!("`{}`", f.name))
                    .collect()
            };
            let (unnamed, unnamed_private) = (unnamed(false), unnamed(true));
            let plural = |n: usize| if n == 1 { "" } else { "s" };
            if !rest && let Some((_, module)) = hidden.filter(|_| !unnamed_private.is_empty()) {
                let msg = format!(
                    "pattern `{written} {{ … }}` must end with `..`: field{} {} of `{written}` \
                     {} private to module `{module}`",
                    plural(unnamed_private.len()),
                    unnamed_private.join(", "),
                    if unnamed_private.len() == 1 {
                        "is"
                    } else {
                        "are"
                    },
                );
                errors.push((SRule::Match, *span, msg));
            } else if !rest && !unnamed.is_empty() {
                let msg = format!(
                    "pattern `{written} {{ … }}` does not name field{} {}: name {} or end the \
                     pattern with `..`",
                    plural(unnamed.len()),
                    unnamed.join(", "),
                    if unnamed.len() == 1 { "it" } else { "them" },
                );
                errors.push((SRule::Match, *span, msg));
            }
            let wild = Rc::new(Pat::Any(None));
            Pat::Struct {
                st,
                written,
                span: *span,
                fields: decl.fields.iter().map(|f| f.name.clone()).collect(),
                args: (args.into_iter())
                    .map(|a| a.unwrap_or_else(|| wild.clone()))
                    .collect(),
            }
        }
    }
}

/// `[p, …]` at a position of type `ty`: an array pattern at an array (a rest standing for the
/// elements the length leaves, as Rust's does), a slice pattern at a view (`&[T]`, `&[u8]`)
/// or with a rest where the type is not known; `S-Match` for two rests, a rest binder over an
/// array (not in this version) and a side of a rest past `MAX_SIDE`, `S-Type` for more
/// elements than the array has.
pub(super) fn array_pat(
    env: &mut Env,
    (parts, span): (&[ast::Pattern], Span),
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let rests: Vec<usize> = (parts.iter().enumerate())
        .filter(|(_, p)| matches!(p, ast::Pattern::Rest(..)))
        .map(|(i, _)| i)
        .collect();
    if let [_, second, ..] = rests.as_slice() {
        let msg = "a slice pattern has one `..` at most: `[first, .., last]`";
        errors.push((SRule::Match, parts[*second].span(), msg.to_string()));
        return Pat::Any(None);
    }
    let shape = ty.map(strip_borrows);
    let elem = match shape {
        Some(ITy::Array(_, t) | ITy::Slice(t)) => Some(&**t),
        _ => None,
    };
    let mut resolved = |ps: &[ast::Pattern]| -> Vec<Rc<Pat>> {
        (ps.iter())
            .map(|p| Rc::new(resolve_inner(env, p, self_head, elem, errors)))
            .collect()
    };
    let view = matches!(shape, Some(ITy::Slice(_)));
    let Some(&at) = rests.first() else {
        let args = resolved(parts);
        return match view {
            true => Pat::Slice {
                span,
                prefix: args,
                rest: None,
                suffix: Vec::new(),
            },
            false => Pat::Array { span, args },
        };
    };
    let ast::Pattern::Rest(binder, rest_span) = &parts[at] else {
        unreachable!("a rest")
    };
    let (prefix, suffix) = (resolved(&parts[..at]), resolved(&parts[at + 1..]));
    let written = prefix.len() + suffix.len();
    match shape {
        Some(ITy::Array(Len::Lit(n), _)) => {
            let n = *n as usize;
            if written > n {
                let msg = format!(
                    "a pattern of at least {written} elements where an array of {n} is matched"
                );
                errors.push((SRule::Type, span, msg));
                return Pat::Any(None);
            }
            if let Some(b) = binder {
                let msg = format!(
                    "a rest binder `{} @ ..` over an array is not supported in this version: \
                     match a view of the array, `match &arr[..] {{ [a, {} @ ..] => … }}`, where \
                     it binds a slice",
                    b.name, b.name
                );
                errors.push((SRule::Match, *rest_span, msg));
                return Pat::Any(None);
            }
            let mut args = prefix;
            args.extend(std::iter::repeat_n(Rc::new(Pat::Any(None)), n - written));
            args.extend(suffix);
            Pat::Array { span, args }
        }
        _ if prefix.len().max(suffix.len()) > MAX_SIDE => {
            let msg = format!(
                "a slice pattern writes at most {MAX_SIDE} elements on each side of its `..`"
            );
            errors.push((SRule::Match, span, msg));
            Pat::Any(None)
        }
        _ => Pat::Slice {
            span,
            prefix,
            rest: Some(binder.clone()),
            suffix,
        },
    }
}

/// A path as the source writes it.
fn written(path: &[Ident]) -> String {
    (path.iter())
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

/// `ty` through every borrow.
fn strip_borrows(mut ty: &ITy) -> &ITy {
    while let ITy::Borrow(_, inner, _) = ty {
        ty = inner;
    }
    ty
}

/// The binders of `p`; reports a name bound twice in one alternative and alternatives that
/// bind different names.
fn check_binders(p: &Pat, seen: &mut HashSet<String>, errors: &mut Vec<PatError>) {
    fn bind(b: &Ident, seen: &mut HashSet<String>, errors: &mut Vec<PatError>) {
        if !seen.insert(b.name.clone()) {
            errors.push((
                SRule::Match,
                b.span,
                format!("`{}` is bound twice in one pattern", b.name),
            ));
        }
    }
    match p {
        Pat::Any(Some(b)) => bind(b, seen, errors),
        Pat::At(b, p) => {
            bind(b, seen, errors);
            check_binders(p, seen, errors);
        }
        Pat::Any(None) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => {}
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
            for a in args {
                check_binders(a, seen, errors);
            }
        }
        Pat::Slice {
            prefix,
            rest,
            suffix,
            ..
        } => {
            for a in prefix {
                check_binders(a, seen, errors);
            }
            if let Some(Some(b)) = rest {
                bind(b, seen, errors);
            }
            for a in suffix {
                check_binders(a, seen, errors);
            }
        }
        Pat::Or(alts) => {
            let before = seen.clone();
            let mut first: Option<HashSet<String>> = None;
            for a in alts {
                let mut s = before.clone();
                check_binders(a, &mut s, errors);
                match &first {
                    None => first = Some(s),
                    Some(f) if *f != s => {
                        let missing = f
                            .symmetric_difference(&s)
                            .min()
                            .cloned()
                            .unwrap_or_default();
                        let span = a.span().unwrap_or(Span::default());
                        errors.push((
                            SRule::Match,
                            span,
                            format!("`{missing}` is not bound in every alternative"),
                        ));
                    }
                    Some(_) => {}
                }
            }
            if let Some(f) = first {
                *seen = f;
            }
        }
    }
}

pub(in crate::surface::lower) fn enums_of(env: &Env, pats: &[Pat]) -> Enums {
    fn walk(env: &Env, p: &Pat, out: &mut Enums) {
        match p {
            Pat::Ctor { en, args, .. } => {
                if !out.contains_key(en) {
                    let variants = ((env.decls.enum_decl(en).expect("declared")).variants.iter())
                        .map(|v| (v.name.clone(), v.fields.len()))
                        .collect();
                    out.insert(en.clone(), variants);
                }
                for a in args {
                    walk(env, a, out);
                }
            }
            Pat::Or(ps) => ps.iter().for_each(|a| walk(env, a, out)),
            Pat::Struct { args, .. } | Pat::Array { args, .. } => {
                args.iter().for_each(|a| walk(env, a, out))
            }
            Pat::Slice { prefix, suffix, .. } => {
                prefix.iter().chain(suffix).for_each(|a| walk(env, a, out))
            }
            Pat::At(_, a) => walk(env, a, out),
            Pat::Any(_) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => {}
        }
    }
    let mut out = Enums::new();
    for p in pats {
        walk(env, p, &mut out);
    }
    out
}
