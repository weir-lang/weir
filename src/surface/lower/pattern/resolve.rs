//! A `match`'s patterns resolved (surface.md §5 "Patterns"): each arm's AST pattern to a `Pat`,
//! its paths to the variants, structs and constants `env` declares, its literals checked against
//! the scrutinee's type, and its binders checked; and the enums the resolved patterns name.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::super::SRule;
use super::super::super::read::ast::{self, Ident};
use super::super::env::{Env, subst_for};
use super::super::ity::{ITy, subst_ty_to_ity};
use super::constant::{const_at, const_pat};
use super::{Enums, IntDom, MAX_SEGMENTS, MAX_SIDE, Pat, PatError, SliceStep};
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
/// needs it (`needs_type`): a bare `V` its enum declares is that variant, whatever a name in
/// scope is, and `E::V` is by it where no name in scope is it (decision 4295).
pub(in crate::surface::lower) fn resolve(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let pat = match p {
        ast::Pattern::Ref(q, span) => ref_pat(env, (q, *span), self_head, ty, errors, true),
        _ => resolve_inner(env, p, self_head, ty, errors),
    };
    let mut seen = HashSet::new();
    check_binders(&pat, &mut seen, errors);
    pat
}

/// Whether `p` writes a variant `V` or `E::V` that no name in scope resolves, a bare `V` that
/// several enums declare, a `const`, an integer pattern, whose coverage the type's values bound,
/// or an array pattern, which is a slice's at a view, so the scrutinee's type may (`resolve`).
pub(in crate::surface::lower) fn needs_type(env: &Env, p: &ast::Pattern) -> bool {
    match p {
        ast::Pattern::Variant { path, args, .. } => {
            !env.peek_variant_path(path)
                || matches!(path.as_slice(), [v] if env.decls.several_variants(&v.name))
                || args.iter().flatten().any(|a| needs_type(env, a))
        }
        ast::Pattern::Struct { path, fields, .. } => {
            let variant = match path.as_slice() {
                [v] => {
                    env.decls.names_variant(&v.name)
                        && (!env.peek_variant_path(path) || env.decls.several_variants(&v.name))
                }
                _ => !env.peek_variant_path(path),
            };
            variant || fields.iter().any(|(_, a)| needs_type(env, a))
        }
        // `()` checks it stands at `()` (decision 9440).
        ast::Pattern::Tuple(parts, _) if parts.is_empty() => true,
        ast::Pattern::Tuple(parts, _) => parts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::Array(..) | ast::Pattern::Reflect { binder: None, .. } => true,
        ast::Pattern::Or(alts, _) => alts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::At(_, p, _) => needs_type(env, p),
        ast::Pattern::Binder(id) => env.const_named(id.span.file, &id.name).is_some(),
        // `&p` checks it stands at a borrow.
        ast::Pattern::Int(..) | ast::Pattern::Range { .. } | ast::Pattern::Ref(..) => true,
        _ => false,
    }
}

/// An integer literal pattern's interval at `ty` (its suffix's, when it has one): `S-Type`
/// when the type is known and `v` lies outside it.
pub(super) fn int_pat(
    (lo, hi): (i128, i128),
    suf: Option<IntTy>,
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let t = suf
        .map(ITy::Fixed)
        .or_else(|| ty.map(|t| matched(t).clone()));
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

/// A range's end as a literal: a `const`'s is its value; `None`, reported, where it has none.
fn range_end(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Option<ast::Pattern> {
    let ast::Pattern::Variant { path, span, .. } = p else {
        return Some(p.clone());
    };
    let Some(core) = const_at(env, path, self_head) else {
        let msg = format!(
            "`{}` names no `const`: a range pattern's ends are literals and `const`s",
            written(path)
        );
        errors.push((SRule::Name, *span, msg));
        return None;
    };
    match const_pat(env, &core, path, *span, ty, errors) {
        Pat::Int { lo, suf, .. } => Some(ast::Pattern::Int(lo, suf, *span)),
        Pat::Char { lo, .. } => {
            let c = u32::try_from(lo).ok().and_then(char::from_u32);
            Some(ast::Pattern::Char(c.expect("a `char`'s value"), *span))
        }
        Pat::Any(_) => None,
        _ => {
            let msg = "a range pattern's ends are both integers or both `char`s";
            errors.push((SRule::Type, *span, msg.to_string()));
            None
        }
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
            .or_else(|| ty.map(|t| matched(t).clone())))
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

pub(super) fn resolve_inner(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    match p {
        ast::Pattern::Wildcard(_) => Pat::Any(None),
        ast::Pattern::Binder(id) => {
            let path = std::slice::from_ref(id);
            match const_at(env, path, self_head) {
                Some(core) => const_pat(env, &core, path, id.span, ty, errors),
                None => Pat::Any(Some(id.clone())),
            }
        }
        ast::Pattern::Int(v, suf, span) => int_pat((*v, *v), *suf, *span, ty, errors),
        ast::Pattern::Range {
            lo,
            hi,
            inclusive,
            span,
        } => {
            let mut end = |p: &Option<Box<ast::Pattern>>| match p {
                Some(p) => range_end(env, p, self_head, ty, errors).map(Some),
                None => Some(None),
            };
            let (Some(lo), Some(hi)) = (end(lo), end(hi)) else {
                return Pat::Any(None);
            };
            range_pat((lo.as_ref(), hi.as_ref(), *inclusive), *span, ty, errors)
        }
        ast::Pattern::At(b, p, _) => Pat::At(
            b.clone(),
            Rc::new(resolve_inner(env, p, self_head, ty, errors)),
        ),
        ast::Pattern::Ref(p, span) => ref_pat(env, (p, *span), self_head, ty, errors, false),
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
        ast::Pattern::Rest(..) | ast::Pattern::Segment { .. } => {
            unreachable!("the parser makes a rest or a segment an array pattern's element")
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
            let konst = match args {
                None => const_at(env, path, self_head),
                Some(_) => None,
            };
            // `Self::V` is a variant of the enum `Self` names, as `E::V` written out is.
            let self_variant = match (path.as_slice(), self_head) {
                ([s, v], Some(head)) if s.name == "Self" => env.type_variant(head, v),
                _ => None,
            };
            // A bare name is first the variant of the enum matched (surface.md §11).
            let bare = match (path.as_slice(), ty) {
                ([_], Some(t)) => env.variant_of_type(path, matched(t)),
                _ => None,
            };
            if let Some(core) = konst {
                let Some((en, _)) = self_variant.or(bare) else {
                    return const_pat(env, &core, path, *span, ty, errors);
                };
                let en = env.scope.declared_name(&en);
                let msg = format!(
                    "`{written}` is both a `const` in scope and a variant of `{en}`, the type matched: write the variant `{en}::{written}`, or test the `const` in a guard, `x if x == {written}`"
                );
                errors.push((SRule::Name, *span, msg));
                return Pat::Any(None);
            }
            let resolved = (self_variant.or(bare))
                .or_else(|| env.resolve_variant_path(path))
                .or_else(|| {
                    (path.len() > 1 && env.report.clean_since(reported))
                        .then(|| env.variant_of_type(path, matched(ty?)))
                        .flatten()
                });
            let Some((en, variant)) = resolved else {
                // `N(p, …)`, `N` a tuple struct: what a variant's lookup reported is not of it.
                if let Some(parts) = args
                    && let Some(arity) = tuple_struct(env, path, self_head)
                {
                    env.report.drop_errors_since(reported);
                    return tuple_struct_pat(
                        env,
                        (path, parts, *span),
                        arity,
                        self_head,
                        ty,
                        errors,
                    );
                }
                if env.report.clean_since(reported) {
                    let msg = format!("unknown variant `{written}`{}", env.variant_hint(path));
                    errors.push((SRule::Name, *span, msg));
                }
                return Pat::Any(None);
            };
            let (names, field_tys) = payload_of(env, &en, &variant, ty);
            let arity = field_tys.len();
            let args: Vec<Rc<Pat>> = (args.iter().flatten().enumerate())
                .map(|(i, a)| {
                    let ty = field_tys.get(i).and_then(Option::as_ref);
                    Rc::new(resolve_inner(env, a, self_head, ty, errors))
                })
                .collect();
            if !names.is_empty() {
                let msg = format!(
                    "variant `{written}` names its fields, so its pattern does: `{written} {{ {} }}`, `..` for those it leaves out",
                    names.join(", ")
                );
                errors.push((SRule::Match, *span, msg));
                return Pat::Any(None);
            }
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
            let braces = (&fields[..], *rest, *span);
            let st = match (path.as_slice(), self_head) {
                ([one], Some(s)) if one.name == "Self" => Some(s.to_string()),
                _ => match braced(env, path, self_head, ty) {
                    Some(Braced::Variant(en, variant)) => {
                        let (names, tys) = payload_of(env, &en, &variant, ty);
                        if names.is_empty() {
                            for (_, p) in fields {
                                resolve_inner(env, p, self_head, None, errors);
                            }
                            let form = match tys.len() {
                                0 => format!("has no fields: its pattern is its name, `{written}`"),
                                n => format!(
                                    "has fields by position: its pattern is `{written}({})`",
                                    vec!["_"; n].join(", ")
                                ),
                            };
                            let msg = format!("variant `{written}` {form}");
                            errors.push((SRule::Match, *span, msg));
                            return Pat::Any(None);
                        }
                        let owner = ("variant", variant.as_str(), written.as_str());
                        let fields = (names.iter().map(String::as_str)).zip(tys).collect();
                        let args = field_pats(env, owner, fields, braces, self_head, errors);
                        return Pat::Ctor {
                            en,
                            variant,
                            span: *span,
                            args,
                        };
                    }
                    Some(Braced::Item(st)) => Some(st),
                    None => None,
                },
            };
            let Some(decl) = st.as_ref().and_then(|s| env.decls.struct_decl(s)).cloned() else {
                if env.report.clean_since(reported) {
                    let msg = format!(
                        "unknown struct or variant `{written}`{}",
                        env.variant_hint(path)
                    );
                    errors.push((SRule::Name, *span, msg));
                }
                return Pat::Any(None);
            };
            let st = st.expect("resolved");
            // Each field's type at the scrutinee's instance, for the variants inside.
            let tys = match ty {
                Some(ty) => struct_fields(env, &st, ty),
                None => vec![None; decl.fields.len()],
            };
            let tys = (decl.fields.iter().map(|f| f.name.as_str()))
                .zip(tys)
                .collect();
            let owner = ("struct", st.as_str(), written.as_str());
            let args = field_pats(env, owner, tys, braces, self_head, errors);
            Pat::Struct {
                st,
                written,
                span: *span,
                fields: decl.fields.iter().map(|f| f.name.clone()).collect(),
                args,
            }
        }
    }
}

/// What the head of a braced pattern names.
enum Braced {
    /// `(enum, variant)`, by Core W names.
    Variant(String, String),
    /// Any other item, by its Core W name.
    Item(String),
}

/// What `path { … }` names at a position of type `ty`, resolved as the head of `path(…)` is: a
/// bare name is first the variant of the enum matched (surface.md §11). `None` where nothing
/// is, which may be reported.
fn braced(
    env: &mut Env,
    path: &[Ident],
    self_head: Option<&str>,
    ty: Option<&ITy>,
) -> Option<Braced> {
    let of_type = |env: &mut Env| env.variant_of_type(path, matched(ty?));
    let known = match (path, self_head) {
        ([s, v], Some(head)) if s.name == "Self" => env.type_variant(head, v),
        ([_], _) => of_type(env),
        _ => None,
    };
    if let Some((en, v)) = known {
        return Some(Braced::Variant(en, v));
    }
    let reported = env.report.mark();
    let item = match env.resolve_item_path(path) {
        Some(id) => id.name,
        None => {
            // `E::V` of an enum the file does not name (decision 4295).
            let (en, v) = (path.len() > 1).then(|| of_type(env)).flatten()?;
            env.report.drop_errors_since(reported);
            return Some(Braced::Variant(en, v));
        }
    };
    Some(match env.decls.variant(&item) {
        Some((en, _)) => Braced::Variant(en.clone(), item),
        None => Braced::Item(item),
    })
}

/// Each field's type of struct `st` at the instance `ty`; none where `ty` is of another.
pub(super) fn struct_fields(env: &Env, st: &str, ty: &ITy) -> Vec<Option<ITy>> {
    let decl = env.decls.struct_decl(st).expect("declared");
    let sub = match matched(ty) {
        ITy::Named(n, _, targs) if n == st => Some(subst_for(&decl.tparams, targs)),
        _ => None,
    };
    (decl.fields.iter())
        .map(|f| sub.as_ref().map(|sub| subst_ty_to_ity(&f.ty, sub)))
        .collect()
}

/// The field names of variant `variant` of enum `en` (none where they are positional), and each
/// field's type at the instance `ty`, the scrutinee's, for the variants inside; no type where the
/// scrutinee is of another.
pub(super) fn payload_of(
    env: &Env,
    en: &str,
    variant: &str,
    ty: Option<&ITy>,
) -> (Vec<String>, Vec<Option<ITy>>) {
    let decl = env.decls.enum_decl(en).expect("declared");
    let Some(i) = env.decls.variant_index(en, variant) else {
        return (Vec::new(), Vec::new());
    };
    let v = &decl.variants[i];
    let sub = match ty.map(matched) {
        Some(ITy::Named(n, _, targs)) if n == en => Some(subst_for(&decl.tparams, targs)),
        _ => None,
    };
    let tys = (v.fields.iter())
        .map(|(t, _)| sub.as_ref().map(|sub| subst_ty_to_ity(t, sub)))
        .collect();
    (v.names.clone(), tys)
}

/// The patterns `{ f: p, g, .. }` gives the fields `declared` of `owner`, in declared order, `_`
/// for each it leaves to `..`. `owner` is what it is, its Core W name and its name as written.
fn field_pats(
    env: &mut Env,
    (what, core, written): (&str, &str, &str),
    declared: Vec<(&str, Option<ITy>)>,
    (fields, rest, span): (&[(Ident, ast::Pattern)], bool, Span),
    self_head: Option<&str>,
    errors: &mut Vec<PatError>,
) -> Vec<Rc<Pat>> {
    let mut args: Vec<Option<Rc<Pat>>> = vec![None; declared.len()];
    // The first of a name declared twice.
    let field_ix: HashMap<&str, usize> = (declared.iter().enumerate().rev())
        .map(|(i, (n, _))| (*n, i))
        .collect();
    for (name, p) in fields {
        let at = field_ix.get(name.name.as_str()).copied();
        let field_ty = at.and_then(|i| declared[i].1.as_ref());
        let pat = Rc::new(resolve_inner(env, p, self_head, field_ty, errors));
        match at {
            Some(i) if args[i].is_none() => {
                let target = Target::Field(core.to_string(), name.name.clone());
                env.nav.record_use(name.span, target);
                env.check_field_vis(core, &name.name, name.span);
                args[i] = Some(pat);
            }
            Some(_) => {
                let msg = format!("field `{}` is named twice in one pattern", name.name);
                errors.push((SRule::Match, name.span, msg));
            }
            None => {
                let msg = format!("{what} `{written}` has no field `{}`", name.name);
                errors.push((SRule::Name, name.span, msg));
            }
        }
    }
    // Outside its module a struct's private fields are matched only by `..` (§11).
    let hidden = (env.scope.hidden_fields(core, span.file))
        .map(|v| (v.private.clone(), env.scope.module_display(v.file)));
    let unnamed = |private: bool| -> Vec<String> {
        (declared.iter().zip(&args))
            .filter(|((f, _), a)| {
                a.is_none()
                    && private
                        == hidden
                            .as_ref()
                            .is_some_and(|(h, _)| h.iter().any(|h| h == f))
            })
            .map(|((f, _), _)| format!("`{f}`"))
            .collect()
    };
    let (unnamed, unnamed_private) = (unnamed(false), unnamed(true));
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    if !rest && let Some((_, module)) = hidden.filter(|_| !unnamed_private.is_empty()) {
        let msg = format!(
            "pattern `{written} {{ … }}` must end with `..`: field{} {} of `{written}` {} \
             private to module `{module}`",
            plural(unnamed_private.len()),
            unnamed_private.join(", "),
            if unnamed_private.len() == 1 {
                "is"
            } else {
                "are"
            },
        );
        errors.push((SRule::Match, span, msg));
    } else if !rest && !unnamed.is_empty() {
        let msg = format!(
            "pattern `{written} {{ … }}` does not name field{} {}: name {} or end the pattern \
             with `..`",
            plural(unnamed.len()),
            unnamed.join(", "),
            if unnamed.len() == 1 { "it" } else { "them" },
        );
        errors.push((SRule::Match, span, msg));
    }
    let wild = Rc::new(Pat::Any(None));
    (args.into_iter())
        .map(|a| a.unwrap_or_else(|| wild.clone()))
        .collect()
}

/// `[p, …]` at a position of type `ty`: an array pattern at an array (a rest standing for the
/// elements the length leaves, as Rust's does), a slice pattern at a view (`&[T]`, `&[u8]`)
/// or with a rest or a segment binder where the type is not known; a segment `..[n]` is `n`
/// `_`s, its binder bound to their view (`Pat::Slice`'s `parts`). `S-Match` for two rests, a
/// rest or segment binder over an array (not in this version), a segment of no element and
/// a side of a rest, or a pattern with a segment, past `MAX_SIDE` elements; `S-Type` for more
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
    // The elements each side writes, a segment's counted; checked before any is made.
    let mut segmented = false;
    let mut count = |ps: &[ast::Pattern]| -> u64 {
        (ps.iter())
            .map(|p| match p {
                ast::Pattern::Segment { width, .. } => {
                    segmented = true;
                    *width
                }
                _ => 1,
            })
            .fold(0u64, u64::saturating_add)
    };
    let sides = match rests.first() {
        Some(&at) => [count(&parts[..at]), count(&parts[at + 1..])],
        None => [count(parts), 0],
    };
    if segmented {
        if let Some(p) =
            (parts.iter()).find(|p| matches!(p, ast::Pattern::Segment { width: 0, .. }))
        {
            let msg = "a segment `..[0]` holds no element: its count is at least 1";
            errors.push((SRule::Match, p.span(), msg.to_string()));
            return Pat::Any(None);
        }
        let total = (parts.iter())
            .filter_map(|p| match p {
                ast::Pattern::Segment { width, .. } => Some(*width),
                _ => None,
            })
            .fold(0u64, u64::saturating_add);
        if total > MAX_SEGMENTS {
            let msg = format!(
                "a slice pattern's segments stand for at most {MAX_SEGMENTS} elements together, \
                 not {total}: match the rest as a view, `[head @ ..[4], rest @ ..]`, and take it \
                 apart in the arm"
            );
            errors.push((SRule::Match, span, msg));
            return Pat::Any(None);
        }
        if sides.iter().any(|&s| s > MAX_SIDE as u64) {
            let msg = format!(
                "a slice pattern with a segment holds at most {MAX_SIDE} elements on each side \
                 of its `..`, a segment's counted"
            );
            errors.push((SRule::Match, span, msg));
            return Pat::Any(None);
        }
    }
    let shape = ty.map(matched);
    let elem = match shape {
        Some(ITy::Array(_, t) | ITy::Slice(t)) => Some(&**t),
        _ => None,
    };
    // Each side's elements, a segment's as `_`s, and its segments' binders with their first
    // element's index there and their count.
    let wild = Rc::new(Pat::Any(None));
    let mut segments: [Vec<(Ident, u32, u32, Span)>; 2] = Default::default();
    let mut resolved = |ps: &[ast::Pattern], side: usize| -> Vec<Rc<Pat>> {
        let mut out = Vec::with_capacity(sides[side] as usize);
        for p in ps {
            match p {
                ast::Pattern::Segment {
                    binder,
                    width,
                    span,
                } => {
                    if let Some(b) = binder {
                        segments[side].push((b.clone(), out.len() as u32, *width as u32, *span));
                    }
                    out.extend(std::iter::repeat_n(wild.clone(), *width as usize));
                }
                _ => out.push(Rc::new(resolve_inner(env, p, self_head, elem, errors))),
            }
        }
        out
    };
    let view = matches!(shape, Some(ITy::Slice(_)));
    let array = matches!(shape, Some(ITy::Array(..)));
    let Some(&at) = rests.first() else {
        let args = resolved(parts, 0);
        let [front, _] = segments;
        if array && let Some(seg) = front.first() {
            errors.push(segment_over_array(seg));
            return Pat::Any(None);
        }
        return match view || !front.is_empty() {
            true => Pat::Slice {
                span,
                prefix: args,
                rest: None,
                suffix: Vec::new(),
                parts: (front.into_iter())
                    .map(|(b, lo, w, _)| (b, SliceStep::Front(lo, lo + w)))
                    .collect(),
            },
            false => Pat::Array { span, args },
        };
    };
    let ast::Pattern::Rest(binder, rest_span) = &parts[at] else {
        unreachable!("a rest")
    };
    let (prefix, suffix) = (resolved(&parts[..at], 0), resolved(&parts[at + 1..], 1));
    let [front, back] = segments;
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
            if let Some(seg) = front.first().or(back.first()) {
                errors.push(segment_over_array(seg));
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
        _ => {
            let s = suffix.len() as u32;
            let front = (front.into_iter()).map(|(b, lo, w, _)| (b, SliceStep::Front(lo, lo + w)));
            let back =
                (back.into_iter()).map(|(b, o, w, _)| (b, SliceStep::Back(s - o, s - o - w)));
            Pat::Slice {
                span,
                prefix,
                rest: Some(binder.clone()),
                suffix,
                parts: front.chain(back).collect(),
            }
        }
    }
}

/// A segment's binder over an array, refused as a rest's is: its view is a slice's.
fn segment_over_array((b, _, w, at): &(Ident, u32, u32, Span)) -> PatError {
    let msg = format!(
        "a segment binder `{b} @ ..[{w}]` over an array is not supported in this version: match \
         a view of the array, `match &arr[..] {{ [{b} @ ..[{w}], ..] => … }}`, where it binds a \
         slice",
        b = b.name
    );
    (SRule::Match, *at, msg)
}

/// `&p` (`p` and the `&`'s span), the whole pattern when `top`: `p` at what the borrow points
/// to, no test of its own; each name `p` binds is bound through the borrow (`matches/arms.rs`,
/// `bound_value`). `p` is a name, `_`, a number or a `char`, a range of them, or a variant, which
/// the compiler tests through a borrow, and at the top also a tuple or a struct, which it tests
/// through the scrutinee's borrow;
/// another `p` is refused (surface.md §5).
fn ref_pat(
    env: &mut Env,
    (p, span): (&ast::Pattern, Span),
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
    top: bool,
) -> Pat {
    let pointee = match ty {
        Some(ITy::Borrow(_, t, _)) => Some(&**t),
        Some(t) if !matches!(t, ITy::Var(_) | ITy::Error | ITy::Never) => {
            errors.push((SRule::Type, span, not_a_borrow(t)));
            resolve_inner(env, p, self_head, Some(t), errors);
            return Pat::Any(None);
        }
        _ => None,
    };
    let inner = resolve_inner(env, p, self_head, pointee, errors);
    let refused = match &inner {
        Pat::Struct { .. } if top => None,
        _ => ref_refused(&inner),
    };
    if let Some(kind) = refused {
        let msg = format!(
            "`&` takes a name, `_`, a number, a `char`, a range or a variant (`&x`, `&_`, `&0`, \
             `&Some(x)`), and at the top of a pattern a tuple or a struct (`let &(a, b) = r;`), \
             not {kind} here: bind the borrow \
             (`b`) and test what it points to in the arm (`if *b == …`, `match *b {{ … }}`)"
        );
        errors.push((SRule::Match, span, msg));
        return Pat::Any(None);
    }
    through_borrow(inner)
}

/// `S-Type`'s message for `&p` where a `t` that is no borrow is matched, a borrowing
/// `match &e`'s value told apart.
pub(in crate::surface::lower) fn not_a_borrow(t: &ITy) -> String {
    format!(
        "the pattern `&…` matches a borrow (`&T`, `&mut T`), not `{}`: drop the `&` (in \
         `match &e` the patterns match `e`, which the `match` borrows: a name binds a borrow of \
         its part)",
        t.user_shown()
    )
}

/// What `p` under `&` tests that the compiler does not test through a borrow, as a message
/// names it: `None` for a name, `_`, a number, a `char`, a range and a variant, the forms `&p`
/// takes (surface.md §5).
fn ref_refused(p: &Pat) -> Option<&'static str> {
    match p {
        Pat::Any(_) | Pat::Ctor { .. } | Pat::Int { .. } | Pat::Char { .. } => None,
        Pat::At(_, q) => ref_refused(q),
        Pat::Or(alts) => alts.iter().find_map(|q| ref_refused(q)),
        Pat::Struct { written, .. } if written.starts_with('(') => Some("a tuple"),
        Pat::Struct { .. } => Some("a struct"),
        Pat::Array { .. } | Pat::Slice { .. } => Some("an array or slice"),
        Pat::Bool(..) => Some("a `Bool`"),
        Pat::Str { .. } => Some("a string"),
    }
}

/// `p` under `&`, each binder `x` of it made `x @ _`: one the compiler never binds in a tested
/// variant's own arm (`Field::User`), so the leaf binds it, through the borrow (`bound_value`).
fn through_borrow(p: Pat) -> Pat {
    let all = |ps: Vec<Rc<Pat>>| -> Vec<Rc<Pat>> {
        (ps.into_iter())
            .map(|q| Rc::new(through_borrow(Rc::unwrap_or_clone(q))))
            .collect()
    };
    match p {
        Pat::Any(Some(b)) => Pat::At(b, Rc::new(Pat::Any(None))),
        Pat::At(b, q) => Pat::At(b, Rc::new(through_borrow(Rc::unwrap_or_clone(q)))),
        Pat::Ctor {
            en,
            variant,
            span,
            args,
        } => Pat::Ctor {
            en,
            variant,
            span,
            args: all(args),
        },
        Pat::Struct {
            st,
            written,
            span,
            fields,
            args,
        } => Pat::Struct {
            st,
            written,
            span,
            fields,
            args: all(args),
        },
        Pat::Array { span, args } => Pat::Array {
            span,
            args: all(args),
        },
        Pat::Slice {
            span,
            prefix,
            rest,
            suffix,
            parts,
        } => Pat::Slice {
            span,
            prefix: all(prefix),
            rest,
            suffix: all(suffix),
            parts,
        },
        Pat::Or(alts) => Pat::Or(all(alts)),
        other => other,
    }
}

/// The number of fields of the tuple struct `path` names (`Self` the one `self_head` is), with
/// no report: `None` when it names none.
fn tuple_struct(env: &mut Env, path: &[Ident], self_head: Option<&str>) -> Option<usize> {
    let st = match (path, self_head) {
        ([one], Some(s)) if one.name == "Self" => s.to_string(),
        _ => {
            let reported = env.report.mark();
            let st = env.resolve_item_path(path).map(|id| id.name);
            env.report.drop_errors_since(reported);
            st?
        }
    };
    env.decls.tuple_arity(&st)
}

/// `N(p, …)`, `N` the tuple struct of `arity` fields `path` names: the struct pattern
/// `N { _0: p, … }` (surface.md §5), another number of patterns `S-Match`.
fn tuple_struct_pat(
    env: &mut Env,
    (path, parts, span): (&[Ident], &[ast::Pattern], Span),
    arity: usize,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let written = written(path);
    if parts.len() != arity {
        let msg = format!(
            "tuple struct `{written}` has {arity} field{}; the pattern gives {}",
            if arity == 1 { "" } else { "s" },
            parts.len()
        );
        errors.push((SRule::Match, span, msg));
        return Pat::Any(None);
    }
    let fields = (parts.iter().enumerate())
        .map(|(i, p)| {
            // As a tuple's component, a field the text does not name: navigation there reaches
            // its binder.
            let at = p.span();
            let name = Ident {
                name: format!("_{i}"),
                span: Span { hi: at.lo, ..at },
            };
            (name, p.clone())
        })
        .collect();
    let st = ast::Pattern::Struct {
        path: path.to_vec(),
        fields,
        rest: false,
        span,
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
            written: format!("{written}({})", vec!["_"; arity].join(", ")),
            span,
            fields,
            args,
        },
        other => other,
    }
}

/// A path as the source writes it.
pub(super) fn written(path: &[Ident]) -> String {
    (path.iter())
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

/// The type a pattern that takes a value apart or tests it does so at, at a position of type
/// `ty`: through every borrow and box (surface.md §5).
pub(super) fn matched(mut ty: &ITy) -> &ITy {
    while let ITy::Borrow(_, inner, _) | ITy::Boxed(_, inner) = ty {
        ty = inner;
    }
    ty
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
            parts,
            ..
        } => {
            for a in prefix {
                check_binders(a, seen, errors);
            }
            for (b, _) in parts {
                bind(b, seen, errors);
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
