//! The `canon` table and reflected declarations (R-Canon, R-Reflect, W-FieldLoop): resolution
//! by type and a type's variants and fields, shared by the checker, the interpreter and native
//! lowering so the three agree on what a `canon` installation and a field loop mean.

use super::*;

/// A declaration with type parameters of its own that an installation instantiates, and what
/// it binds them to (R-Canon clause 11, `Checker::canon_uses`).
pub(super) struct CanonUse<'p> {
    decl: &'p CanonDecl,
    sub: Vec<(String, Ty)>,
}

/// The parameter of `decl` its `canon` arguments name twice that `args`, which match them up to
/// regions, instantiate at two types differing in regions, with those types (R-Canon clause 8):
/// the declaration's handler takes both for one, so it must be one.
fn twice_bound(decl: &CanonDecl, args: &[Ty]) -> Option<(String, Ty, Ty)> {
    fn walk(
        pat: &Ty,
        ty: &Ty,
        tps: &[TypeParam],
        sub: &mut Vec<(String, Ty)>,
    ) -> Option<(String, Ty, Ty)> {
        if let Ty::Param(p) = pat
            && TypeParam::types(tps).any(|tp| tp.name == *p)
        {
            return match sub.iter().find(|(n, _)| n == p) {
                Some((_, t)) if t != ty => Some((p.clone(), t.clone(), ty.clone())),
                Some(_) => None,
                None => {
                    sub.push((p.clone(), ty.clone()));
                    None
                }
            };
        }
        (pat.args().zip(ty.args())).find_map(|((_, p), (_, t))| walk(p, t, tps, sub))
    }
    let mut sub = Vec::new();
    (decl.effect_args.iter().zip(args)).find_map(|((p, _), t)| walk(p, t, &decl.tparams, &mut sub))
}

/// The region the capabilities `caps` an installation supplies serve (R-Canon clause 8): the
/// first that serves one, a capability's or a region owner's; `_` when none does, where no
/// handler of the trait is region-bound.
fn served<'c>(ctx: &'c Ctx, caps: &[CapArg]) -> &'c str {
    (caps.iter())
        .find_map(|c| match &c.kind {
            CapArgKind::Name(x) => match ctx.lookup(x) {
                Some(Binding::Cap(i)) => i.sig.region.as_deref(),
                _ => None,
            },
            CapArgKind::Region(o, _) => match ctx.lookup(o) {
                Some(Binding::Local(id)) => match ctx.locals[*id].ty() {
                    Ty::Owner(_, brand, _) => brand.as_deref(),
                    _ => None,
                },
                _ => None,
            },
        })
        .unwrap_or(AMBIENT)
}

/// The form whose domain `loop_domain` reads, for its messages.
#[derive(Clone, Copy)]
enum DomainForm {
    Loop,
    Lit,
    Match,
}

/// What a `comptime for` binder ranges over.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum BinderKind {
    /// `variants<T>()`.
    Variant,
    /// `fields<T>()` (`None`) or `v.fields()` for variant binder `v`.
    Field(Option<String>),
}

/// A `comptime for` binder in scope (W-FieldLoop).
#[derive(Clone, Debug)]
pub(super) struct Binder {
    name: String,
    /// The reflected type.
    of: Ty,
    kind: BinderKind,
    /// The trait effects every field type of `of` has a canonical handler of (R-Reflect).
    traits: Vec<String>,
}

/// The `comptime for` binders in scope, innermost last, and the binders of the by-borrow variant
/// `match`es in scope with the variant binder each views.
#[derive(Clone, Debug, Default)]
pub(super) struct ReflectScope {
    binders: Vec<Binder>,
    views: Vec<(String, String)>,
}

impl ReflectScope {
    fn binder(&self, name: &str) -> Option<&Binder> {
        self.binders.iter().rev().find(|b| b.name == name)
    }
    /// Whether `t` names a field binder's type: a value of it may not outlive the iteration.
    fn field_type_in(&self, t: &Ty) -> Option<&str> {
        if let Ty::Param(p) = t
            && let Some(b) = self.binder(p)
            && b.kind != BinderKind::Variant
        {
            return Some(&b.name);
        }
        t.args().find_map(|(_, a)| self.field_type_in(a))
    }
    /// The type field binder `name` takes a field of: its storage is within that type's.
    pub(super) fn field_owner(&self, name: &str) -> Option<&Ty> {
        (self.binder(name))
            .filter(|b| b.kind != BinderKind::Variant)
            .map(|b| &b.of)
    }
    /// `t` with each field binder in scope its owner, the innermost first: a value of a field's
    /// type is part of a value of its owner's (W-FieldLoop clause 2).
    pub(super) fn owners(&self, t: &Ty) -> Ty {
        (self.binders.iter().rev())
            .filter(|b| b.kind != BinderKind::Variant)
            .fold(t.clone(), |t, b| {
                t.subst_ty(&[(b.name.clone(), b.of.clone())])
            })
    }
}

/// For each declaration of `list` (one effect's, in order), the first earlier one whose `Self`
/// argument `unifies` with its own (R-Canon clause 2). Two named heads of different names never
/// unify, so a declaration of a named head meets only the earlier ones of that name and those of
/// another shape (a parameter, a borrow): N declarations for N types take N tests, not N²/2.
fn first_overlaps(list: &[&CanonDecl]) -> Vec<Option<usize>> {
    let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut other: Vec<usize> = Vec::new();
    let mut out = Vec::with_capacity(list.len());
    for (i, c) in list.iter().enumerate() {
        let meets = |j: usize| {
            let d = list[j];
            match (d.effect_args.first(), c.effect_args.first()) {
                (Some((p, _)), Some((q, _))) => unifies(p, q, &d.tparams, &c.tparams),
                _ => false,
            }
        };
        let name = self_head(c);
        let first = match name {
            // The earlier candidates in order.
            Some(n) => {
                let same = by_name.get(n).map_or(&[][..], Vec::as_slice);
                merged(same, &other).find(|&j| meets(j))
            }
            None => (0..i).find(|&j| meets(j)),
        };
        out.push(first);
        match name {
            Some(n) => by_name.entry(n).or_default().push(i),
            None => other.push(i),
        }
    }
    out
}

/// Whether patterns `p` and `q`, whose type parameters are `pp` and `qp`, have a common instance
/// up to regions (R-Canon clause 1). A parameter matches any sized type: a repeated one is not
/// tied.
fn unifies(p: &Ty, q: &Ty, pp: &[TypeParam], qp: &[TypeParam]) -> bool {
    let param =
        |t: &Ty, ps| matches!(t, Ty::Param(x) if TypeParam::types(ps).any(|tp| tp.name == *x));
    (param(p, pp) && q.is_sized())
        || (param(q, qp) && p.is_sized())
        || (p.same_head_up_to_regions(q)
            && (p.args().zip(q.args())).all(|((_, a), (_, b))| unifies(a, b, pp, qp)))
}

/// How a requirement is opened by the one that needs it (R-Canon clause 5).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Link {
    /// A declaration's bound, resolved with it.
    Bound,
    /// Its handler's trait capability, installed nested in it.
    Cap,
    /// Its handler's parameter's bound, installed only where a clause of the handler asks.
    Lazy,
}

/// A requirement `canon effect<args>` being resolved, the requirement that needed it and how
/// (`link`), and the budget of the resolution they are part of (R-Canon clause 13).
pub(super) struct Open<'a> {
    effect: &'a str,
    args: &'a [Ty],
    /// `effect` and `args` hashed, so a chain is searched for a repeat without comparing types.
    hash: u64,
    up: Option<&'a Open<'a>>,
    link: Link,
    fuel: &'a Fuel,
}

/// `canon effect<args>` hashed, as `Open::hash` and `Fuel::resolved` key it.
fn requirement_hash(effect: &str, args: &[Ty]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (effect, args).hash(&mut h);
    h.finish()
}

/// `f` with `canon` declaration `c`'s own requirement, its parameters abstract, as the one
/// outermost open: what its handler opens is resolved under it (R-Canon clause 5).
fn under_decl<R>(c: &CanonDecl, f: impl FnOnce(&Open<'_>) -> R) -> R {
    let own: Vec<Ty> = c.effect_args.iter().map(|(t, _)| t.clone()).collect();
    let fuel = Fuel::serving(AMBIENT);
    let root = Open {
        effect: &c.effect,
        args: &own,
        hash: requirement_hash(&c.effect, &own),
        up: None,
        link: Link::Cap,
        fuel: &fuel,
    };
    f(&root)
}

/// Why a type argument does not instantiate a type parameter (R-TypeBound clauses 4–5,
/// R-Reflect clause 3, R-Canon clause 5): one test (`bound_misses`), read where code writes an
/// instantiation (`type_args_in`, which reports each miss) and where resolution instantiates a
/// `canon` declaration's parameters (`unresolved_under`, which reads the first).
pub(super) enum Miss<'p> {
    Never,
    /// The argument's `destr`, above the parameter's.
    Destr(Destr),
    Copy,
    /// What a copy of the argument would write through (`copies_write`).
    CopyWrites(&'static str),
    Portable,
    Fix,
    /// The argument may hold a borrow, which an `owned` parameter does not admit.
    Owned,
    /// Why the argument cannot be reflected (`unreflectable_under`).
    Reflect(String),
    /// A `canon(E<τ̄>)` bound's trait, the arguments `canon E<arg, τ̄>` takes, and why it does
    /// not resolve.
    Canon(String, Vec<Ty>, Unresolved<'p>),
}

/// Why `canon E<τ̄>` does not resolve (R-Canon clause 5).
pub(super) enum Unresolved<'p> {
    /// No declaration's arguments match.
    Undeclared,
    /// The requirement is needed again while it is being resolved, every link between nesting
    /// the next in its installation, `bound` whether one is a declaration's bound (decision 520).
    Again { bound: bool },
    /// The one declaration whose arguments match instantiates its parameter `tp` at `arg`,
    /// which misses its bound.
    Param {
        decl: &'p CanonDecl,
        tp: &'p TypeParam,
        arg: Ty,
        miss: Box<Miss<'p>>,
    },
    /// The one declaration whose arguments match names its parameter `tp` twice, where the
    /// instance holds `a` and `b`, one type in two regions: its clauses take them for one
    /// (clause 8).
    Regions {
        decl: &'p CanonDecl,
        tp: String,
        a: Ty,
        b: Ty,
    },
    /// The one declaration whose arguments match names a handler that binds its region `own`
    /// to `want`, where the instance has `region` (clause 8), for the reason `why`.
    Bound {
        decl: &'p CanonDecl,
        own: String,
        region: String,
        want: String,
        why: Binds,
    },
    /// A type parameter `param` resolves through its bound in `_` only, and the row
    /// capabilities serve `region` (clause 8).
    Served { region: String, param: String },
    /// The one declaration whose arguments match names handler `handler`, whose trait capability
    /// `cap` is installed with it at `effect<args>`, which does not resolve for `why` (clause 5).
    Cap {
        decl: &'p CanonDecl,
        cap: &'p str,
        effect: String,
        args: Vec<Ty>,
        why: Box<Unresolved<'p>>,
    },
    /// The one declaration whose arguments match instantiates its handler's parameter `tp` at
    /// `arg`, which misses its `canon` bound (clause 5).
    Handler {
        decl: &'p CanonDecl,
        tp: &'p TypeParam,
        arg: Ty,
        miss: Box<Miss<'p>>,
    },
    /// The resolution spent `CANON_LIMIT` (`Fuel`, clause 13), following the bounds `first` and
    /// `last` (`bound_text`) at the outermost and innermost requirements it had open.
    Limit {
        first: Option<String>,
        last: Option<String>,
    },
}

impl Miss<'_> {
    pub(super) fn rule(&self) -> Rule {
        match self {
            Miss::Reflect(_) => Rule::Reflect,
            Miss::Canon(..) => Rule::Canon,
            _ => Rule::TypeBound,
        }
    }

    /// The diagnostic for `arg` instantiating `tp` of `what`.
    pub(super) fn msg(&self, tp: &TypeParam, arg: &Ty, what: &str) -> String {
        let t = &tp.name;
        match self {
            Miss::Never => format!("`!` cannot instantiate type parameter `{t}` of {what}"),
            Miss::Destr(got) => format!(
                "`{arg}` is `{got}`, which does not satisfy `{t}: {}` of {what}",
                tp_destr(tp)
            ),
            Miss::Copy => format!("`{arg}` is not `copy`, which `{t}: copy` of {what} requires"),
            Miss::CopyWrites(writer) => format!(
                "`{arg}` reaches {writer}, which `{t}: copy` of {what} does not admit: its copies would be writers of the same storage"
            ),
            Miss::Portable => {
                format!("`{arg}` is not `portable`, which `{t}: portable` of {what} requires")
            }
            Miss::Fix => format!(
                "`{arg}` is `fix`, which movable `{t}` of {what} does not admit (declare `{t}: fix`)"
            ),
            Miss::Owned if matches!(arg, Ty::Param(_)) => {
                format!("`{arg}` may hold a borrow, which `{t}: owned` of {what} does not admit")
            }
            Miss::Owned => format!(
                "`{arg}` may hold a borrow, which `{t}: owned` of {what} does not admit: hand it a value that holds none (a copy of what the borrow reaches, an index into its storage, or an owned box)"
            ),
            Miss::Reflect(why) => {
                let rb = tp.bound.reflect.as_ref().map(reflect_bound_text);
                format!(
                    "`{arg}` does not satisfy `{t}: {}` of {what}: {why}",
                    rb.unwrap_or_default()
                )
            }
            Miss::Canon(e, args, why) => {
                let bound = fmt_effect(e, &args[1..]);
                why.unserved(
                    e,
                    args,
                    &format!("to serve `{t}: canon({bound})` of {what}"),
                )
                .unwrap_or_else(|| {
                    format!(
                        "no canonical handler of `{}` serves `{t}: canon({bound})` of {what}{}",
                        fmt_effect(e, args),
                        why.because()
                    )
                })
            }
        }
    }

    /// The trait and arguments nothing declares, when that is what it comes down to, and how many
    /// requirements lie between.
    pub(super) fn root(&self) -> Option<Root<'_>> {
        match self {
            Miss::Canon(e, args, why) => why.root(e, args),
            _ => None,
        }
    }

    /// `msg` as a surface program's author reads it where `tp`, among `tparams`, is the hidden
    /// parameter of an associated type (`I__Item`, surface `hidden_name`): it prints as `I::Item`,
    /// and a `canon` miss at a borrow names the bound on its referent instead
    /// (`I: Iterator<Item = &T>, T: Display`). `None` for any other parameter.
    pub(super) fn surface_msg(
        &self,
        (tp, tparams): (&TypeParam, &[TypeParam]),
        arg: &Ty,
        what: &str,
    ) -> Option<String> {
        let (owner, assoc) = tp.name.split_once("__")?;
        let shown = TypeParam {
            name: format!("{owner}::{assoc}"),
            ..tp.clone()
        };
        let msg = self.msg(&shown, arg, what);
        let (Miss::Canon(e, args, _), Ty::Borrow(..)) = (self, arg) else {
            return Some(msg);
        };
        let names = |(t, _): &(Ty, Span)| matches!(t, Ty::Param(p) if *p == tp.name);
        let bound = (TypeParam::types(tparams).find(|o| o.name == owner))
            .and_then(|o| o.bound.canon.iter().find(|c| c.args.iter().any(names)));
        let Some(bound) = bound else {
            return Some(msg);
        };
        // The referent's parameter takes a name none of `tparams` has.
        let taken = |n: &str| tparams.iter().any(|tp| tp.name == n);
        let fresh = (["T", "U", "V", "W"].into_iter().map(String::from))
            .chain((1..).map(|i| format!("T{i}")))
            .find(|n| !taken(n))
            .expect("unbounded");
        Some(format!(
            "{msg}: `{owner}::{assoc}` is a borrow here; bound its referent instead, `{owner}: {}<{assoc} = &{fresh}>, {fresh}: {}`",
            bound.effect,
            fmt_effect(e, &args[1..])
        ))
    }
}

/// A requirement no declaration serves, and how many it is below the one asked for.
pub(super) type Root<'a> = (&'a str, &'a [Ty], usize);

impl Unresolved<'_> {
    /// The innermost requirement of `canon effect<args>`, unresolved for `self`, where no
    /// declaration serves it: what is to be written, and how many lie between.
    pub(super) fn root<'a>(&'a self, effect: &'a str, args: &'a [Ty]) -> Option<Root<'a>> {
        let (e, root, n) = match self {
            Unresolved::Undeclared => return Some((effect, args, 0)),
            Unresolved::Param { miss, .. } => miss.root()?,
            // What installs a handler that lacks it is named (decision 11641).
            Unresolved::Handler { .. }
            | Unresolved::Cap { .. }
            | Unresolved::Again { .. }
            | Unresolved::Regions { .. }
            | Unresolved::Bound { .. }
            | Unresolved::Served { .. }
            | Unresolved::Limit { .. } => return None,
        };
        Some((e, root, n + 1))
    }

    /// The message of `canon effect<args>`, needed `use_`, when it lacks another's: that one
    /// first, then the use, and not what lies between them.
    pub(super) fn unserved(&self, effect: &str, args: &[Ty], use_: &str) -> Option<String> {
        let (e, root, n) = self.root(effect, args)?;
        // What a borrow borrows from has no part in it.
        let shown = |e, args: &[Ty]| {
            let args: Vec<Ty> = args.iter().map(Ty::without_origins).collect();
            fmt_effect(e, &args)
        };
        (n != 0).then(|| {
            format!(
                "no canonical handler of `{}`: `{}` needs it {use_}",
                shown(e, root),
                shown(effect, args)
            )
        })
    }

    /// What a message that `canon E<τ̄>` does not resolve adds: nothing when no declaration
    /// serves it, else the parameter of the matching one whose instance misses its bound.
    pub(super) fn because(&self) -> String {
        match self {
            Unresolved::Undeclared | Unresolved::Again { bound: true } => String::new(),
            Unresolved::Again { bound: false } => {
                ": it is needed again while it is installed, each capability nested in the last, without end".into()
            }
            Unresolved::Param {
                decl,
                tp,
                arg,
                miss,
            } => {
                let what = format!("`canon {}<{}>`", decl.effect, show_args(&decl.effect_args));
                format!(
                    ": {what} matches it at `{} = {arg}`, and {}",
                    tp.name,
                    miss.msg(tp, arg, &what)
                )
            }
            Unresolved::Regions { decl, tp, a, b } => format!(
                ": `canon {}<{}>` names `{tp}` twice, which this instance holds as `{a}` and `{b}`, in other regions, while its handler takes them for one type",
                decl.effect,
                show_args(&decl.effect_args)
            ),
            Unresolved::Bound {
                decl,
                own,
                region,
                want,
                why,
            } => {
                let h = format!(
                    "canonical handler `{}` of `canon {}<{}>`",
                    decl.handler,
                    decl.effect,
                    show_args(&decl.effect_args)
                );
                match why {
                    Binds::Twice => format!(
                        ": {h} takes the two places it names `{own}` in one region, and this instance holds them in `{want}` and `{region}`"
                    ),
                    Binds::Fixed => {
                        format!(
                            ": {h} handles a type in `{own}`, and the instance is in `{region}`"
                        )
                    }
                    Binds::Grows => format!(
                        ": {h} grows or makes the instance in the region its row capabilities serve, `{want}` here, and the instance is in `{region}`: install it with capabilities serving `{region}`"
                    ),
                }
            }
            Unresolved::Served { region, param } => format!(
                ": the capabilities supplied serve `{region}`, and `{param}`'s instance may have a canonical handler that grows or makes it in that region, which each instantiation holds to `_`: supply capabilities serving `_`"
            ),
            Unresolved::Cap {
                decl,
                cap,
                effect,
                args,
                why,
            } => format!(
                ": `canon {}<{}>` installs its handler `{}`'s trait capability `{cap}` at `{}`, which does not resolve{}",
                decl.effect,
                show_args(&decl.effect_args),
                decl.handler,
                fmt_effect(effect, args),
                why.because()
            ),
            Unresolved::Handler {
                decl,
                tp,
                arg,
                miss,
            } => {
                let what = format!("handler `{}`", decl.handler);
                format!(
                    ": `canon {}<{}>` installs {what} at `{} = {arg}`, and {}",
                    decl.effect,
                    show_args(&decl.effect_args),
                    tp.name,
                    miss.msg(tp, arg, &what)
                )
            }
            Unresolved::Limit { first, last } => {
                let chain = match (first, last) {
                    (Some(first), Some(last)) => {
                        format!(": it followed {first} first and {last} last")
                    }
                    _ => String::new(),
                };
                format!(
                    ": its resolution did not end within the limit (R-Canon clause 13: {CANON_LIMIT} type constructors matched){chain}"
                )
            }
        }
    }
}

impl<'p> Checker<'p> {
    /// R-Canon clause 5, read where the types are abstract: `canon effect<args>` resolves at
    /// every instantiation. A type parameter resolves through its `canon` bound, a field
    /// binder through its loop's `reflect` bound, anything else through the declaration whose
    /// arguments match, which it instantiates: each parameter's instance meets the parameter's
    /// bound as a written type argument does (`bound_misses`), `canon` ones resolving in turn.
    /// Resolution is inductive: a requirement met only by itself (`canon<T: canon(E)> E<T>`)
    /// does not resolve (decision 520), unless a handler's parameter's bound lies on the cycle
    /// (`Link::Lazy`). A region-bound handler resolves only where the
    /// instance's regions it names `_` are `served`, the region the installation's row
    /// capabilities serve, and through a type parameter's bound only where they serve `_`,
    /// which each instantiation then holds the type argument to (clause 8). `None` when it
    /// resolves.
    pub(super) fn canon_unresolved(
        &self,
        effect: &str,
        args: &[Ty],
        served: &str,
    ) -> Option<Unresolved<'p>> {
        self.unresolved_under(effect, args, None, served, Link::Bound)
    }

    /// `canon_unresolved` for a trait capability of the handler of `canon` declaration `c`,
    /// under `c`'s own requirement.
    fn cap_unresolved(&self, c: &CanonDecl, effect: &str, args: &[Ty]) -> Option<Unresolved<'p>> {
        under_decl(c, |root| {
            self.unresolved_under(effect, args, Some(root), AMBIENT, Link::Cap)
        })
    }

    /// `canon_unresolved` while resolving the requirements `open`, innermost first, which
    /// opened this one by `link`.
    fn unresolved_under(
        &self,
        effect: &str,
        args: &[Ty],
        open: Option<&Open<'_>>,
        served: &str,
        link: Link,
    ) -> Option<Unresolved<'p>> {
        if let [Ty::Param(p), ..] = args
            && let Some(tp) = tp_lookup(self.scope.tparams.tps(), p)
            && (tp.bound.canon.iter()).any(|c| {
                c.effect == effect
                    && Ty::same_up_to_regions(
                        &self.canon_bound_args(c, &args[0], &[], AMBIENT),
                        &self.effect_args(effect, args.to_vec()),
                    )
            })
        {
            // Each instantiation resolves it in `_` (`bound_misses`).
            if served != AMBIENT && self.idx.may_bind(effect) {
                return Some(Unresolved::Served {
                    region: served.to_string(),
                    param: p.clone(),
                });
            }
            return None;
        }
        if let [Ty::Param(p)] = args
            && let Some(b) = self.reflect.binder(p)
            && b.kind != BinderKind::Variant
        {
            if !b.traits.iter().any(|t| t == effect) {
                return Some(Unresolved::Undeclared);
            }
            // Each instantiation resolves its field types in `_` (`unreflectable_under`).
            if served != AMBIENT && self.idx.may_bind(effect) {
                return Some(Unresolved::Served {
                    region: served.to_string(),
                    param: p.clone(),
                });
            }
            return None;
        }
        // At a `canon` declaration, its handler's arguments meet their parameters' bounds under
        // its own requirement, which the handler asks for only where a clause installs it.
        if open.is_none()
            && let Some(c) = self.scope.canon_decl
        {
            return under_decl(c, |root| {
                self.unresolved_under(effect, args, Some(root), served, Link::Lazy)
            });
        }
        let fresh;
        let fuel = match open {
            Some(o) => o.fuel,
            None => {
                fresh = Fuel::serving(served);
                &fresh
            }
        };
        // A requirement needed again while it is being resolved does not resolve where every
        // link between installs the next nested in it (decision 520); across a handler's
        // parameter's bound it is recursion, and met. One that never repeats spends its fuel.
        let hash = requirement_hash(effect, args);
        let (mut lazy, mut bound) = (link == Link::Lazy, link == Link::Bound);
        let mut up = open;
        while let Some(o) = up {
            if o.hash == hash && o.effect == effect && o.args == args {
                fuel.again();
                return (!lazy).then_some(Unresolved::Again { bound });
            }
            lazy |= o.link == Link::Lazy;
            bound |= o.link == Link::Bound;
            up = o.up;
        }
        if fuel.resolved(hash, effect, args) {
            return None;
        }
        let here = Open {
            effect,
            args,
            hash,
            up: open,
            link,
            fuel,
        };
        let agains = fuel.agains();
        let why = self.unresolved_at(&here, served);
        if why.is_none() && fuel.agains() == agains {
            fuel.keep_resolved(hash, effect, args);
        }
        why
    }

    /// `unresolved_under` at the requirement `here`, once it is no repeat: the declaration
    /// serving it, its parameters' bounds and what installing its handler opens.
    fn unresolved_at(&self, here: &Open<'_>, served: &str) -> Option<Unresolved<'p>> {
        let (effect, args, fuel) = (here.effect, here.args, here.fuel);
        let spent = || {
            let (first, last) = fuel.chain();
            Some(Unresolved::Limit { first, last })
        };
        let Some((decl, sub)) =
            self.idx
                .canon_match(effect, args, &|p, e| self.scope_args(p, e), fuel)
        else {
            return if fuel.out() {
                spent()
            } else {
                Some(Unresolved::Undeclared)
            };
        };
        if let Some((tp, a, b)) = twice_bound(decl, args) {
            return Some(Unresolved::Regions { decl, tp, a, b });
        }
        if let Some((own, region, want, why)) =
            self.idx.unbound(decl, args, served, self.ambient_reg())
        {
            return Some(Unresolved::Bound {
                decl,
                own,
                region,
                want,
                why,
            });
        }
        // It was checked with its parameters abstract under their bounds.
        let mut needed: Vec<(&str, Vec<Ty>)> = Vec::new();
        for tp in TypeParam::types(&decl.tparams) {
            let Some(t) = sub.iter().find(|(n, _)| *n == tp.name).map(|(_, t)| t) else {
                continue;
            };
            let mut misses = self.bound_misses(tp, t, &sub, Some(here), served);
            if fuel.out() {
                if let Some(c) = (misses.iter()).find_map(|m| match m {
                    Miss::Canon(e, ..) => tp.bound.canon.iter().find(|c| c.effect == *e),
                    _ => None,
                }) {
                    fuel.note(|| bound_text(decl, tp, c));
                }
                return spent();
            }
            if !misses.is_empty() {
                return Some(Unresolved::Param {
                    decl,
                    tp,
                    arg: t.clone(),
                    miss: Box::new(misses.swap_remove(0)),
                });
            }
            for c in &tp.bound.canon {
                needed.push((&c.effect, self.canon_bound_args(c, t, &sub, served)));
            }
        }
        // Installing it installs its handler's trait capabilities nested in it, and its handler's
        // parameters' `canon` instances where a clause asks for them (clause 5). What repeats a
        // declaration's bound's requirement was resolved just above; what names an undetermined
        // parameter, at the declaration, abstract.
        let h = self.idx.handler(&decl.handler)?;
        let targs = self.idx.canon_targs(decl, &sub, &args[0], served);
        let open_params: Vec<&str> = (TypeParam::types(&decl.tparams))
            .filter(|tp| sub.iter().all(|(n, _)| *n != tp.name))
            .map(|tp| tp.name.as_str())
            .collect();
        let skip = |needed: &[(&str, Vec<Ty>)], e: &str, a: &[Ty]| {
            a.iter().any(|t| open_params.iter().any(|p| mentions(t, p)))
                || (needed.iter()).any(|(n, b)| *n == e && Ty::same_up_to_regions(b, a))
        };
        let hsub = subst_for(&h.tparams, &targs);
        for (tp, t) in TypeParam::types(&h.tparams).zip(&targs) {
            for c in &tp.bound.canon {
                let a = self.canon_bound_args(c, t, &hsub, served);
                if skip(&needed, &c.effect, &a) {
                    continue;
                }
                let why = self.unresolved_under(&c.effect, &a, Some(here), served, Link::Lazy);
                if fuel.out() {
                    fuel.note(|| handler_bound_text(h, tp, c));
                    return spent();
                }
                if let Some(why) = why {
                    return Some(Unresolved::Handler {
                        decl,
                        tp,
                        arg: t.clone(),
                        miss: Box::new(Miss::Canon(c.effect.clone(), a, why)),
                    });
                }
            }
        }
        for (c, cc) in h.caps.iter().zip(self.idx.canon_caps(h, &targs)) {
            let CanonCap::Trait(e, a) = cc else {
                continue;
            };
            let a = self.effect_args(&e, a);
            if skip(&needed, &e, &a) {
                continue;
            }
            let why = self.unresolved_under(&e, &a, Some(here), served, Link::Cap);
            if fuel.out() {
                fuel.note(|| cap_text(h, c));
                return spent();
            }
            if let Some(why) = why {
                return Some(Unresolved::Cap {
                    decl,
                    cap: &c.name,
                    effect: e,
                    args: a,
                    why: Box::new(why),
                });
            }
        }
        None
    }

    /// The arguments of trait `effect` type parameter `p` in scope is bounded `canon(effect<…>)`
    /// by, `p` first, which its instances' declarations give (R-Canon clause 5).
    pub(super) fn scope_args(&self, p: &str, effect: &str) -> Option<Vec<Ty>> {
        let tp = tp_lookup(self.scope.tparams.tps(), p)?;
        let c = tp.bound.canon.iter().find(|c| c.effect == effect)?;
        Some(self.canon_bound_args(c, &Ty::Param(p.to_string()), &[], AMBIENT))
    }

    /// Each way `t` fails to instantiate `tp` (R-TypeBound clauses 4–5, R-Reflect, R-Canon
    /// clause 5), its `canon` and `reflect` requirements resolving under `open`, `canon` ones in
    /// `served` (clause 8); empty when it instantiates it. `sub` instantiates the other
    /// parameters a `canon(E<τ̄>)` bound's `τ̄` name. A `drops` bound is the pool's, which only a
    /// call or `with` supplies (R-TypeBound clause 6).
    pub(super) fn bound_misses(
        &self,
        tp: &TypeParam,
        t: &Ty,
        sub: &[(String, Ty)],
        open: Option<&Open<'_>>,
        served: &str,
    ) -> Vec<Miss<'p>> {
        if has_error(t) {
            return Vec::new();
        }
        if *t == Ty::Never {
            return vec![Miss::Never];
        }
        if tp.bound.reflect.is_some() || !tp.bound.canon.is_empty() {
            self.wf_marks.set(self.wf_marks.get() + 1);
        }
        let mut out = Vec::new();
        let got = self.destr(t);
        if got > tp_destr(tp) {
            out.push(Miss::Destr(got));
        }
        if tp.bound.copy && !self.is_copy(t) {
            out.push(Miss::Copy);
        } else if tp.bound.copy
            && let Some(writer) = self.copies_write(t)
        {
            out.push(Miss::CopyWrites(writer));
        }
        if tp.bound.portable && !self.portable(t) {
            out.push(Miss::Portable);
        }
        if !tp.bound.fix && self.is_fix(t) {
            out.push(Miss::Fix);
        }
        if tp.bound.owned && self.carries_borrow(t) {
            out.push(Miss::Owned);
        }
        if let Some(rb) = &tp.bound.reflect
            && let Some(why) = self.unreflectable_under(t, rb, open, served)
        {
            out.push(Miss::Reflect(why));
        }
        for c in &tp.bound.canon {
            let args = self.canon_bound_args(c, t, sub, served);
            if let Some(why) = self.unresolved_under(&c.effect, &args, open, served, Link::Bound) {
                out.push(Miss::Canon(c.effect.clone(), args, why));
            }
        }
        out
    }

    /// Whether `canon effect<args>` does not resolve, for `why`, for want of an impl a rejected
    /// program wrote and an error of its own left out (`Absent::impls`): that error is reported.
    pub(super) fn wants_absent(&self, effect: &str, args: &[Ty], why: &Unresolved<'_>) -> bool {
        let impls = &self.idx.program().absent.impls;
        if impls.is_empty() {
            return false;
        }
        let miss = |m: &Miss<'_>| match m {
            Miss::Canon(e, args, why) => self.wants_absent(e, args, why),
            _ => false,
        };
        match why {
            Unresolved::Undeclared => args.first().is_some_and(|t| {
                let t = t.erase_args();
                (impls.iter()).any(|(e, of)| e == effect && of.eq_up_to_regions(&t))
            }),
            Unresolved::Param { miss: m, .. } | Unresolved::Handler { miss: m, .. } => miss(m),
            Unresolved::Cap {
                effect, args, why, ..
            } => self.wants_absent(effect, args, why),
            Unresolved::Again { .. }
            | Unresolved::Regions { .. }
            | Unresolved::Bound { .. }
            | Unresolved::Served { .. }
            | Unresolved::Limit { .. } => false,
        }
    }

    /// R-Canon at `at` for want of `canon effect<args>`, which nothing declares: where it is a
    /// trait of std's (`STD_TRAITS`) and a struct or enum declared in the package of `at`'s file (not
    /// std's), the impl its author writes (`Diag::impl_help`), with why its derive does not
    /// apply to the instance, if it does not; of another type, what is written instead.
    pub(super) fn missing_impl(
        &self,
        (effect, args, _): Root<'_>,
        at: Span,
        served: &str,
    ) -> Option<Box<MissingImpl>> {
        let of = *STD_TRAITS.iter().find(|[core, ..]| *core == effect)?;
        let t = args.first()?;
        let instead = |what| Some(Box::new(MissingImpl::Instead(what)));
        let n = match t {
            Ty::Borrow(Mutability::Mut, ..) => {
                return instead(
                    "a `&mut T` has no impl of its own, as a `&T` has: hand on the shared borrow, `&*x`, or call what answers one (`get`, not `get_mut`)",
                );
            }
            // A bound on a trait with no row is a capability, which serves the parameter alone.
            Ty::Param(_) if effect.ends_with("__std__cmp") => {
                return instead(
                    "in generic code a bound serves values of the parameter alone, and no type built from it: compare those themselves, `a.cmp(b)`, in a loop",
                );
            }
            Ty::Named(n, ..) => n,
            _ => return None,
        };
        let (span, ty, tparams) = match (self.idx.struct_decl(n), self.idx.enum_decl(n)) {
            (Some(s), _) => (s.span, s.shown.as_ref().unwrap_or(&s.name), &s.tparams),
            (None, Some(d)) => (d.span, d.shown.as_ref().unwrap_or(&d.name), &d.tparams),
            (None, None) => return None,
        };
        // std is a package of its own, so a std type is never the call's (`package_of`).
        let packages = &self.idx.program().packages;
        if packages.whose(span.file) != packages.whose(at.file) {
            let shows = of[3].is_empty()
                && (self.canon_unresolved(STD_TRAITS[0][0], args, served)).is_none();
            return instead("it has `Debug`: show it by `{x:?}` in an `f\"…\"`").filter(|_| shows);
        }
        let derive = ReflectBound {
            structs_only: false,
            traits: vec![(effect.to_string(), Span::default())],
        };
        Some(Box::new(MissingImpl::Written {
            of,
            ty: ty.clone(),
            params: TypeParam::types(tparams)
                .map(|tp| tp.name.clone())
                .collect(),
            underivable: (!of[3].is_empty())
                .then(|| self.unreflectable_under(t, &derive, None, served))
                .flatten(),
        }))
    }

    /// What bound `canon(E<τ̄>)` on a parameter instantiated at `t` requires: `canon E<t, τ̄>`,
    /// `τ̄` under `sub` with the effect's trailing defaults filled (R-Canon clause 5), the `_` it
    /// writes, its declaration's, being `served` there (clause 8).
    pub(super) fn canon_bound_args(
        &self,
        c: &CanonBound,
        t: &Ty,
        sub: &[(String, Ty)],
        served: &str,
    ) -> Vec<Ty> {
        let args = std::iter::once(t.clone())
            .chain((c.args.iter()).map(|(a, _)| a.subst_region(AMBIENT, served).subst_ty(sub)));
        self.effect_args(&c.effect, args.collect())
    }

    /// Why `ty` cannot instantiate a parameter bounded by `rb` (R-Reflect), if it cannot.
    fn unreflectable(&self, ty: &Ty, rb: &ReflectBound) -> Option<String> {
        self.unreflectable_under(ty, rb, None, AMBIENT)
    }

    /// `unreflectable` while resolving the requirements `open` (`unresolved_under`), each
    /// field's canonical handlers in `served`, as a type parameter's `canon` bound resolves.
    fn unreflectable_under(
        &self,
        ty: &Ty,
        rb: &ReflectBound,
        open: Option<&Open<'_>>,
        served: &str,
    ) -> Option<String> {
        let need: Vec<&str> = rb.traits.iter().map(|(t, _)| t.as_str()).collect();
        // Each field with no canonical handler, and each type that lacks one, named once.
        let mut lacking: Vec<String> = Vec::new();
        let mut lacks: Vec<(&Ty, &str)> = Vec::new();
        if let Ty::Param(p) = ty {
            let Some(have) =
                tp_lookup(self.scope.tparams.tps(), p).and_then(|tp| tp.bound.reflect.as_ref())
            else {
                return Some(format!("`{p}` is not bounded by `reflect`"));
            };
            if rb.structs_only && !have.structs_only {
                return Some(format!(
                    "`{p}` may be an enum (`reflect struct` admits structs only)"
                ));
            }
            let missing: Vec<&str> = (need.iter().copied())
                .filter(|n| !have.traits.iter().any(|(t, _)| t == n))
                .collect();
            return (!missing.is_empty())
                .then(|| format!("its bound does not name {}", missing.join(", ")));
        }
        let Ty::Named(n, ..) = ty else {
            return Some("it is not a struct or enum".into());
        };
        let n = n.as_str();
        if let Some(s) = self.idx.struct_decl(n) {
            if !s.invariant.is_empty() {
                return Some(format!(
                    "`{n}` declares an `invariant`, which code over abstract fields cannot establish"
                ));
            }
        } else if rb.structs_only {
            return Some(format!(
                "`{n}` is an enum (`reflect struct` admits structs only)"
            ));
        }
        let variants = self.idx.reflect(ty)?;
        for v in &variants {
            for f in &v.fields {
                if matches!(f.ty, Ty::Ptr(..)) {
                    return Some(format!(
                        "field `{}` of `{n}` is a raw pointer (`{}`), whose obligations code over abstract fields cannot meet",
                        f.name, f.ty
                    ));
                }
                if matches!(f.ty, Ty::Owner(..)) {
                    return Some(format!(
                        "field `{}` of `{n}` is an owner (`{}`), which owns the value's home (R-Home clause 15) as code over abstract fields cannot",
                        f.name, f.ty
                    ));
                }
                for t in &need {
                    if lacks.contains(&(&f.ty, *t)) {
                        continue;
                    }
                    let one = std::slice::from_ref(&f.ty);
                    if let Some(why) = self.unresolved_under(t, one, open, served, Link::Bound) {
                        lacks.push((&f.ty, *t));
                        lacking.push(format!(
                            "field `{}: {}` of `{n}` has no canonical `{t}`{}",
                            f.name,
                            f.ty,
                            why.because()
                        ));
                    }
                }
            }
        }
        (!lacking.is_empty()).then(|| lacking.join("; "))
    }

    /// R-Canon clauses 1–2 at the declarations, and the canonical handler's type arguments
    /// (R-TypeBound, R-Reflect) in the declaration's type parameters.
    pub(super) fn check_canon_decls(&mut self) {
        let prog = self.idx.program();
        for b in &prog.canon_bounds {
            self.check_trait_effect(&b.effect, b.span);
        }
        // Each declaration's first earlier one of its effect it overlaps, by address.
        let mut overlaps: HashMap<*const CanonDecl, &'p CanonDecl> = HashMap::new();
        for list in self.idx.canon_lists() {
            for (i, j) in first_overlaps(list).into_iter().enumerate() {
                if let Some(j) = j {
                    overlaps.insert(std::ptr::from_ref(list[i]), list[j]);
                }
            }
        }
        for c in &prog.canons {
            // A trait's other arguments are its `Self`'s (clause 1): declarations overlap by it.
            let earlier = overlaps.get(&std::ptr::from_ref(c)).copied();
            if let Some(d) = earlier {
                let msg = format!(
                    "this `canon` of `{}` overlaps the one for `{}`: some type would have two canonical handlers",
                    c.effect,
                    show_args(&d.effect_args)
                );
                self.err_noted(
                    Rule::Canon,
                    c.span,
                    msg,
                    vec![Note {
                        span: d.span,
                        msg: "the other declaration".into(),
                        surface: None,
                    }],
                );
            }
            self.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&c.tparams),
                canon_decl: Some(c),
                ..UnitScope::default()
            };
            // A declaration binds no region but its parameters (W-Name clause 2).
            for (t, s) in c.effect_args.iter().chain(&c.targs) {
                self.resolve_written(None, places::Site::Code { glue: false }, t, *s);
            }
            self.check_canon_determined(c);
            self.check_canon_decl(c);
            self.check_overrides(c);
        }
        self.scope = UnitScope::default();
    }

    /// R-Canon clause 1: `Self` determines a trait's other arguments, so each type parameter
    /// of a declaration is one its `Self` argument names, or one a `canon(E<τ̄>)` bound of a
    /// determined parameter names in `τ̄`.
    fn check_canon_determined(&mut self, c: &CanonDecl) {
        let names = |t: &Ty, out: &mut Vec<String>| {
            for tp in TypeParam::types(&c.tparams) {
                if mentions(t, &tp.name) && !out.contains(&tp.name) {
                    out.push(tp.name.clone());
                }
            }
        };
        let mut known = Vec::new();
        if let Some((s, _)) = c.effect_args.first() {
            names(s, &mut known);
        }
        let mut i = 0;
        while i < known.len() {
            let tp = TypeParam::types(&c.tparams).find(|tp| tp.name == known[i]);
            for (a, _) in tp
                .iter()
                .flat_map(|tp| &tp.bound.canon)
                .flat_map(|b| &b.args)
            {
                names(a, &mut known);
            }
            i += 1;
        }
        for tp in TypeParam::types(&c.tparams).filter(|tp| !known.contains(&tp.name)) {
            let msg = format!(
                "type parameter `{}` of this `canon` is determined neither by its `Self` argument nor through a `canon` bound of one that is: `Self` determines a trait's other arguments",
                tp.name
            );
            self.err(Rule::Canon, tp.span, msg);
        }
    }

    /// R-Canon clause 2 for trait effect `effect`: its ops are `tail` or `fallible`, `fallible`
    /// only when its row admits an A edge, and its row names effects whose parameters default.
    fn check_trait_effect(&mut self, effect: &str, span: Span) {
        let Some(e) = self.idx.effect_decl(effect) else {
            return;
        };
        for o in &e.ops {
            let mut aborts = false;
            for (r, rs) in o.row.iter().flatten() {
                match self.idx.effect_decl(r.as_str()) {
                    None => self.err(
                        Rule::Name,
                        *rs,
                        format!("unknown effect `{r}` in the row of `{}`", o.name),
                    ),
                    Some(x) => {
                        aborts |= x
                            .ops
                            .iter()
                            .any(|xo| xo.kind.edges().a && !xo.kind.edges().s);
                        if TypeParam::types(&x.tparams).any(|tp| tp.default.is_none()) {
                            let msg = format!(
                                "`{r}` in the row of trait op `{}` has a type parameter without a default, which an installation could not choose",
                                o.name
                            );
                            self.err(Rule::Canon, *rs, msg);
                        }
                    }
                }
            }
            let ok = match o.kind {
                Kind::Tail => true,
                Kind::Fallible => aborts,
                _ => false,
            };
            if !ok {
                let msg = format!(
                    "trait op `{}` of `{effect}` is `{}`: a trait effect's ops are `tail`, or `fallible` when their row admits an abort",
                    o.name, o.kind
                );
                self.err(
                    Rule::Canon,
                    if o.span == Span::default() {
                        span
                    } else {
                        o.span
                    },
                    msg,
                );
            }
        }
    }

    fn check_canon_decl(&mut self, c: &'p CanonDecl) {
        self.check_tparams_wf(&c.tparams, None, false, "a `canon` declaration");
        let Some(e) = self.idx.effect_decl(c.effect.as_str()) else {
            self.err(
                Rule::Name,
                c.effect_span,
                format!("unknown effect `{}`", c.effect),
            );
            return;
        };
        let what = format!("effect `{}`", c.effect);
        let written = TypeArgs::Written(&c.effect_args);
        let Some(eargs) = self.type_args_in(None, &what, &e.tparams, written, None, c.effect_span)
        else {
            return;
        };
        let eargs: Vec<Ty> = eargs.into_iter().map(Cow::into_owned).collect();
        let Some(h) = self.idx.handler(&c.handler) else {
            self.err(
                Rule::Name,
                c.handler_span,
                format!("unknown handler `{}`", c.handler),
            );
            return;
        };
        let what = format!("handler `{}`", h.name);
        let written = TypeArgs::Written(&c.targs);
        let Some(targs) = self.type_args_in(None, &what, &h.tparams, written, None, c.handler_span)
        else {
            return;
        };
        let targs: Vec<Ty> = targs.into_iter().map(Cow::into_owned).collect();
        let sub = subst_for(&h.tparams, &targs);
        let handled: Vec<Ty> = (h.effect_args.iter())
            .map(|(t, _)| t.subst_ty(&sub))
            .collect();
        if h.effect != c.effect
            || !Ty::same_up_to_regions(&handled, &eargs[..handled.len().min(eargs.len())])
        {
            let msg = format!(
                "`{}` at these arguments handles `{}<{}>`, not `{}<{}>`",
                h.name,
                h.effect,
                show_tys(&handled),
                c.effect,
                show_tys(&eargs)
            );
            self.err(Rule::Canon, c.span, msg);
            return;
        }
        // A stateless trait's canonical handlers are `shared` as its bound is (clause 10), by
        // derivation (`syntax::derive_canon_bounds`); no other attribute is supplied.
        let attrs = (self.idx.canon_bound(&c.effect)).map_or_else(HandlerAttrs::default, |b| {
            HandlerAttrs {
                recv: b.attrs.recv,
                ..HandlerAttrs::default()
            }
        });
        if !h.fields.is_empty() || h.finally.is_some() || h.attrs != attrs {
            let msg = format!(
                "canonical handler `{}` has fields, a `finally` or attributes: an installation supplies none of them",
                h.name
            );
            self.err(Rule::Canon, c.span, msg);
        }
        // R-Canon clause 8: an installation types the `_` an op signature names beside `Self`
        // in its own region, which the instance's need not be, nor the region a row capability
        // binds `_` to.
        let mut own = Vec::new();
        h.effect_args.iter().for_each(|(t, _)| t.regions(&mut own));
        if own.iter().any(|r| r == AMBIENT)
            && let Some(o) = self.idx.op_naming_ambient(&c.effect)
        {
            // Core W gives the handler a region parameter (`TagN<s: region>`); a surface `impl`
            // lowers its region parameters onto the `canon` declaration, which declares none
            // (W-Type), so its way out is in the op's signature or outside the trait.
            let head = format!(
                "canonical handler `{}` handles `{}` in its region `_`, which op `{}` of `{}` names beside `Self`: an installation types it in its own region, and the instance's may be another",
                h.name,
                show_tys(&handled),
                o.name,
                e.name
            );
            let msg = format!("{head}; give the handled type a region parameter of the handler");
            let surface = format!(
                "{head}; name `heap` in the op's other parameters (`Box<T> in heap` for `Box<T>`), or make `{}` an inherent method of the type (`impl T {{ fn {}(…) }}`): an `impl` of a trait declares no region parameter",
                o.name, o.name
            );
            self.err_surface(Rule::Canon, c.span, msg, Some(surface));
        }
        let row = self.idx.trait_row(&c.effect);
        for (p, cc) in h.caps.iter().zip(self.idx.canon_caps(h, &targs)) {
            match cc {
                CanonCap::Row(x, _) if !row.contains(&x.as_str()) => {
                    let msg = format!(
                        "canonical handler `{}` takes `{}: {x}`, outside the row of `{}` ({{{}}}): an installation supplies only the row",
                        h.name,
                        p.name,
                        c.effect,
                        row.join(", ")
                    );
                    self.err(Rule::Canon, c.span, msg);
                }
                CanonCap::Row(x, args) => {
                    let (got, given) =
                        (self.effect_args(&x, args), self.effect_args(&x, Vec::new()));
                    // A row effect parameter without a default is `check_trait_effect`'s error.
                    if given.len() < got.len() || Ty::same_up_to_regions(&got, &given) {
                        self.canon_row_region(c, h, p);
                        continue;
                    }
                    let msg = format!(
                        "canonical handler `{}` takes `{}: {}`, but an installation supplies the row's `{x}` at its defaults, `{}`",
                        h.name,
                        p.name,
                        fmt_effect(&x, &got),
                        fmt_effect(&x, &given)
                    );
                    self.err(Rule::Canon, c.span, msg);
                }
                CanonCap::Trait(x, args) => {
                    let outside: Vec<&str> = (self.idx.trait_row(&x).into_iter())
                        .filter(|r| !row.contains(r))
                        .collect();
                    if !outside.is_empty() {
                        let msg = format!(
                            "canonical handler `{}` installs `canon {x}`, whose row names {}, outside the row of `{}`",
                            h.name,
                            outside.join(", "),
                            c.effect
                        );
                        self.err(Rule::Canon, c.span, msg);
                    } else if let Some(why) = self.cap_unresolved(c, &x, &args) {
                        // Only a parameter can be bounded; one bounded so resolves.
                        let fix = match args.first() {
                            Some(Ty::Param(_)) => {
                                format!(
                                    ": bound the parameter `canon({})`",
                                    fmt_effect(&x, &args[1..])
                                )
                            }
                            _ => String::new(),
                        };
                        let msg = format!(
                            "canonical handler `{}` takes `{}: {}`, which no canonical handler serves at every instance{}{fix}",
                            h.name,
                            p.name,
                            fmt_effect(&x, &args),
                            why.because(),
                        );
                        self.err(Rule::Canon, c.span, msg);
                    }
                }
            }
        }
    }

    /// R-Canon clause 8: a row capability serves the installation's region, which no
    /// declaration names, so canonical handler `h`'s declares none. Where `h`'s handled types
    /// name the `_` it serves, `h` is region-bound, and resolution binds those regions to the
    /// one the installation's capabilities serve (`Index::unserved`).
    fn canon_row_region(&mut self, c: &CanonDecl, h: &HandlerDecl, p: &CapParam) {
        if !self.idx.carries_region(&p.effect) {
            return;
        }
        let (n, e) = (&p.name, &p.effect);
        if let Some(r) = p.region.as_deref().filter(|r| *r != AMBIENT) {
            let msg = format!(
                "canonical handler `{}` takes `{n}: {e}[{r}]`, but an installation supplies a `{e}` serving its own region, which no declaration names",
                h.name
            );
            self.err(Rule::Canon, c.span, msg);
        }
    }

    /// R-Canon clause 3, at the end of canonical handler `h`'s unit: an installation is checked
    /// as a `with` of the trait bound (clause 4), so what a `with` of `h` gives its body is
    /// within what a `with` of the bound gives, read through `View` (decision 338). Both are
    /// taken at the Δ_inst an installation supplies that adds nothing (`canon_site`): the
    /// capability, compared as an argument with a callee's bound (R-Bound), and the rest of the
    /// handler's interface, destructured whole, so a component either gains is a build error
    /// here until it says how the bound bounds it.
    pub(super) fn check_canon_conformance(&mut self, h: &'p HandlerDecl, s: &InstSummary) {
        let decls: Vec<&CanonDecl> = self.idx.canons_naming(&h.name).to_vec();
        let Some(b) = self
            .idx
            .canon_bound(&h.effect)
            .filter(|_| !decls.is_empty())
        else {
            return;
        };
        let bs = self.handler_summary(b);
        let (Some(hi), Some(bi)) = (&s.handler, &bs.handler) else {
            return;
        };
        let mut why: Vec<String> = Vec::new();
        let mut notes = Vec::new();
        let (mine, pre) = self.canon_site(h, s);
        let (bound, bpre) = self.canon_site(b, &bs);
        let HandlerIface {
            answer,
            resume,
            facts,
        } = hi;
        // The bound's clauses assume nothing of the body or its type.
        if *answer != bi.answer {
            why.push("its clauses fix or assume the type of the installation's body".into());
        }
        if *resume != bi.resume {
            why.push(format!(
                "its clauses bound what the installation's body does past them ({})",
                resume.edges
            ));
        }
        let WithFacts {
            // At the site: the capability's row, migration and scheduling (`mine`), and each
            // clause's divergence, below.
            own: _,
            holds_args: _,
            pins_args: _,
            results,
            // A canonical handler has no fields or `finally` (clause 1).
            fin_moves: _,
            holds_frames,
            holds_aborts,
            // It starts no task: its Δ_inst holds no `Alloc` for a table's frames whose token is
            // portable, and an executor among them outlives what a clause binds.
            beside_tasks: _,
            // Compared as `pins_args` is, through the signature's `op_migration`.
            aborts_args: _,
            fin: _,
            fin_marks: _,
            fin_fields: _,
            fin_caps: _,
            fin_span: _,
            marks: _,
            puts,
            // A `tail` or `fallible` clause resumes no body and is at no `with` but by its
            // `abort` value, which `results` bounds; its A edges are its kinds' (`mine`). What
            // it holds of one Δ_inst capability where it enters another is below.
            esc,
            returned: _,
            resumed: _,
            cancel_nests: _,
        } = &**facts;
        // A caller sees the bound's: a frame chunk the clauses hold across a move, of a Δ_inst
        // capability whose `Free` the bound's do not hold, is one no `with` checks (R-Migrate
        // clause 2).
        if !(holds_frames.keys()).all(|j| bi.facts.holds_frames.contains_key(j)) {
            why.push("its clauses hold a frame chunk of a Δ_inst capability across a move of that frame, and the trait bound's do not".into());
        }
        // And an abort through a Δ_inst capability carried across a move, whose value no `with`
        // checks (R-Migrate clause 3).
        if !(holds_aborts.keys()).all(|j| bi.facts.holds_aborts.contains_key(j)) {
            why.push("its clauses carry an abort through a Δ_inst capability across a move of the task, and the trait bound's do not".into());
        }
        for (n, _) in CapBound::exact(bound.clone()).violations(&mine, true, None) {
            if let Narrowing::Row(r) = &n {
                for (cl, e) in h.clauses.iter().zip(&pre.effs) {
                    let Some(e) = e else { continue };
                    // What the capability's row holds outside the bound's.
                    let missed = |a: &Atom| !r.contains(a) && mine.row.contains(a);
                    for (a, _) in e.atoms.iter().filter(|(a, _)| missed(a)) {
                        let span = e.site_of(a).unwrap_or(cl.span);
                        let msg = format!("`{}` runs `{a}` here", cl.op);
                        notes.push(Note {
                            span,
                            msg,
                            surface: None,
                        });
                    }
                }
            }
            why.push(format!("its capability would need {}", n.on(&h.name)));
        }
        // A caller reads each op's clause in the bound's facts, which diverges where the trait
        // does not declare the op `terminates` (clause 6).
        for (cl, e) in h.clauses.iter().zip(&pre.effs) {
            let carried = (b.clauses.iter().zip(&bpre.effs))
                .find(|(bc, _)| bc.op == cl.op)
                .is_none_or(|(_, be)| be.as_ref().is_some_and(|be| be.diverge));
            if let Some(e) = e.as_ref().filter(|e| e.diverge && !carried) {
                why.push(format!(
                    "its clause for `{}` may diverge, and the trait declares `{}` `terminates`",
                    cl.op, cl.op
                ));
                notes.push(Note {
                    span: e.diverge_site().unwrap_or(cl.span),
                    msg: format!("`{}` may diverge here", cl.op),
                    surface: None,
                });
            }
        }
        // Running itself again (installing its own trait at a type it serves, directly or
        // through callees) is recursion, which no flow sees as divergence: a handler on a
        // call-graph cycle may not serve a trait with a `terminates` op.
        let effect = self.idx.effect_decl(h.effect.as_str());
        let declares = effect.is_some_and(|e| e.ops.iter().any(|o| o.terminates));
        if declares && self.unit_reach(Unit::Handler(&h.name)).recursive {
            why.push(format!(
                "it may run itself again (it lies on a call-graph cycle), and `{}` declares a `terminates` op",
                h.effect
            ));
        }
        // At the Δ_inst that adds nothing, a nested trait capability lends what its trait
        // bound's ops lend (clause 3), not what any handler of its effect may: the summary's
        // `results`, which a plain installation reads, take the latter.
        let args = self.handled_effect(h, &[]);
        let params: Vec<Ty> = TypeParam::types(&h.tparams)
            .map(|tp| Ty::Param(tp.name.clone()))
            .collect();
        let caps = self.idx.canon_caps(h, &params);
        let lends = caps.iter().any(|cc| match cc {
            CanonCap::Row(x, a) => self.effect_lends(x, &self.effect_args(x, a.clone())),
            CanonCap::Trait(x, _) => self
                .idx
                .canon_bound(x)
                .is_some_and(|nb| self.handler_part(nb, view::Part::Lends).lends()),
        });
        let has_inst = !h.caps.is_empty();
        for op in results.keys() {
            let Some(od) = self.op_subst(&h.effect, &args, op) else {
                continue;
            };
            let r =
                self.declared_result(OpProvider::Handler { h, lends, has_inst }, &h.effect, &od);
            let br = bi.facts.results.get(op).copied().unwrap_or_default();
            if !r.within(br) {
                why.push(format!(
                    "what the result of `{op}` may borrow is not within what the bound's does"
                ));
            }
        }
        // An installation is told what a clause writes only through what its op's declared
        // parameter types name (R-Spawn clause 22): a clause writing other region storage (a
        // handle a row op returned) writes it unseen. A trait that makes no handle (clause 10):
        // the values its nested capability hands out, its effect's other arguments, hold handles
        // into storage of the `Self` it was given. A clause's own installation at a `canon`
        // bound of the handler's type parameter is such a nested one (an impl's bound on a trait
        // with a row, decision 4377; decision 5020).
        let no_handle = self.makes_no_handle(&h.effect);
        let mut nested: Vec<Vec<Ty>> = (caps.iter())
            .filter_map(|cc| match cc {
                CanonCap::Trait(_, a) => Some(a.clone()),
                CanonCap::Row(..) => None,
            })
            .collect();
        for tp in TypeParam::types(&h.tparams) {
            for b in &tp.bound.canon {
                if self.idx.is_trait_effect(&b.effect) {
                    let mut a = vec![Ty::Param(tp.name.clone())];
                    a.extend(b.args.iter().map(|(t, _)| t.clone()));
                    nested.push(a);
                }
            }
        }
        for cl in &h.clauses {
            let (Some(op), Some(puts)) =
                (self.op_subst(&h.effect, &args, &cl.op), puts.get(&cl.op))
            else {
                continue;
            };
            let pts: Vec<Ty> = op.params.iter().map(|p| p.ty.clone()).collect();
            let mut named = self.declared_puts(&pts, (&h.tparams).into());
            let mut grew = no_handle;
            while grew {
                let before = named.len();
                for a in &nested {
                    if let Some(Ty::Param(p)) = a.first()
                        && named.contains(&Storage::Param(p.clone()))
                    {
                        for t in &a[1..] {
                            self.idx.handle_storage(t, (&h.tparams).into(), &mut named);
                        }
                    }
                }
                grew = named.len() > before;
            }
            for g in puts.difference(&named) {
                let what = match g {
                    Storage::Param(t) => format!("the storage behind its `{t}`'s values"),
                    Storage::Region(r) => format!("the storage of region `{r}`"),
                    Storage::Allocator(r) => format!("the allocator of region `{r}`"),
                };
                why.push(format!(
                    "its clause for `{}` writes {what}, which no parameter of `{}` names through a handle",
                    cl.op, cl.op
                ));
            }
        }
        // Each Δ_inst capability, as an argument the installation supplies, admits the bound's
        // capability of its effect.
        let row = self.idx.trait_row(&h.effect);
        let (others, mut asked, mut shared) = (why.len(), Vec::new(), false);
        let of_closure = matches!(&args[..], [Ty::Named(n, ..), ..] if n.starts_with(crate::syntax::CLOSURE_STRUCT));
        for (i, ((p, cc), got)) in h.caps.iter().zip(caps).zip(&s.bounds).enumerate() {
            let assumed = match &cc {
                CanonCap::Row(x, _) => {
                    match (row.iter().position(|r| *r == x.as_str())).and_then(|j| bs.bounds.get(j))
                    {
                        Some(bb) => bb.assumed().clone(),
                        None => continue,
                    }
                }
                CanonCap::Trait(x, args) => self.trait_cap_sig(x, args.clone()),
            };
            // Its clause row too: the bound asks none, so an installation supplies any.
            let lacks = got.violations(&assumed, true, None);
            if lacks.is_empty() {
                continue;
            }
            let needs: Vec<String> = lacks.iter().map(|(n, _)| n.on(&p.name)).collect();
            asked.extend(needs.iter().cloned());
            let mut msg = format!(
                "it needs {} of what an installation supplies",
                needs.join(", ")
            );
            // What in its clauses asks for each, as R-Bound says it of a call: the call that
            // does, and the callee whose row may ask for less.
            for (n, _) in &lacks {
                let asks = (s.why.iter()).find(
                    |k| matches!(&k.need, Need::Cap(j, m) if *j == i && m.slot() == n.slot()),
                );
                let Some(k) = asks else { continue };
                let need = n.on(&p.name);
                let (rule, span, why, req, hops) = match &k.root {
                    Some(r) => (r.rule, r.span, &r.msg, &r.req, &r.hops[..]),
                    None => (k.rule, k.span, &k.msg, &need, &[][..]),
                };
                if rule == Rule::Bound {
                    msg.push_str(&format!("; {rule}: {why}"));
                }
                notes.extend(hops.iter().cloned());
                // Who asks, for a report that leaves the rest of `why` out (`surface` below).
                let named = of_closure && rule == Rule::Bound;
                let who = why.find(" does not satisfy ").filter(|_| named);
                let asked = who.map(|_| {
                    let end = why.find("; ").or(why.find(" (")).unwrap_or(why.len());
                    format!("{req} required here: {}", &why[..end])
                });
                notes.push(Note {
                    span,
                    msg: format!("{req} required here"),
                    surface: asked,
                });
            }
            // `shared` asks that a use borrow no state exclusively: say why the bound's is not.
            if lacks
                .iter()
                .any(|(n, _)| *n == Narrowing::Attr(BoundAttr::Shared))
            {
                shared = true;
                let why_not = match &cc {
                    CanonCap::Row(x, _) => {
                        format!("the row's `{x}` is the installer's, which may be exclusive")
                    }
                    CanonCap::Trait(x, _) => format!(
                        "a nested `{x}` is `shared` only when `{x}`'s row names no effect, and it names {{{}}}",
                        self.idx.trait_row(x).join(", ")
                    ),
                };
                msg.push_str(&format!(
                    " (`shared`: using `{}` borrows no state exclusively; {why_not})",
                    p.name
                ));
            }
            why.push(msg);
        }
        // An installer is told what a clause holds of one row capability where it enters another
        // by the bound's (`canon_bound_loans`). A nested trait capability holds no state, and
        // enters what its own trait's row names.
        let kinds = self.idx.canon_caps(h, &params);
        let at = |x: &str| row.iter().position(|r| *r == x);
        for &(a, b, hold) in &esc.loans.caps {
            let Some(CanonCap::Row(x, _)) = kinds.get(a) else {
                continue;
            };
            let Some(i) = at(x) else { continue };
            let entered: Vec<&str> = match kinds.get(b) {
                Some(CanonCap::Row(y, _)) => vec![y.as_str()],
                Some(CanonCap::Trait(y, _)) => self.idx.trait_row(y),
                None => continue,
            };
            let told = |j: usize| {
                let held = &bi.facts.esc.loans.caps;
                held.contains(&(i, j, hold)) || held.contains(&(i, j, Hold::new(hold.of, true)))
            };
            // Entering its own effect's capability, or one the bound's clauses do not hold it at.
            if entered.iter().filter_map(|y| at(y)).all(told) {
                continue;
            }
            let (a, b) = (&h.caps[a].name, &h.caps[b].name);
            asked.push(format!("`{a}` to be no handler that `{b}` runs"));
            why.push(format!(
                "its clauses hold {} `{a}` where they enter `{b}`, and the trait bound's do not",
                hold.what()
            ));
        }
        if why.is_empty() {
            return;
        }
        // A closure passed for a bound asks no more of its row than the bound's callee grants
        // (surface.md §5): said of the closure, and of what to write instead.
        let surface = (of_closure && others == 0 && !shared).then(|| {
            format!(
                "this closure needs {}, and one passed for an `Fn` bound may count on nothing of the capabilities its caller hands it but their effects: write a `for` loop in its place, which calls with this function's own",
                asked.join(", ")
            )
        });
        for c in decls {
            let msg = format!(
                "canonical handler `{}` is not within the trait bound of `{}`: {}",
                h.name,
                h.effect,
                why.join("; ")
            );
            let at = self.err_blamed(Rule::Canon, c.span, msg, notes.clone(), Blame::new());
            if let Some(i) = at {
                self.diags[i].surface.clone_from(&surface);
            }
        }
    }

    /// What the clauses of trait bound `b` hold of each row capability where they enter another
    /// (R-Canon clause 4), as `Loans::caps` records it: its receiver where an op of it runs code
    /// it is handed, and a borrow of its state where one lends it. No clause of a canonical
    /// handler takes an S edge, so none performs an op that suspends.
    pub(super) fn canon_bound_loans(&self, b: &HandlerDecl) -> Vec<(usize, usize, Hold)> {
        let mut out = Vec::new();
        for (i, p) in b.caps.iter().enumerate() {
            let mut holds = BTreeSet::new();
            // `with_lock` runs its callback under the lock, in any mode.
            if self.idx.role(&p.effect) == Role::Lock {
                holds.insert(Hold::new(LoanOf::Receiver, true));
            }
            let runs = |o: &&OpDecl| {
                let handed = |q: &Param| matches!(q.ty, Ty::Fn(..)) && !q.held;
                !o.kind.suspends() && o.params.iter().any(handed)
            };
            let ops = self.idx.effect_decl(&p.effect).map_or(&[][..], |e| &e.ops);
            for o in ops.iter().filter(runs) {
                let elsewhere = !matches!(o.kind, Kind::Tail | Kind::Fallible);
                holds.insert(Hold::new(LoanOf::Receiver, elsewhere));
            }
            if self.effect_lends(&p.effect, &self.effect_args(&p.effect, Vec::new())) {
                holds.insert(Hold::new(LoanOf::Lent, true));
            }
            for j in (0..b.caps.len()).filter(|&j| j != i) {
                out.extend(holds.iter().map(|&h| (i, j, h)));
            }
        }
        out
    }

    /// R-TypeBound clauses 6–11 at each canonical declaration naming `h`, which instantiates
    /// `h` at its arguments: at the end of `h`'s unit, in the declaration's scope, each argument
    /// a parameter's values stand for is checked against its pool (`canon_pools`) as a call
    /// checks a type argument against what it supplies (`destroyable_by`). The declaration's
    /// own type parameters are abstract there, held at each resolution (`canon_use_pools`); a
    /// declaration with none is known whole, so what its handler installs in turn is checked
    /// here too. The glue's view is empty (clause 11): an installation is checked as a `with`
    /// of the trait bound, which counts no glue. Checked in a unit, never with the
    /// declarations: what the glue does by itself is its published summary, its optimistic top
    /// before any unit is checked (decision 2620).
    pub(super) fn canon_glue(&mut self, h: &'p HandlerDecl, s: &InstSummary) {
        for c in self.idx.canons_naming(&h.name).to_vec() {
            let scope = UnitScope {
                tparams: ScopeTParams::borrowed(&c.tparams),
                ..UnitScope::default()
            };
            let saved = std::mem::replace(&mut self.scope, scope);
            // Where `h` is region-bound, every region the declaration writes is the one the
            // installation's row capabilities serve (clause 8), its `_` here; a declaration
            // has no region parameters (W-Type).
            let bound = self.idx.region_bound(h);
            let written = |r: &str| match bound {
                true => AMBIENT.to_string(),
                false => r.to_string(),
            };
            let targs: Vec<Ty> = (c.targs.iter())
                .map(|(t, _)| t.map_regions(&written))
                .collect();
            for (i, pool, by) in self.canon_pools(h, s.pools(), &targs, AMBIENT) {
                let at = (Rule::DropRow, c.handler_span, by.as_str());
                self.destroyable_viewed(None, &targs[i], &pool, Acts::default(), at);
                self.canon_glue_reach(h, s.pools(), i, &targs[i], c.handler_span);
            }
            if TypeParam::types(&c.tparams).next().is_none() {
                self.lent_in_result(h, &targs, c.handler_span);
                let uses = self.canon_uses(self.installs(h, &targs, AMBIENT), AMBIENT);
                self.canon_use_pools(None, (&uses, &[]), AMBIENT, c.handler_span);
            }
            self.scope = saved;
        }
    }

    /// The pools an installation supplies canonical handler `h` at type arguments `targs`, per
    /// type parameter's index (R-Canon clause 11, R-TypeBound clauses 6–10), as its summary `s`
    /// says its clauses use them: a written `drops` bound's capabilities; for a parameter the
    /// clauses destroy without one, the trait row (all of Δ_inst an installation supplies),
    /// met with the pools of the code they hand its values to for destruction (a callee's
    /// `drops` bound, drop glue's capabilities: `s.destroy_pools`); for one they write into raw
    /// storage, that storage's `free` alone. Each row capability is its effect's least
    /// signature at its defaults, as the bound takes it (`canon_inst`), and one that carries a
    /// region serves `served`, the installation's (clause 8): at a declaration its `_`, which
    /// resolution binds there.
    fn canon_pools(
        &mut self,
        h: &HandlerDecl,
        s: PoolFacts<'_>,
        targs: &[Ty],
        served: &str,
    ) -> Vec<(usize, Vec<CapInfo>, String)> {
        // A declaration giving `H` another number of arguments is W-TypeArity where it is written.
        if targs.len() != TypeParam::types(&h.tparams).count() {
            return Vec::new();
        }
        let caps = self.idx.canon_caps(h, targs);
        let mut inst = self.canon_inst(&caps);
        for c in &mut inst {
            if self.idx.carries_region(&c.sig.effect) {
                std::rc::Rc::make_mut(&mut c.sig).region = Some(served.to_string());
            }
        }
        let serving = format!(
            "what an installation supplies canonical handler `{}`, serving its region `{served}`",
            h.name
        );
        let mut out = Vec::new();
        for (i, tp) in TypeParam::types(&h.tparams).enumerate() {
            if let Some(ds) = &tp.bound.drops {
                // A `drops` bound's `Alloc` supplies the instance only its `Free` (`drops_supply`).
                let pool = (h.caps.iter().zip(&inst))
                    .filter(|(p, _)| ds.iter().any(|(n, _)| *n == p.name))
                    .map(|(_, c)| self.drops_supply(c))
                    .collect();
                out.push((
                    i,
                    pool,
                    format!("`{}`'s `drops` bound ({serving})", tp.name),
                ));
                continue;
            }
            if s.destroys.contains(&tp.name) {
                let held = s.destroy_pools.get(&tp.name);
                // A row capability held only as its `Free` gives only that (`held_as_free`).
                let pool = (h.caps.iter().zip(&inst).zip(&caps))
                    .filter(|(_, cc)| matches!(cc, CanonCap::Row(..)))
                    .filter_map(|((p, c), _)| match held {
                        Some(ns) if !ns.contains(&p.name) => (ns
                            .contains(&super::held_as_free(&p.name)))
                        .then(|| self.drops_supply(c)),
                        _ => Some(c.clone()),
                    })
                    .collect();
                let row = format!("the row of `{}` ({serving})", h.effect);
                let by = match held {
                    None => row,
                    Some(ns) => format!(
                        "{row} met with what the code its clauses hand `{}` to destroys it with ({{{}}})",
                        tp.name,
                        (ns.iter())
                            .filter(|n| n.strip_suffix(" as Free").is_none_or(|b| !ns.contains(b)))
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                };
                out.push((i, pool, by));
            }
            if let Some(rs) = s.stores.get(&tp.name) {
                let rs: Vec<&str> = (rs.iter())
                    .map(|r| if r == AMBIENT { served } else { r.as_str() })
                    .collect();
                let pool = (rs.iter())
                    .map(|r| self.owner_cap(Role::Free, r.to_string(), BTreeSet::new()))
                    .collect();
                let free: Vec<String> = (rs.iter())
                    .map(|r| format!("the `Free` serving `{r}`"))
                    .collect();
                let by = format!(
                    "{}, all that reclaims the raw storage it writes its `{}` into ({serving})",
                    free.join(", "),
                    tp.name
                );
                out.push((i, pool, by));
            }
        }
        out
    }

    /// What canonical handler `h` at type arguments `targs` installs in turn (R-Canon clause
    /// 5): a trait capability at a type parameter, and per `canon` or `reflect` bound of its
    /// type parameters, the requirement at each argument or field type.
    fn installs(&self, h: &HandlerDecl, targs: &[Ty], served: &str) -> Vec<(String, Vec<Ty>)> {
        let mut out = Vec::new();
        for cc in self.idx.canon_caps(h, targs) {
            if let CanonCap::Trait(t, ta) = cc {
                out.push((t, ta));
            }
        }
        out.extend(self.bound_installs(&h.tparams, targs, served));
        out
    }

    /// What code with type parameters `tparams` instantiated at `targs` installs at them: per
    /// `canon` bound the requirement at the argument, per `reflect` bound at each field type.
    pub(super) fn bound_installs(
        &self,
        tparams: &[TypeParam],
        targs: &[Ty],
        served: &str,
    ) -> Vec<(String, Vec<Ty>)> {
        let mut out = Vec::new();
        let sub = subst_for(tparams, targs);
        for (tp, t) in TypeParam::types(tparams).zip(targs) {
            for c in &tp.bound.canon {
                out.push((c.effect.clone(), self.canon_bound_args(c, t, &sub, served)));
            }
            let Some(rb) = &tp.bound.reflect else {
                continue;
            };
            let fields: Vec<Ty> = match self.idx.reflect(t) {
                Some(vs) => (vs.into_iter())
                    .flat_map(|v| v.fields.into_iter().map(|f| f.ty))
                    .collect(),
                None => vec![t.clone()],
            };
            for (tr, _) in &rb.traits {
                out.extend(fields.iter().map(|f| (tr.clone(), vec![f.clone()])));
            }
        }
        out
    }

    /// The declarations with type parameters of their own that installing the requirements
    /// `work` instantiates, each with what it binds them to: the one serving each and, below
    /// such a one, what its handler installs in turn (`installs`). A declaration without type
    /// parameters is known whole at its own (`canon_glue`); a type parameter of this code or a
    /// field binder as `Self` resolves through its bound, whose instantiations walk their
    /// instances. A field binder inside an argument is held as its owner (`drop_row`). The
    /// installation's row capabilities serve `served`, which a region-bound handler's
    /// declaration writes in the instances it determines (R-Canon clause 8).
    pub(super) fn canon_uses(
        &self,
        mut work: Vec<(String, Vec<Ty>)>,
        served: &str,
    ) -> Vec<CanonUse<'p>> {
        let mut seen: HashSet<(String, Vec<Ty>)> = HashSet::new();
        // Where a W-Type expansive use makes instances unbounded, each declaration is walked at
        // its first instance only, as type queries key by declaration then (`Index::finite`).
        let finite = self.idx.finite();
        let mut walked: HashSet<*const CanonDecl> = HashSet::new();
        let mut out = Vec::new();
        while let Some(at) = work.pop() {
            if !seen.insert(at.clone()) {
                continue;
            }
            let (e, a) = (&at.0, &at.1);
            let through_bound = |p: &str| {
                self.reflect.field_owner(p).is_some()
                    || tp_lookup(self.scope.tparams.tps(), p)
                        .is_some_and(|tp| tp.bound.canon.iter().any(|c| c.effect == *e))
            };
            if matches!(a.first(), Some(Ty::Param(p)) if through_bound(p))
                || a.iter().any(has_error)
            {
                continue;
            }
            // Each resolves afresh, as part of a resolution that already ended.
            let Some((decl, sub)) =
                (self.idx).canon_match(e, a, &|p, x| self.scope_args(p, x), &Fuel::serving(served))
            else {
                continue;
            };
            if TypeParam::types(&decl.tparams).next().is_none()
                || (!finite && !walked.insert(std::ptr::from_ref(decl)))
            {
                continue;
            }
            let Some(h) = self.idx.handler(&decl.handler) else {
                continue;
            };
            let targs = self.idx.canon_targs(decl, &sub, &a[0], served);
            work.extend(self.installs(h, &targs, served));
            out.push(CanonUse { decl, sub });
        }
        out
    }

    /// R-Canon clause 11 where an installation instantiates declarations with type parameters
    /// of their own (`uses`): each argument whose values the canonical handler's clauses
    /// destroy or store holds the instances of those parameters it names, each destroyable by
    /// that argument's pool (`canon_pools`), its row capabilities serving `served`, the region
    /// the installation serves. The pool's view is empty, as at the declaration. A type
    /// parameter of this code in an instance is destroyed here (R-TypeBound clause 9), with
    /// what the installation supplies of that pool, `inst` (one capability per trait-row
    /// effect; none where code out of view installs it, a callee's `canon` bound): this code's
    /// destroyers' pools take it (`note_pool`).
    pub(super) fn canon_use_pools(
        &mut self,
        mut ctx: Option<&mut Ctx>,
        (uses, inst): (&[CanonUse<'p>], &[CapInfo]),
        served: &str,
        at: Span,
    ) {
        for u in uses {
            let Some(h) = self.idx.handler(&u.decl.handler) else {
                continue;
            };
            let at_use: Vec<Ty> = (u.decl.targs.iter())
                .map(|(t, _)| t.subst_ty(&u.sub))
                .collect();
            self.lent_in_result(h, &at_use, at);
            let summary = self.handler_part(h, view::Part::Pools);
            let s = summary.pools();
            let targs: Vec<Ty> = u.decl.targs.iter().map(|(t, _)| t.clone()).collect();
            for (i, pool, by) in self.canon_pools(h, s, &targs, served) {
                let named = self.drop_row(&targs[i]).params;
                let by = format!(
                    "{by} of `canon {}<{}>` resolved here",
                    u.decl.effect,
                    show_args(&u.decl.effect_args)
                );
                // An `Alloc` the pool takes as its `Free` (`drops_supply`) is the installation's,
                // so viewed.
                let supplied: Vec<CapInfo> = (pool.iter())
                    .map(
                        |c| match inst.iter().find(|s| s.sig.effect == c.sig.effect) {
                            Some(s) => s.clone(),
                            None => (inst.iter())
                                .find(|s| c.sig.role == Role::Free && s.sig.role == Role::Alloc)
                                .map_or_else(|| c.clone(), |s| self.drops_supply(s)),
                        },
                    )
                    .collect();
                for (p, t) in &u.sub {
                    if !named.contains(p) || has_error(t) {
                        continue;
                    }
                    let blame = (Rule::DropRow, at, by.as_str());
                    let (dr, _) =
                        self.destroyable_viewed(ctx.as_deref(), t, &pool, Acts::default(), blame);
                    if let Some(ctx) = ctx.as_deref_mut() {
                        self.note_destroyed(ctx, &dr, None);
                        self.note_pool(ctx, &dr, &supplied);
                    }
                    self.canon_glue_reach(h, s, i, t, at);
                }
            }
        }
    }

    /// Whether a value of type `held` may borrow into storage of type `storage` that is lent, or
    /// into what the `&mut`s there lead to, which is lent with it. A foreign pointer there leads
    /// to anything (`Index::holds_foreign`).
    pub(super) fn may_borrow_lent(&self, held: &Ty, storage: &Ty) -> bool {
        let mut there = vec![storage.clone()];
        self.written_borrows(storage, true, &mut there, &mut BTreeSet::new());
        (there.iter()).any(|t| self.idx.may_borrow_into(held, t) || self.idx.holds_foreign(t))
    }

    /// R-HandOut clause 10 where handler `h` is instantiated at `targs`: its clauses may
    /// hand out a value of a type parameter `b` that a capability of a bound answered, and one
    /// whose bound writes an argument as a borrow (`F: Fn(&mut T) -> B`) was lent storage of the
    /// clause's or of the state. So `b` may not be at a type whose borrows may point into what
    /// is lent.
    pub(super) fn lent_in_result(&mut self, h: &HandlerDecl, targs: &[Ty], at: Span) {
        let sub = subst_for(&h.tparams, targs);
        if sub.is_empty() || sub.iter().any(|(_, t)| has_error(t)) {
            return;
        }
        fn mentions(t: &Ty, p: &str) -> bool {
            matches!(t, Ty::Param(n) if n == p) || t.children().any(|c| mentions(c, p))
        }
        let names = |t: &Ty| -> Vec<&str> {
            (sub.iter().map(|(p, _)| p.as_str()))
                .filter(|p| mentions(t, p))
                .collect()
        };
        let own: Vec<Ty> = (h.effect_args.iter()).map(|(t, _)| t.clone()).collect();
        let own = self.effect_args(&h.effect, own);
        let out: BTreeSet<&str> = (h.clauses.iter())
            .filter(|cl| self.unlent_result(&h.effect, &cl.op))
            .filter_map(|cl| self.op_subst(&h.effect, &own, &cl.op))
            .flat_map(|o| names(&o.ret))
            .collect();
        let out: Vec<(&str, &Ty)> = (sub.iter().map(|(p, t)| (p.as_str(), t)))
            .filter(|(p, t)| out.contains(p) && self.carries_borrow(t))
            .collect();
        if out.is_empty() {
            return;
        }
        let asked = (TypeParam::types(&h.tparams))
            .flat_map(|tp| tp.bound.canon.iter().map(move |c| (tp, c)))
            .map(|(tp, c)| {
                let this = Ty::Param(tp.name.clone());
                let args = self.canon_bound_args(c, &this, &[], AMBIENT);
                (c.effect.as_str(), args)
            });
        let caps = (h.caps.iter()).map(|c| {
            let args = c.effect_args.iter().map(|(t, _)| t.clone()).collect();
            (c.effect.as_str(), args)
        });
        for (e, args) in caps.chain(asked).collect::<Vec<(&str, Vec<Ty>)>>() {
            let Some(effect) = self.idx.effect_decl(e) else {
                continue;
            };
            for o in &effect.ops {
                let Some(borrows) = self.unlent_params(e, &o.name) else {
                    continue;
                };
                let Some(o) = self.op_subst(e, &args, &o.name) else {
                    continue;
                };
                if names(&o.ret).is_empty() {
                    continue;
                }
                let mut lent = Vec::new();
                for (p, _) in o.params.iter().zip(&borrows).filter(|&(_, &b)| !b) {
                    self.written_borrows(&p.ty, false, &mut lent, &mut BTreeSet::new());
                }
                let hit = (lent.iter()).map(|t| t.subst_ty(&sub)).find_map(|t| {
                    let (_, to) = (out.iter()).find(|(_, to)| self.may_borrow_lent(to, &t))?;
                    Some(((*to).clone(), t))
                });
                let Some((to, lent)) = hit else {
                    continue;
                };
                let msg = format!(
                    "this `{}` answers a `{to}`, which may borrow the `{lent}` it lends its `{e}` for one call only; {}",
                    h.effect,
                    match self.has_mut_borrow(&to) {
                        true => {
                            "write through it in the closure, or in a `for` loop over what the closure is given (`for x in xs.iter_mut() { x.id = 1 }`)"
                        }
                        false => {
                            "have that answer a value that borrows nothing of it (a copy: `x.id`, `*x`), or write a `for` loop"
                        }
                    }
                );
                self.err(Rule::HandOut, at, msg);
                return;
            }
        }
    }

    /// R-Canon clause 7 where a declaration or an installation fixes `t`, held in the values of
    /// `h`'s `i`th type parameter, which its clauses destroy (`s.destroys`): what that glue runs
    /// with no capability (`glue_reach`: an extern's atoms) is the
    /// clauses' own code, as a `with` of `h` at `t` holds it in its clause row, so it lies within
    /// the effects of the trait row and of `h`'s capabilities, and `diverge`: the bound
    /// `effect-row` holds a canonical clause to (`Prepared::canon_bound`).
    fn canon_glue_reach(&mut self, h: &HandlerDecl, s: PoolFacts<'_>, i: usize, t: &Ty, at: Span) {
        if !(TypeParam::types(&h.tparams).nth(i)).is_some_and(|tp| s.destroys.contains(&tp.name)) {
            return;
        }
        let reach = self.glue_reach(t);
        let rows = (self.idx.effect_decl(h.effect.as_str()).into_iter())
            .flat_map(|e| e.ops.iter())
            .flat_map(|o| o.row.iter().flatten())
            .map(|(e, _)| e.as_str());
        let bound = Bound {
            names: Names::only(
                h.caps.iter().map(|c| c.effect.as_str()).chain(rows),
                &self.idx,
            ),
            ground: Ground::of(&[GroundAtom::Diverge]),
            edges: Edges::ALL,
        };
        let outside: Vec<String> = (reach.ambient.iter())
            .filter(|a| !bound_admits(&bound, &Atom::row(a), &self.idx))
            .map(|a| format!("`{a}`"))
            .collect();
        if outside.is_empty() {
            return;
        }
        let msg = format!(
            "canonical handler `{}` destroys `{t}` here, whose drop glue runs {} with no capability, outside the trait row of `{}`",
            h.name,
            outside.join(", "),
            h.effect
        );
        self.err(Rule::Canon, at, msg);
    }

    /// A nested trait capability `x<args>` at its trait bound's signature (R-Canon clause 3):
    /// the effect's, at the bound's receiver, `shared` for a stateless trait (clause 10).
    fn trait_cap_sig(&self, x: &str, args: Vec<Ty>) -> CapSig {
        let mut sig = self.effect_sig(x, args);
        if let Some(b) = self.idx.canon_bound(x) {
            sig.attrs.recv = b.attrs.recv;
        }
        sig
    }

    /// The Δ_inst an installation supplies a canonical handler, `caps` saying how each is
    /// supplied, as code that sees no installation takes it, adding nothing: each trait-row
    /// capability its effect's least signature at its defaults, as the bound takes it, serving
    /// no region, and each nested trait capability its trait bound's least (diverging unless
    /// every op is `terminates`).
    fn canon_inst(&self, caps: &[CanonCap]) -> Vec<CapInfo> {
        (caps.iter().enumerate())
            .map(|(i, cc)| {
                let sig = match cc {
                    CanonCap::Row(x, _) => self.effect_sig(x, self.effect_args(x, Vec::new())),
                    CanonCap::Trait(x, args) => {
                        let mut sig = self.trait_cap_sig(x, args.clone());
                        if (self.idx.effect_decl(x.as_str()))
                            .is_none_or(|e| e.ops.iter().any(|o| !o.terminates))
                        {
                            sig.row.insert(Atom::Ground(GroundAtom::Diverge));
                        }
                        sig
                    }
                };
                CapInfo::new(sig, Level::nth(i), i)
            })
            .collect()
    }

    /// What a `with` of `h` (the canonical handler or the trait bound), whose unit's summary is
    /// `s`, learns of its clauses at the Δ_inst an installation supplies that adds nothing:
    /// each trait-row capability its effect's least signature at its defaults, as the bound
    /// takes it, and each nested trait capability its trait bound's least (diverging unless
    /// every op is `terminates`), so what `h` does on its own stays: what its clauses destroy
    /// runs with no capability, in its clause row as at any `with` (a type argument's glue
    /// where a declaration or installation fixes it, `canon_glue_reach`). A
    /// nested trait capability is installed by the installation itself (clause 5): its effect
    /// is in no row.
    fn canon_site(&mut self, h: &'p HandlerDecl, s: &InstSummary) -> (CapSig, withfacts::Precheck) {
        let hi = s.handler.as_ref().expect("a handler's summary");
        let params: Vec<Ty> = TypeParam::types(&h.tparams)
            .map(|tp| Ty::Param(tp.name.clone()))
            .collect();
        let caps = self.idx.canon_caps(h, &params);
        let inst = self.canon_inst(&caps);
        let site = WithSite {
            inst: &inst,
            own: (None, Level::nth(inst.len())),
            sub: &[],
            regions: &BTreeMap::new(),
            unfixed: &[],
            reaches_params: false,
            body: None,
            answer: BTreeMap::new(),
        };
        let pre = self.site_precheck(h, &hi.facts, &site);
        let Some(effect) = self.idx.effect_decl(h.effect.as_str()) else {
            return (self.effect_sig(&h.effect, Vec::new()), pre);
        };
        self.mute += 1;
        let sig = self.handler_sig(h, effect, &[], &inst, None, hi.resume);
        self.mute -= 1;
        let mut sig = self.instance_sig(h, &inst, sig, &pre);
        for (c, cc) in inst.iter().zip(&caps) {
            if matches!(cc, CanonCap::Trait(..)) {
                sig.row.remove(&c.sig.atom());
            }
        }
        (sig, pre)
    }

    /// `with c = canon E<τ̄>[c̄] { body }` (R-Canon clauses 4–5): resolvable at every
    /// instantiation, and checked as a `with` of `E`'s trait bound.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_with_canon(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        cap: &str,
        (effect, effect_span): (&str, Span),
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        body: &Block,
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let Some(b) = self.idx.canon_bound(effect) else {
            let msg = format!(
                "`{effect}` is not a trait effect: no `canon` declaration or bound names it"
            );
            self.err(Rule::Canon, effect_span, msg);
            return ExprInfo::of(Ty::Error);
        };
        if let Some(e) = self.idx.effect_decl(effect) {
            let mut args: Vec<Ty> = targs.iter().map(|(t, _)| t.clone()).collect();
            fill_type_defaults(&e.tparams, &mut args);
            // The root's region is the code's `_`.
            let at = served(ctx, caps);
            let served = Some(at).filter(|r| *r != self.ambient_reg());
            let formed = args.iter().all(|t| !has_error(t) && t.is_sized());
            if formed
                && let Some(why) = self.canon_unresolved(effect, &args, served.unwrap_or(AMBIENT))
            {
                if !self.wants_absent(effect, &args, &why) {
                    let msg = why.unserved(effect, &args, "here").unwrap_or_else(|| {
                        format!(
                            "no canonical handler of `{effect}<{}>` is declared for every instance{}",
                            show_tys(&args),
                            why.because()
                        )
                    });
                    let root = why.root(effect, &args);
                    self.err_lacking(span, msg, None, root, served.unwrap_or(AMBIENT));
                }
            } else if formed {
                let at = if at == AMBIENT {
                    self.ambient_reg()
                } else {
                    at
                }
                .to_string();
                let args = args.iter().map(|t| self.resolve_regions(ctx, t)).collect();
                let uses = self.canon_uses(vec![(effect.to_string(), args)], &at);
                // What the installation supplies, one capability per trait-row effect.
                let inst: Vec<CapInfo> = (caps.iter())
                    .filter_map(|a| match &a.kind {
                        CapArgKind::Name(n) | CapArgKind::Region(n, _) => {
                            ctx.drops_bound_cap(n).cloned()
                        }
                    })
                    .collect();
                self.canon_use_pools(Some(ctx), (&uses, &inst), &at, span);
            }
            self.reach_canons(effect, &args);
        }
        self.check_with(
            ctx,
            flow,
            cap,
            (&b.name, effect_span),
            targs,
            caps,
            &[],
            body,
            span,
            exp,
        )
    }

    /// A `canon` installation of `effect` at `args` reaches the canonical handler serving it,
    /// and those it installs in turn: one per trait effect at a type parameter (R-Canon clause
    /// 5) and, for a `reflect` or `canon` bound, at each field type or argument. Native lowering
    /// lowers each and reads the type of each `loop` and `with` in it (`Literals::exprs`), which
    /// a library handler, checked only where reached (decision 2440), has only if checked; a
    /// handler with neither is not reached. At a type parameter of the unit bounded
    /// `canon(E)`, none: each instantiation reaches its instance's (`type_args_in`). Where the
    /// arguments are otherwise not known, every canonical handler of the effect; a field
    /// binder's are reached where its derived impl is installed. The verdict reads none of this.
    /// Known arguments resolve from one `Fuel`, as the installation's resolution does: a walk
    /// past it stops where resolution was reported (R-Canon clause 13). Where a W-Type
    /// expansive use makes instances unbounded, each handler is walked at its first instance.
    pub(super) fn reach_canons(&mut self, effect: &str, args: &[Ty]) {
        self.wf_marks.set(self.wf_marks.get() + 1);
        if args.iter().any(|t| self.reflect.field_type_in(t).is_some()) {
            return;
        }
        if let [Ty::Param(p), ..] = args
            && tp_lookup(self.scope.tparams.tps(), p)
                .is_some_and(|tp| tp.bound.canon.iter().any(|c| c.effect == effect))
        {
            return;
        }
        fn abstract_ty(t: &Ty) -> bool {
            matches!(t, Ty::Param(_)) || t.args().any(|(_, a)| abstract_ty(a))
        }
        let mut seen: HashSet<(String, Vec<Ty>)> = HashSet::new();
        let finite = self.idx.finite();
        let mut walked: HashSet<&'p str> = HashSet::new();
        let mut work = vec![(effect.to_string(), args.to_vec())];
        // Which handlers are reached hangs on no region.
        let fuel = Fuel::serving(AMBIENT);
        while let Some(at) = work.pop() {
            if seen.contains(&at) {
                continue;
            }
            let (e, a) = (&at.0, &at.1);
            let served: Vec<(&'p HandlerDecl, Vec<Ty>)> = if a.iter().any(abstract_ty) {
                (self.idx.canons_of(e).iter())
                    .filter_map(|c| self.idx.handler(&c.handler))
                    .map(|h| {
                        let own = TypeParam::types(&h.tparams).map(|tp| Ty::Param(tp.name.clone()));
                        (h, own.collect())
                    })
                    .collect()
            } else {
                (self.idx.canon_resolve_in(e, a, &fuel).into_iter())
                    .map(|r| (r.handler, r.targs))
                    .collect()
            };
            for (h, targs) in served {
                if !finite && !walked.insert(&h.name) {
                    continue;
                }
                let unit = Unit::Handler(&h.name);
                if walk::canon_needs_check(h) {
                    self.note_quiet(view::QuietRead::Reached(unit));
                    self.view.reach(unit);
                }
                work.extend(self.installs(h, &targs, AMBIENT));
            }
            seen.insert(at);
        }
    }

    /// The type a loop domain reflects and the traits its fields have, if it may be reflected
    /// (W-FieldLoop clause 1, R-Reflect clause 1), for the form `form` that ranges over it.
    fn loop_domain(
        &mut self,
        d: &LoopDomain,
        form: DomainForm,
    ) -> Option<(Ty, BinderKind, Vec<String>)> {
        let (t, at, structs) = match d {
            LoopDomain::Variants(t, at) => (t, *at, false),
            LoopDomain::Fields(t, at) => (t, *at, true),
            LoopDomain::VariantFields(v, at) => {
                return match self.reflect.binder(v) {
                    Some(b) if b.kind == BinderKind::Variant => Some((
                        b.of.clone(),
                        BinderKind::Field(Some(v.clone())),
                        b.traits.clone(),
                    )),
                    _ => {
                        let form = match form {
                            DomainForm::Lit => format!("`[{v}] {{ … }}`"),
                            DomainForm::Loop | DomainForm::Match => format!("`{v}.fields()`"),
                        };
                        let msg = format!(
                            "{form} names no variant binder `{v}` of an enclosing `comptime for` or `comptime match`"
                        );
                        self.err(Rule::FieldLoop, *at, msg);
                        None
                    }
                };
            }
        };
        if !self.check_ty_wf(t, at) {
            return None;
        }
        let kind = if structs {
            BinderKind::Field(None)
        } else {
            BinderKind::Variant
        };
        let form = match (form, structs) {
            (DomainForm::Lit, _) => format!("`{t} {{ [..]: … }}`"),
            (DomainForm::Match, _) => format!("`comptime match` on `{t}`"),
            (DomainForm::Loop, true) => format!("`fields<{t}>()`"),
            (DomainForm::Loop, false) => format!("`variants<{t}>()`"),
        };
        let bad = |why: String| format!("{form}: {why}");
        match t {
            Ty::Param(p) => {
                let rb =
                    tp_lookup(self.scope.tparams.tps(), p).and_then(|tp| tp.bound.reflect.clone());
                match rb {
                    Some(rb) if structs && !rb.structs_only => {
                        self.err(
                            Rule::FieldLoop,
                            at,
                            bad(format!(
                                "`{p}` may be an enum; bound it `{p}: reflect struct(…)`"
                            )),
                        );
                        None
                    }
                    Some(rb) => Some((
                        t.clone(),
                        kind,
                        rb.traits.iter().map(|(n, _)| n.clone()).collect(),
                    )),
                    None => {
                        self.err(
                            Rule::FieldLoop,
                            at,
                            bad(format!("`{p}` is not bounded by `reflect`")),
                        );
                        None
                    }
                }
            }
            Ty::Named(n, ..)
                if self.idx.struct_decl(n).is_some()
                    || !structs && self.idx.enum_decl(n).is_some() =>
            {
                let rb = ReflectBound {
                    structs_only: structs,
                    traits: Vec::new(),
                };
                match self.unreflectable(t, &rb) {
                    Some(why) => {
                        self.err(Rule::Reflect, at, bad(why));
                        None
                    }
                    None => Some((t.clone(), kind, Vec::new())),
                }
            }
            _ => {
                let need = if structs {
                    "a struct"
                } else {
                    "a struct or enum"
                };
                self.err(Rule::FieldLoop, at, bad(format!("`{t}` is not {need}")));
                None
            }
        }
    }

    /// `comptime for x in d { body }` (W-FieldLoop): the body checked once, as a bounded loop's,
    /// with `x` a variant, or a field of a fresh type `x` bounded as its owner's parameter is.
    /// It initialises nothing: `o.[x] = …` on uninitialised storage is R-Init (`init.rs`).
    pub(super) fn check_field_loop(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (var, var_span): (&str, Span),
        domain: &LoopDomain,
        body: &Block,
        span: Span,
    ) -> ExprInfo {
        let Some((of, kind, traits)) = self.loop_domain(domain, DomainForm::Loop) else {
            return ExprInfo::of(Ty::Error);
        };
        let field = kind != BinderKind::Variant;
        if field {
            self.bind_field(var, var_span, &of, kind, traits);
        } else {
            self.reflect.binders.push(Binder {
                name: var.to_string(),
                of: of.clone(),
                kind,
                traits,
            });
        }
        let mut info = self.check_loop(ctx, flow, None, body, None, span, expr::LoopShape::Field);
        if field {
            self.unbind_field();
        } else {
            self.reflect.binders.pop();
        }
        if info.ty != Ty::Never && info.ty != Ty::Error {
            self.expect_ty(&Ty::Unit, &info.ty, span);
        }
        info.ty = Ty::Unit;
        info
    }

    /// The type of place `x.[f]` (W-FieldLoop clause 2): `f`'s field type, under a value of the
    /// type it reflects, or under a view of the variant it ranges over.
    pub(super) fn reflect_field_ty(
        &mut self,
        ctx: &Ctx,
        base: &Expr,
        bt: Ty,
        f: &str,
        eff: &mut Eff,
        span: Span,
    ) -> Ty {
        let Some(b) = self
            .reflect
            .binder(f)
            .filter(|b| b.kind != BinderKind::Variant)
            .cloned()
        else {
            let msg = format!("`{f}` is not the binder of an enclosing field loop");
            self.err(Rule::FieldLoop, span, msg);
            return Ty::Error;
        };
        if let BinderKind::Field(Some(v)) = &b.kind {
            let mut root = base;
            while let ExprKind::Deref(x, _) = &root.kind {
                root = x;
            }
            let viewed = matches!(&root.kind, ExprKind::Var(p) if self.reflect.views.iter().rev().any(|(q, w)| q == p && w == v));
            if !viewed {
                let msg = format!(
                    "`{f}` is a payload field of variant `{v}`: write `p.[{f}]` for the binder `p` of a `match &x {{ [{v}](p) => … }}`"
                );
                self.err(Rule::FieldLoop, span, msg);
                return Ty::Error;
            }
        }
        let _ = ctx;
        let mut t = bt;
        while matches!(t, Ty::Borrow(..) | Ty::Boxed(..)) {
            t = self.deref_ty(&t, eff, span);
        }
        if !has_error(&t) && !t.eq_up_to_regions(&b.of) {
            let msg = format!("`{f}` is a field of `{}`, not of `{t}`", b.of);
            self.err(Rule::FieldLoop, span, msg);
            return Ty::Error;
        }
        Ty::Param(f.to_string())
    }

    /// `f.name`, `f.index`, `type_name<T>()` (W-FieldLoop): constants of the declaration.
    pub(super) fn check_reflect_query(&mut self, q: &ReflectQuery, span: Span) -> ExprInfo {
        match q {
            ReflectQuery::Name(b) | ReflectQuery::Index(b) => {
                if self.reflect.binder(b).is_none() {
                    let msg = format!("`{b}` is not the binder of an enclosing `comptime for`");
                    self.err(Rule::FieldLoop, span, msg);
                }
                ExprInfo::of(match q {
                    ReflectQuery::Name(_) => Ty::Str,
                    _ => USIZE,
                })
            }
            ReflectQuery::TypeName(t, at) => {
                self.check_ty_wf(t, *at);
                ExprInfo::of(Ty::Str)
            }
        }
    }

    /// W-FieldLoop clause 2 at a store: a value whose type names a field binder's type, stored
    /// where that type is not named, would outlive its iteration. Reported instead of W-Type.
    pub(super) fn field_escape(&mut self, stored: &Ty, into: &Ty, span: Span) -> bool {
        let Some(f) = self.reflect.field_type_in(stored) else {
            return false;
        };
        if self.reflect.field_type_in(into).is_some() {
            return false;
        }
        let msg = format!(
            "a `{stored}` stored in a `{into}` outlives this iteration of the loop over `{f}`, whose field type it names"
        );
        self.err(Rule::FieldLoop, span, msg);
        true
    }

    /// `match &x { [v](p) => e₁, _ => e₂ }` (W-FieldLoop clause 6): a by-borrow `match` on the
    /// variant binder `v`, `p` borrowing `x` itself, holding its loan as a payload binder holds
    /// the scrutinee's (`borrow_scrutinee`), and depending on its variant node.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_variant_match(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        m: Mutability,
        scrutinee: &Expr,
        (variant, variant_span): (&str, Span),
        binder: Option<&(String, Span)>,
        (then, otherwise): (&Expr, &Expr),
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let of = match self.reflect.binder(variant) {
            Some(b) if b.kind == BinderKind::Variant => b.of.clone(),
            _ => {
                let msg =
                    format!("`[{variant}]` names no variant binder of an enclosing `comptime for`");
                self.err(Rule::FieldLoop, variant_span, msg);
                Ty::Error
            }
        };
        let s = self.borrow_scrutinee(ctx, flow, m, scrutinee);
        let t = &s.ty;
        if !has_error(t) && !has_error(&of) && !t.eq_up_to_regions(&of) {
            let msg = format!("`match` on `{t}`, but `{variant}` is a variant of `{of}`");
            self.err(Rule::FieldLoop, scrutinee.span, msg);
        }
        if s.non_unique && binder.is_some() {
            self.err_shape_stable(variant_span);
        }
        let mut value = ValueJoin::new(s.eff);
        let mut held = flow.clone();
        ctx.scopes.push(Scope::default());
        let depth = ctx.scopes.len();
        if let Some((p, at)) = binder {
            let bty = Ty::Borrow(m, Box::new(s.ty), None);
            let id = self.declare(ctx, &mut held, p, bty, None, *at);
            held.record_stores(id, &s.origins, *at, true);
            held.set_origins(&ctx.locals, id, s.origins);
            self.reflect.views.push((p.clone(), variant.to_string()));
        }
        let first = self.check_arm_body(ctx, &mut held, then, depth, exp);
        if binder.is_some() {
            self.reflect.views.pop();
        }
        self.join_value(&mut value, first, "`match` arms", span);
        let mut rest = std::mem::take(flow);
        ctx.scopes.push(Scope::default());
        let depth = ctx.scopes.len();
        let second = self.check_arm_body(ctx, &mut rest, otherwise, depth, exp);
        self.join_value(&mut value, second, "`match` arms", span);
        *flow = self.merge(ctx, held, rest, span);
        let mut info = value.finish();
        if flow.dead {
            info.ty = Ty::Never;
        }
        info
    }

    /// `[v] {}` (W-FieldLoop clause 5): variant `v` of the type `v` ranges over, evaluating
    /// nothing. It is a whole value at every instance only when the declaration gives no
    /// variant a payload field, which no `reflect` bound states.
    pub(super) fn check_fieldless_lit(&mut self, domain: &LoopDomain, span: Span) -> ExprInfo {
        let Some((of, ..)) = self.loop_domain(domain, DomainForm::Lit) else {
            return ExprInfo::of(Ty::Error);
        };
        let v = match domain {
            LoopDomain::VariantFields(v, _) => v.as_str(),
            LoopDomain::Variants(..) | LoopDomain::Fields(..) => "v",
        };
        // `loop_domain` admits a declared struct or enum, or a `reflect`-bounded parameter.
        let why = match &of {
            Ty::Named(n, ..) => match self.idx.struct_decl(n) {
                Some(s) => (!s.fields.is_empty()).then(|| format!("struct `{of}` has fields")),
                None => (self.idx.enum_decl(n).into_iter())
                    .flat_map(|e| &e.variants)
                    .find(|w| !w.fields.is_empty())
                    .map(|w| format!("variant `{}` of `{of}` has a payload field", w.name)),
            },
            _ => Some(format!(
                "`{of}` is a type parameter, and no bound promises its variants have no payload field"
            )),
        };
        if let Some(why) = why {
            let msg = format!(
                "`[{v}] {{}}` builds a variant with no payload field, but {why}: build it with `[{v}] {{ [f]: e }}`"
            );
            self.err(Rule::FieldLoop, span, msg);
            return ExprInfo::of(Ty::Error);
        }
        ExprInfo::of(of)
    }

    /// `T { [f]: e }` or `[v] { [f]: e }` (W-FieldLoop clause 5): `e` checked once as a field
    /// loop's body, with `f` a field binder as there. The fields earlier iterations evaluated
    /// are a pending ghost the literal holds across the back edge (clause 3): owned by the
    /// literal, so only a linear one is owed at an abort or exit (R-Edge clause 2, W-Exit
    /// clause 4); an abort or exit out of `e` destroys them, checked once as `destroy` of the
    /// whole, under the aborts' causes for an abort.
    pub(super) fn check_reflect_lit(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (field, field_span): (&str, Span),
        domain: &LoopDomain,
        value: &Block,
        span: Span,
    ) -> ExprInfo {
        let Some((of, kind, traits)) = self.loop_domain(domain, DomainForm::Lit) else {
            return ExprInfo::of(Ty::Error);
        };
        self.bind_field(field, field_span, &of, kind, traits);
        let want = Ty::Param(field.to_string());
        let ghost = ctx.locals.len();
        let what = format!("the fields of a `{of}` literal evaluated so far");
        let mut l = LocalInfo::new(what, LocalKind::Pending, want.clone(), ctx.level, span);
        l.literal = true;
        ctx.locals.push(l);
        flow.set(ghost, true);
        ctx.pending.push(ghost);
        let shape = expr::LoopShape::Lit { ghost, want: &want };
        let mut info = self.check_loop(ctx, flow, None, value, None, span, shape);
        let origins = flow.origins(ghost).clone();
        ctx.pending.retain(|&id| id != ghost);
        flow.set(ghost, false);
        self.unbind_field();
        let exits = any_expr(value, |e| {
            matches!(
                e.kind,
                ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_)
            )
        });
        if !self.is_linear(&of) && self.must_destroy(&of) {
            let var = format!("<the fields of a `{of}` literal evaluated so far>");
            if info.eff.edges().a {
                let why = info.eff.aborts_why(|_| true);
                let mut at = flow.clone();
                let destroy = self.under(why, |me| {
                    me.check_destroy_value(ctx, &mut at, None, &of, BTreeSet::new(), &var, span)
                        .eff
                });
                info.eff.join(destroy);
            }
            if exits {
                let mut at = flow.clone();
                let destroy =
                    self.check_destroy_value(ctx, &mut at, None, &of, BTreeSet::new(), &var, span);
                info.eff.join(destroy.eff);
            }
        }
        ExprInfo {
            origins,
            ..ExprInfo::new(of, info.eff)
        }
    }

    /// Binds field binder `var` over `of` (W-FieldLoop clause 2): a fresh type of `of`'s kind
    /// (`destr_with`, so `forget` over a `copy` parameter), whose drop row is its owner's
    /// (`drop_row`), so what destroying a field needs is within what destroying the whole does.
    /// A type is its spelling (`Ty::Param`), so a binder spelled like a type parameter in scope
    /// would capture every type written outside its body that names that parameter (a
    /// parameter's, a local's, a field's, a row's): W-Name clause 5, at the binder.
    fn bind_field(
        &mut self,
        var: &str,
        var_span: Span,
        of: &Ty,
        kind: BinderKind,
        traits: Vec<String>,
    ) {
        let shadowed = (self.scope.tparams.iter())
            .any(|tp| tp.bound.sort == ParamSort::Type && tp.name == var);
        if shadowed {
            let whose = match self.reflect.field_owner(var) {
                Some(_) => "an enclosing field binder",
                None => "a type parameter",
            };
            let msg = format!(
                "field binder `{var}` is spelled like {whose} in scope: a type written outside its body that names `{var}` would read the binder there"
            );
            self.err(Rule::Name, var_span, msg);
        }
        // A type's fields are of its kind or a weaker one (R-Kinds).
        let bound = TypeBoundDecl {
            destr: Some(self.idx.destr_with(of, self.scope.tparams.tps())),
            ..TypeBoundDecl::default()
        };
        self.scope.tparams.push(TypeParam {
            name: var.to_string(),
            bound,
            default: None,
            span: var_span,
        });
        self.reflect.binders.push(Binder {
            name: var.to_string(),
            of: of.clone(),
            kind,
            traits,
        });
    }

    fn unbind_field(&mut self) {
        self.reflect.binders.pop();
        self.scope.tparams.pop();
    }

    /// `comptime match &x { [v](p) => e }` (W-FieldLoop clause 6): `v` a variant binder over
    /// `x`'s type, as `comptime for v in variants<τ>()` binds it, and `e` checked once as that
    /// loop's view of `x` (`p` holding its loan, `borrow_scrutinee`) with no other arm; its type
    /// is the `match`'s.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_reflect_match(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        m: Mutability,
        scrutinee: &Expr,
        (variant, variant_span): (&str, Span),
        binder: Option<&(String, Span)>,
        arm: &Expr,
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        let s = self.borrow_scrutinee(ctx, flow, m, scrutinee);
        if has_error(&s.ty) {
            return ExprInfo::of(Ty::Error);
        }
        let domain = LoopDomain::Variants(s.ty.clone(), scrutinee.span);
        let Some((of, kind, traits)) = self.loop_domain(&domain, DomainForm::Match) else {
            return ExprInfo::of(Ty::Error);
        };
        if s.non_unique && binder.is_some() {
            self.err_shape_stable(variant_span);
        }
        let mut value = ValueJoin::new(s.eff);
        self.reflect.binders.push(Binder {
            name: variant.to_string(),
            of,
            kind,
            traits,
        });
        ctx.scopes.push(Scope::default());
        let depth = ctx.scopes.len();
        if let Some((p, at)) = binder {
            let bty = Ty::Borrow(m, Box::new(s.ty), None);
            let id = self.declare(ctx, flow, p, bty, None, *at);
            flow.record_stores(id, &s.origins, *at, true);
            flow.set_origins(&ctx.locals, id, s.origins);
            self.reflect.views.push((p.clone(), variant.to_string()));
        }
        let info = self.check_arm_body(ctx, flow, arm, depth, exp);
        if binder.is_some() {
            self.reflect.views.pop();
        }
        self.reflect.binders.pop();
        self.join_value(&mut value, info, "`comptime match`", span);
        let mut info = value.finish();
        if flow.dead {
            info.ty = Ty::Never;
        }
        info
    }
}

/// `reflect(B, …)` or `reflect struct(B, …)` as written.
fn reflect_bound_text(rb: &ReflectBound) -> String {
    let names: Vec<&str> = rb.traits.iter().map(|(t, _)| t.as_str()).collect();
    let s = if rb.structs_only { "struct" } else { "" };
    format!("reflect {s}({})", names.join(", ")).replace("reflect (", "reflect(")
}

fn show_tys(ts: &[Ty]) -> String {
    ts.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ")
}

fn show_args(ts: &[(Ty, Span)]) -> String {
    ts.iter()
        .map(|(t, _)| t.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod tests;
