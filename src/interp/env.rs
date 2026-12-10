//! Environments: persistent binding lists and capability resolution.

use std::borrow::Cow;

use super::*;

#[derive(Clone, Copy)]
pub(super) enum Bind {
    Cell(Id),
    Cap(Id),
    SelfObj(Id),
    SelfInst(Id),
}

/// What a `comptime for` binder stands for (W-FieldLoop): a variant of type `of`, or field
/// `field` of it.
#[derive(Clone)]
pub(super) struct ReflBind {
    pub(super) of: Rc<Ty>,
    pub(super) variant: Rc<ReflVariant>,
    pub(super) field: Option<usize>,
}

impl ReflBind {
    pub(super) fn field(&self) -> Option<&ReflField> {
        self.field.map(|i| &self.variant.fields[i])
    }
}

pub(super) enum Entry<'p> {
    /// A name as spelled; a local spelled `self` shadows `self` at run time (R-binder-self-let).
    Name(&'p str, Bind),
    /// Type arguments last declared first, as `Ty::subst_ty` takes them; the innermost one is
    /// the env's (a field binder's copies its enclosing one and adds the binder).
    Types(Vec<(&'p str, Ty)>),
    /// A `with r { … }` activation of region `.0`.
    Active(Id),
    /// A `comptime for` binder.
    Refl(&'p str, ReflBind),
    /// The regions the frame's written types name that no binding holds (`region-identity`).
    Regions(Rc<identity::Scope<'p>>),
}

pub(super) struct EnvNode<'p> {
    pub(super) entry: Entry<'p>,
    pub(super) next: Env<'p>,
}

pub(super) type Env<'p> = Option<Rc<EnvNode<'p>>>;

/// The bindings of `env`, innermost first.
fn nodes<'e, 'p>(env: &'e Env<'p>) -> impl Iterator<Item = &'e EnvNode<'p>> {
    std::iter::successors(env.as_deref(), |n| n.next.as_deref())
}

/// The innermost frame's region scope (`region-identity`).
pub(super) fn scope<'e, 'p>(env: &'e Env<'p>) -> Option<&'e identity::Scope<'p>> {
    nodes(env).find_map(|n| match &n.entry {
        Entry::Regions(s) => Some(&**s),
        _ => None,
    })
}

/// What region name `r` is bound to in `env`, innermost first: a value or capability binding
/// spelled `r`, or a region parameter a call fixed.
pub(super) enum Named {
    Bind(Bind),
    Param(Option<Id>),
}

pub(super) fn named_region(env: &Env<'_>, r: &str) -> Option<Named> {
    nodes(env).find_map(|n| match &n.entry {
        Entry::Name(x, b) if *x == r => Some(Named::Bind(*b)),
        Entry::Regions(s) => (s.params.iter())
            .find(|(x, _)| *x == r)
            .map(|&(_, id)| Named::Param(id)),
        _ => None,
    })
}

pub(super) fn env_caps<'e>(env: &'e Env<'_>) -> impl Iterator<Item = Id> + 'e {
    nodes(env).filter_map(|n| match n.entry {
        Entry::Name(_, Bind::Cap(i)) => Some(i),
        _ => None,
    })
}

/// The innermost binding of `name` in the value namespace. Type parameters (`Entry::Types`)
/// and `comptime for` binders (`Entry::Refl`, which W-Name counts as type parameters) are
/// not in it: neither shadows a value, so a variant spelled like one is still the variant, as
/// the checker and native lowering read it (decision 3854).
pub(super) fn lookup(env: &Env<'_>, name: &str) -> Option<Bind> {
    nodes(env).find_map(|n| match &n.entry {
        Entry::Name(x, b) => (*x == name).then_some(*b),
        Entry::Types(_) | Entry::Refl(..) | Entry::Active(_) | Entry::Regions(_) => None,
    })
}

/// What `comptime for` binder `name` stands for; ill-formed unless it is the innermost binding
/// of `name`.
pub(super) fn refl<'e>(env: &'e Env<'_>, name: &str) -> R<&'e ReflBind> {
    let found = nodes(env).find_map(|n| match &n.entry {
        Entry::Refl(x, r) if *x == name => Some(Some(r)),
        Entry::Name(x, _) if *x == name => Some(None),
        _ => None,
    });
    match found {
        Some(Some(r)) => Ok(r),
        _ => ill(format!("`{name}` is not a `comptime for` binder in scope")),
    }
}

pub(super) fn type_args<'e, 'p>(env: &'e Env<'p>) -> Option<&'e [(&'p str, Ty)]> {
    nodes(env).find_map(|n| match &n.entry {
        Entry::Types(ts) => Some(ts.as_slice()),
        _ => None,
    })
}

/// `env` with `comptime` binder `var` standing for `item`; a field binder also names its type.
pub(super) fn refl_env<'p>(var: &'p str, item: ReflBind, env: &Env<'p>) -> Env<'p> {
    let mut ienv = env.clone();
    if let Some(f) = item.field() {
        let mut types = vec![(var, f.ty.clone())];
        types.extend(type_args(env).into_iter().flatten().cloned());
        ienv = push(&ienv, Entry::Types(types));
    }
    push(&ienv, Entry::Refl(var, item))
}

pub(super) fn cap_env<'p>(params: &'p [CapParam], ids: impl IntoIterator<Item = Id>) -> Env<'p> {
    (params.iter().zip(ids)).fold(None, |env, (p, i)| bind(&env, &p.name, Bind::Cap(i)))
}

pub(super) fn type_env<'p>(
    env: Env<'p>,
    tparams: &'p [TypeParam],
    targs: impl IntoIterator<Item = Ty>,
) -> Env<'p> {
    let mut types: Vec<(&'p str, Ty)> = (TypeParam::types(tparams))
        .zip(targs)
        .map(|(tp, t)| (tp.name.as_str(), t))
        .collect();
    if types.is_empty() {
        return env;
    }
    types.reverse();
    push(&env, Entry::Types(types))
}

/// `t` with the type arguments `env` binds substituted; `t` itself, not a copy, outside generic
/// code.
pub(super) fn subst_ty_env<'t>(t: &'t Ty, env: &Env<'_>) -> Cow<'t, Ty> {
    match type_args(env) {
        Some(ts) => Cow::Owned(t.subst_ty(ts)),
        None => Cow::Borrowed(t),
    }
}

pub(super) fn push<'p>(env: &Env<'p>, entry: Entry<'p>) -> Env<'p> {
    Some(Rc::new(EnvNode {
        entry,
        next: env.clone(),
    }))
}

pub(super) fn bind<'p>(env: &Env<'p>, name: &'p str, b: Bind) -> Env<'p> {
    push(env, Entry::Name(name, b))
}

/// Whether a `with r { … }` activation encloses `env`.
pub(super) fn activated(env: &Env<'_>, r: Id) -> bool {
    nodes(env).any(|n| matches!(n.entry, Entry::Active(x) if x == r))
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `effect<args>` with its defaults filled, regions erased: the instance code is given.
    pub(super) fn effect_args_of(&self, effect: &str, mut args: Vec<Ty>) -> Vec<Ty> {
        if let Some(e) = self.idx.effect_decl(effect) {
            crate::syntax::fill_type_defaults(&e.tparams, &mut args);
        }
        args.iter().map(Ty::erase_regions).collect()
    }

    pub(super) fn cap_param_args(&self, p: &CapParam, env: &Env<'_>) -> Vec<Ty> {
        let args = (p.effect_args.iter())
            .map(|(t, _)| subst_ty_env(t, env).into_owned())
            .collect();
        self.effect_args_of(&p.effect, args)
    }

    pub(super) fn cap(&self, env: &Env<'_>, name: &str) -> R<Id> {
        match lookup(env, name) {
            Some(Bind::Cap(i)) => Ok(i),
            _ => ill(format!("`{name}` is not a capability in scope")),
        }
    }

    /// The innermost capability of instance `effect<args>` (regions erased), as the checker
    /// resolves it (`Ctx::cap_for_effect`).
    pub(super) fn cap_by_effect(&self, env: &Env<'_>, effect: &str, args: &[Ty]) -> Option<Id> {
        env_caps(env).find(|&i| self.inst_of(i, effect, args))
    }

    pub(super) fn inst_of(&self, i: Id, effect: &str, args: &[Ty]) -> bool {
        self.idx.includes(self.insts[i].effect, effect) && self.insts[i].args == args
    }

    /// The `Free` capability serving region `r`, innermost first, as the checker resolves
    /// `free⟨r⟩` (R-DropRow).
    pub(super) fn free_cap(&self, mut caps: impl Iterator<Item = Id>, r: Id) -> Option<Id> {
        caps.find(|&i| self.insts[i].role.frees() && self.insts[i].region == Some(r))
    }
}
