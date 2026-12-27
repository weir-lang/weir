//! The `region-identity` monitor (core.md §8.25): where a value is bound, returned or handed to
//! an op at a written type, each region the type names for storage the value holds (a box's,
//! an `Rc` cell's, a `Ref`'s or a `Gen`'s, a raw pointer's allocation, an owner's brand, a homed
//! value's `home`) is the run-time region that storage lies in.
//!
//! A run knows no expression's type, so a region name is resolved where the type is written:
//! `heap`, an owner binding by its value, a region-owning capability by its instance, and `_`,
//! `home` and region parameters by the frame's `Scope`, which a call builds by pairing its
//! parameters' declared types with its arguments and its capability parameters with the
//! regions their instances serve, as the checker's `region_pairs` pairs types. A type argument
//! is resolved where it is written, so the callee reads it in the caller's regions. In a
//! resolved type a region is `#n` (run-time region `n`), `?k` (a slot the walk fixes at the
//! first storage it meets: a region parameter, `_`, or an object's own `home`) or `?` (unknown:
//! nothing is checked).

use super::*;

/// The regions a frame's written types name that no binding of its environment holds: `_` (and
/// `caller`), `home` in drop glue, and its unit's region parameters (a closure's `for<r>`
/// binders), each the run-time region the call fixed it to; `None` where nothing fixed it, a
/// binder still shadowing what an outer one names.
pub(super) struct Scope<'p> {
    pub(super) ambient: Option<Id>,
    pub(super) home: Option<Id>,
    pub(super) params: Vec<(&'p str, Option<Id>)>,
    /// In a handler's clause environment: the effect arguments it handles, resolved, and
    /// those its installation wrote (`canon E<τ̄>`), which resolution matched regions aside.
    pub(super) handled: Vec<Ty>,
    pub(super) installed: Option<Vec<Ty>>,
}

impl Scope<'_> {
    /// Whether the scope says anything its environment would not without it: a closure's
    /// (`own_ambient` false) repeats its writer's `_` and `home`, so only its own binders count.
    pub(super) fn says(&self, own_ambient: bool) -> bool {
        !self.params.is_empty()
            || !self.handled.is_empty()
            || self.installed.is_some()
            || (own_ambient && (self.ambient.is_some() || self.home.is_some()))
    }
}

/// What a unit's entry pairs (`M::identity_enter`): its region binders, its capability and
/// value parameters with the capabilities it was given, whether `_` is its own (a function's
/// or a handler's) or its writer's (a closure's), and whether its parameters are a handler's
/// state fields.
pub(super) struct Entered<'u, 'p> {
    pub(super) name: &'u str,
    pub(super) rparams: Vec<&'p str>,
    pub(super) cparams: &'p [CapParam],
    pub(super) caps: &'u [Id],
    pub(super) params: &'p [Param],
    pub(super) own_ambient: bool,
    pub(super) handler: bool,
}

/// The region parameters among `tparams`.
pub(super) fn region_params(tparams: &[TypeParam]) -> Vec<&str> {
    (tparams.iter())
        .filter(|tp| tp.bound.sort == ParamSort::Region)
        .map(|tp| tp.name.as_str())
        .collect()
}

/// A region no check reads.
const ANY: &str = "?";

/// Run-time region `r` as a resolved type names it.
pub(super) fn known(r: Id) -> String {
    format!("#{r}")
}

/// What a resolved region text stands for.
enum Slot<'r> {
    Known(Id),
    Var(usize),
    /// One of these regions (`%a,b`): `_` of a handler whose owner fields share it.
    OneOf(&'r str),
    Any,
}

fn slot(r: &str) -> Slot<'_> {
    if let Some(n) = r.strip_prefix('#') {
        return n.parse().map_or(Slot::Any, Slot::Known);
    }
    if let Some(s) = r.strip_prefix('%') {
        return Slot::OneOf(s);
    }
    match r.strip_prefix('?') {
        Some(k) => k.parse::<usize>().map_or(Slot::Any, |k| Slot::Var(k - 1)),
        None => Slot::Any,
    }
}

/// The region text of any one of `rs`.
fn one_of(rs: &[Id]) -> String {
    let rs: Vec<String> = rs.iter().map(Id::to_string).collect();
    format!("%{}", rs.join(","))
}

/// One walk's fixed slots and what is left of its budget: a walk visits at most `BUDGET`
/// objects, so a long list handed through a recursion costs a constant per call.
pub(super) struct Walk {
    vars: Vec<Option<Id>>,
    budget: usize,
}

const BUDGET: usize = 64;

impl Walk {
    pub(super) fn new() -> Self {
        Walk {
            vars: Vec::new(),
            budget: BUDGET,
        }
    }

    /// A new slot, unfixed, as its region text.
    pub(super) fn var(&mut self) -> String {
        self.vars.push(None);
        format!("?{}", self.vars.len())
    }

    /// The region slot text `r` was fixed to, if it was.
    pub(super) fn fixed(&self, r: &str) -> Option<Id> {
        match slot(r) {
            Slot::Known(x) => Some(x),
            Slot::Var(k) => self.vars.get(k).copied().flatten(),
            Slot::OneOf(_) | Slot::Any => None,
        }
    }

    /// `t` with every slot this walk fixed written as its region, the others unknown.
    pub(super) fn settle(&self, t: &Ty) -> Ty {
        t.map_regions(&|r| match slot(r) {
            Slot::Known(_) | Slot::OneOf(_) => r.to_string(),
            Slot::Var(k) => (self.vars.get(k).copied().flatten()).map_or_else(|| ANY.into(), known),
            Slot::Any => ANY.into(),
        })
    }
}

/// Storage lying in region `lies` where the type names `named`, or names one of a handler's
/// owner fields' regions (`None`).
pub(super) struct Hit {
    named: Option<Id>,
    lies: Id,
    what: &'static str,
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The run-time region written region name `r` denotes in `env`, if a binding holds it.
    pub(super) fn region_of(&self, env: &Env<'_>, r: &str) -> Option<Id> {
        match r {
            prelude::HEAP => Some(HEAP_REGION),
            AMBIENT | CALLER => scope(env)?.ambient,
            HOME => scope(env)?.home,
            _ if r.starts_with(['#', '?', '%']) => None,
            _ => match named_region(env, r)? {
                Named::Bind(Bind::Cell(c)) => self.owner_in_cell(c),
                Named::Bind(Bind::Cap(i)) => {
                    (self.insts[i].owns_region).then_some(self.insts[i].region)?
                }
                Named::Bind(_) => None,
                Named::Param(x) => x,
            },
        }
    }

    /// The region of the owner cell `c` holds, or holds a borrow of.
    fn owner_in_cell(&self, c: Id) -> Option<Id> {
        match self.cells[c].val.as_ref()? {
            Value::Owner(r) => Some(*r),
            Value::Ref(p, _) if p.path.is_empty() => match p.root {
                Root::Cell(d) => match self.cells[d].val.as_ref()? {
                    Value::Owner(r) => Some(*r),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// `t` as written in `env`, each region name resolved there and its type arguments
    /// substituted (they were resolved where they were written).
    pub(super) fn resolved(&self, env: &Env<'_>, t: &Ty) -> Ty {
        let t = t.map_regions(&|r| self.resolve_text(env, r));
        subst_ty_env(&t, env).into_owned()
    }

    fn resolve_text(&self, env: &Env<'_>, r: &str) -> String {
        if r.starts_with(['#', '?', '%']) {
            return r.to_string();
        }
        self.region_of(env, r).map_or_else(|| ANY.into(), known)
    }

    /// Fixes or compares slot `r` with `lies`, where storage of kind `what` lies.
    fn meet(&self, w: &mut Walk, r: &str, lies: Option<Id>, what: &'static str) -> Option<Hit> {
        let lies = lies?;
        let named = Some;
        match slot(r) {
            Slot::Known(n) if n != lies => Some(Hit {
                named: named(n),
                lies,
                what,
            }),
            Slot::Var(k) => match w.vars.get(k).copied()? {
                None => {
                    w.vars[k] = Some(lies);
                    None
                }
                Some(n) if n != lies => Some(Hit {
                    named: named(n),
                    lies,
                    what,
                }),
                Some(_) => None,
            },
            Slot::OneOf(s) if !s.split(',').any(|x| x.parse() == Ok(lies)) => Some(Hit {
                named: None,
                lies,
                what,
            }),
            _ => None,
        }
    }

    /// The first storage `v` holds that does not lie in the region resolved type `t` names for
    /// it. Borrows are not followed: what a borrow reaches was checked where it was bound by
    /// value. A value of another shape than `t` (a `Ty::Param` left unsubstituted) is skipped.
    pub(super) fn identity_walk(&self, w: &mut Walk, v: &Value<'p>, t: &Ty) -> Option<Hit> {
        match (t, v) {
            (Ty::Boxed(r, inner), Value::Obj(o)) if self.objs[*o].boxed => {
                (self.meet(w, r, self.objs[*o].region, "a box"))
                    .or_else(|| self.contents(w, *o, inner))
            }
            (Ty::Dyn(r, ..), Value::Obj(o)) if self.objs[*o].boxed => {
                self.meet(w, r, self.objs[*o].region, "a `dyn` box")
            }
            (Ty::Rc(_, r, inner), Value::Rc(o)) => {
                if let Some(hit) = self.meet(w, r, self.objs[*o].region, "an `Rc` cell") {
                    return Some(hit);
                }
                let payload = self.objs[*o].fields.first()?.as_ref()?;
                self.spend(w)?;
                self.identity_walk(w, payload, inner)
            }
            (Ty::Gen(r, _), Value::Gen(g, ..)) => self.meet(w, r, Some(*g), "a pool handle"),
            (Ty::RRef(r, _), Value::Ref(p, _)) => match (p.root, p.path.as_slice()) {
                (Root::Obj(o), [] | [PathStep::Content]) => {
                    self.meet(w, r, self.objs[o].region, "a `Ref`'s referent")
                }
                _ => None,
            },
            (Ty::Ptr(r, _), Value::Ptr { alloc, .. }) if backed(*alloc) => self.meet(
                w,
                r,
                Some(self.raw[*alloc].region),
                "a raw pointer's allocation",
            ),
            (Ty::Owner(_, Some(b), _), Value::Owner(g)) => {
                self.meet(w, b, Some(*g), "an owner's region")
            }
            (Ty::Named(_, h, args), Value::Obj(o)) => self.named_walk(w, *o, h.as_deref(), args),
            (Ty::Array(_, et), Value::Obj(o))
                if matches!(self.objs[*o].kind, ObjKind::Array(..)) =>
            {
                self.spend(w)?;
                (self.objs[*o].fields.iter().flatten()).find_map(|f| self.identity_walk(w, f, et))
            }
            _ => None,
        }
    }

    /// One object more against the walk's budget; `None` once it is spent.
    fn spend(&self, w: &mut Walk) -> Option<()> {
        w.budget = w.budget.checked_sub(1)?;
        Some(())
    }

    /// The contents of box `o` at type `t`: a cell's value, or the struct, variant or array the
    /// box is (`box_value`).
    fn contents(&self, w: &mut Walk, o: Id, t: &Ty) -> Option<Hit> {
        self.spend(w)?;
        match self.objs[o].kind {
            ObjKind::Cell => {
                let v = self.objs[o].fields.first()?.as_ref()?;
                self.identity_walk(w, v, t)
            }
            _ => match t {
                Ty::Named(_, h, args) => self.named_walk(w, o, h.as_deref(), args),
                _ => None,
            },
        }
    }

    /// Struct or variant `o` at its type's home `h` and type arguments `args`: each field at its
    /// declared type, `home` its home's slot (a new one when the type leaves it unknown, so the
    /// fields typed in `home` still agree with each other).
    pub(super) fn named_walk(
        &self,
        w: &mut Walk,
        o: Id,
        h: Option<&str>,
        args: &[Ty],
    ) -> Option<Hit> {
        let (tparams, sf, vf): (&[TypeParam], &[Param], &[(Ty, Span)]) = match self.objs[o].kind {
            ObjKind::Struct(s) => (&s.tparams, &s.fields, &[]),
            ObjKind::Variant(e, v) => (&e.tparams, &[], &v.fields),
            _ => return None,
        };
        let fields = sf.iter().map(|f| &f.ty).chain(vf.iter().map(|f| &f.0));
        // Made at the first field a walk reads.
        let mut at: Option<(String, Vec<(String, Ty)>)> = None;
        for (ft, fv) in fields.zip(&self.objs[o].fields) {
            let Some(fv) = fv else { continue };
            if fv.scalar() || !self.names_region_in(ft, &targ_of(tparams, args)) {
                continue;
            }
            let (home, sub) = at.get_or_insert_with(|| {
                let home = match h {
                    Some(h) if matches!(slot(h), Slot::Any) => w.var(),
                    Some(h) => h.to_string(),
                    None => ANY.into(),
                };
                (home, subst_for(tparams, args))
            });
            let ft = ft.map_regions(&|r| match r {
                HOME => home.clone(),
                prelude::HEAP => known(HEAP_REGION),
                _ => ANY.into(),
            });
            self.spend(w)?;
            if let Some(hit) = self.identity_walk(w, fv, &ft.subst_ty(sub)) {
                return Some(hit);
            }
        }
        None
    }

    /// A violation for `hit`, found where `site` binds a value.
    pub(super) fn identity_viol<T>(&self, hit: Hit, site: impl FnOnce() -> String) -> R<T> {
        let named = match hit.named {
            Some(n) => self.region_text(n),
            None => "`_`, one of its handler's owner fields' regions".into(),
        };
        viol(
            Monitor::RegionIdentity,
            format!(
                "{}: {} lies in {}, where its type names {named}",
                site(),
                hit.what,
                self.region_text(hit.lies),
            ),
        )
    }

    fn region_text(&self, r: Id) -> String {
        if r == HEAP_REGION {
            return "`heap`".into();
        }
        match self.regions[r].class {
            Some(c) => format!("{c} region {r}"),
            None => format!("allocator region {r}"),
        }
    }

    /// Checks value `v` against type `t` written in `env`, bound at `site`.
    pub(super) fn identity_at(
        &self,
        env: &Env<'_>,
        t: &Ty,
        v: &Value<'p>,
        site: impl FnOnce() -> String,
    ) -> R<()> {
        if v.scalar() || !self.names_region_in(t, &env_targ(env)) {
            return Ok(());
        }
        let t = self.resolved(env, t);
        match self.identity_walk(&mut Walk::new(), v, &t) {
            Some(hit) => self.identity_viol(hit, site),
            None => Ok(()),
        }
    }

    /// `let x: T = v`, statement `next - 1` of `b`: `v` at `T`.
    pub(super) fn identity_let(
        &self,
        b: &'p Block,
        next: usize,
        env: &Env<'_>,
        v: &Value<'p>,
    ) -> R<()> {
        match b.stmts.get(next.wrapping_sub(1)) {
            Some(Stmt::Let {
                name, ty: Some(t), ..
            }) => self.identity_at(env, t, v, || format!("`let {name}`")),
            _ => Ok(()),
        }
    }

    /// What unit `u`'s header, with `rets` (its result type, or the effect arguments it
    /// handles), asks of its entry whatever its type arguments, once per declaration `key`.
    pub(super) fn header<'x>(
        &self,
        key: usize,
        u: &Entered<'_, 'p>,
        rets: impl IntoIterator<Item = &'x Ty>,
    ) -> Header
    where
        'p: 'x,
    {
        self.prep.header(key, || {
            let always = !u.rparams.is_empty()
                || (u.cparams.iter()).any(|p| self.idx.carries_region(&p.effect));
            self.classify(always, u.params.iter().map(|p| &p.ty).chain(rets))
        })
    }

    /// Whether unit `u`'s entry, its header `h`, can check anything or tell its body anything
    /// under `env`'s type arguments, its result type or handled effect arguments aside: where
    /// `h` depends on them, a parameter whose type names a region there (`names_region_in`).
    /// Where none does and those types name none either, nothing fixes a slot: its scope would
    /// be empty and each walk would find nothing.
    pub(super) fn identity_needed(&self, h: Header, u: &Entered<'_, 'p>, env: &Env<'_>) -> bool {
        match h {
            Header::Never => false,
            Header::Always => true,
            Header::Depends => {
                let targ = env_targ(env);
                u.params.iter().any(|p| self.names_region_in(&p.ty, &targ))
            }
        }
    }

    /// A call's entry, where its header asks for one (`identity_enter`): `env` with unit `u`'s
    /// scope pushed where it says something, and its result type `ret` with the entry's slots
    /// fixed, where it names a region; `key` keys its declaration (`header`).
    pub(super) fn identity_call(
        &self,
        key: usize,
        u: &Entered<'_, 'p>,
        cells: &[Id],
        env: Env<'p>,
        ret: &Ty,
    ) -> R<(Env<'p>, Option<Ty>)> {
        let h = self.header(key, u, std::iter::once(ret));
        if let Header::Never = h {
            return Ok((env, None));
        }
        let names_ret = self.names_region_in(ret, &env_targ(&env));
        if !names_ret && !self.identity_needed(h, u, &env) {
            return Ok((env, None));
        }
        let vals: Vec<_> = cells.iter().map(|&c| self.cells[c].val.as_ref()).collect();
        let rets: &[&Ty] = if names_ret {
            std::slice::from_ref(&ret)
        } else {
            &[]
        };
        let (scope, mut tys) = self.identity_enter(u, &vals, &env, rets)?;
        let ret = tys.pop();
        Ok(match scope.says(u.own_ambient) {
            true => (push(&env, Entry::Regions(Rc::new(scope))), ret),
            false => (env, ret),
        })
    }

    /// A unit entered with capabilities `caps` and values `vals` for its declared capability
    /// and value parameters. Each capability whose effect carries a region fixes the slot its
    /// parameter names (`_` unwritten), then each value is walked at its parameter's type with
    /// the same slots, so storage outside the region a slot was fixed to is a hit. Gives the
    /// unit's scope, and each of `tys`, written in the unit's header, with the slots fixed.
    pub(super) fn identity_enter(
        &self,
        u: &Entered<'_, 'p>,
        vals: &[Option<&Value<'p>>],
        env: &Env<'p>,
        tys: &[&Ty],
    ) -> R<(Scope<'p>, Vec<Ty>)> {
        let mut w = Walk::new();
        // R-Home clause 15: a handler's owner fields are branded with the instance's `_`, yet
        // each owns a region of its own, so each brand is a slot of its own (decision 12707);
        // where two are, `_` is any one of their regions (decision 12873).
        let owner =
            |p: &Param| u.handler && matches!(&p.ty, Ty::Owner(_, Some(b), _) if b == AMBIENT);
        let amb = match u.params.iter().filter(|p| owner(p)).count() {
            0 | 1 => w.var(),
            n => {
                let owners: Vec<Id> = (u.params.iter().zip(vals))
                    .filter(|(p, _)| owner(p))
                    .filter_map(|(_, v)| match v {
                        Some(Value::Owner(r)) => Some(*r),
                        _ => None,
                    })
                    .collect();
                match owners.len() == n {
                    true => one_of(&owners),
                    false => ANY.into(),
                }
            }
        };
        let rparams: Vec<(&'p str, String)> = (u.rparams.iter()).map(|&r| (r, w.var())).collect();
        let text = |r: &str| -> String {
            if u.own_ambient && (r == AMBIENT || r == CALLER) {
                return amb.clone();
            }
            match rparams.iter().find(|(x, _)| *x == r) {
                Some((_, v)) => v.clone(),
                None => self.resolve_text(env, r),
            }
        };
        let typed = |t: &Ty| subst_ty_env(&t.map_regions(&text), env).into_owned();
        for (p, &i) in u.cparams.iter().zip(u.caps) {
            if !self.idx.carries_region(&p.effect) {
                continue;
            }
            let slot = text(p.region.as_deref().unwrap_or(AMBIENT));
            let what = "the storage it allocates";
            if let Some(hit) = self.meet(&mut w, &slot, self.insts[i].region, what) {
                return self
                    .identity_viol(hit, || format!("capability `{}` of `{}`", p.name, u.name));
            }
        }
        for (p, v) in u.params.iter().zip(vals) {
            let Some(v) = v.filter(|v| !v.scalar()) else {
                continue;
            };
            if !self.names_region_in(&p.ty, &env_targ(env)) {
                continue;
            }
            // A function's owner parameter's written brand is the slot it names: R-Home pairs it
            // with the argument's region (clause 6). A closure's is a slot of its own: its type
            // forgets a by-value owner's brand (R-Owner's brands), so its call pairs none. So is a
            // handler's owner field (decision 12707): an allocator's owns no `_`, and a reject
            // case's unchecked run may hold two.
            let own_slot = u.handler || !u.own_ambient;
            let t = match &p.ty {
                Ty::Owner(c, Some(_), ts) if own_slot => Ty::Owner(*c, Some(w.var()), ts.clone()),
                t => t.clone(),
            };
            w.budget = BUDGET;
            if let Some(hit) = self.identity_walk(&mut w, v, &typed(&t)) {
                return self
                    .identity_viol(hit, || format!("parameter `{}` of `{}`", p.name, u.name));
            }
        }
        let tys = tys.iter().map(|t| w.settle(&typed(t))).collect();
        let outer = scope(env);
        let scope = Scope {
            ambient: match u.own_ambient {
                true => w.fixed(&amb),
                false => outer.and_then(|s| s.ambient),
            },
            home: outer.filter(|_| !u.own_ambient).and_then(|s| s.home),
            params: (rparams.iter()).map(|(x, v)| (*x, w.fixed(v))).collect(),
            handled: Vec::new(),
            installed: None,
        };
        Ok((scope, tys))
    }

    /// A struct or variant `o` just made, or whose drop glue is about to run: its fields at
    /// their declared types under its type arguments, those typed in `home` in one region.
    pub(super) fn identity_obj(&self, o: Id, site: impl FnOnce() -> String) -> R<()> {
        let key = match self.objs[o].kind {
            ObjKind::Struct(s) => std::ptr::from_ref(s).addr(),
            ObjKind::Variant(_, v) => std::ptr::from_ref(v).addr(),
            _ => return Ok(()),
        };
        let h = self.prep.header(key, || match self.objs[o].kind {
            ObjKind::Struct(s) => self.classify(false, s.fields.iter().map(|f| &f.ty)),
            ObjKind::Variant(_, v) => self.classify(false, v.fields.iter().map(|f| &f.0)),
            _ => Header::Never,
        });
        if let Header::Never = h {
            return Ok(());
        }
        let targs = &self.objs[o].targs;
        match self.named_walk(&mut Walk::new(), o, Some(ANY), targs) {
            Some(hit) => self.identity_viol(hit, site),
            None => Ok(()),
        }
    }

    /// Value `v` handed at op `op` of instance `i`, its result (`arg` `None`) or parameter
    /// `arg`: at the op's declared type under the effect arguments the handler handles, and
    /// under those its installation wrote (`canon E<τ̄>`). An op signature's `_` is the
    /// region the instance serves, if it serves one, else the instance's `_` (R-Home clause 14).
    pub(super) fn identity_op(&self, i: Id, op: &str, arg: Option<usize>, v: &Value<'p>) -> R<()> {
        if v.scalar() {
            return Ok(());
        }
        let InstKind::User { env, .. } = &self.insts[i].kind else {
            return Ok(());
        };
        let s = scope(env);
        let effect = self.insts[i].effect;
        let (Some(d), Some(e)) = (self.idx.op(effect, op), self.idx.effect_decl(effect)) else {
            return Ok(());
        };
        let t = match arg {
            None => &d.ret,
            Some(k) => match d.params.get(k) {
                Some(p) => &p.ty,
                None => return Ok(()),
            },
        };
        let handled = s.map_or(&[][..], |s| &s.handled);
        let installed = s.and_then(|s| s.installed.as_deref());
        if !self.names_region_in(t, &targ_of(&e.tparams, handled))
            && !installed.is_some_and(|a| self.names_region_in(t, &targ_of(&e.tparams, a)))
        {
            return Ok(());
        }
        let amb = (self.insts[i].region)
            .or_else(|| s.and_then(|s| s.ambient))
            .map_or_else(|| ANY.into(), known);
        let t = t.map_regions(&|r| match r {
            prelude::HEAP => known(HEAP_REGION),
            AMBIENT => amb.clone(),
            _ => ANY.into(),
        });
        let none = Vec::new();
        let handled = s.map_or(&none, |s| &s.handled);
        for args in std::iter::once(handled).chain(s.and_then(|s| s.installed.as_ref())) {
            let t = t.subst_ty(&subst_for(&e.tparams, args));
            if let Some(hit) = self.identity_walk(&mut Walk::new(), v, &t) {
                return self.identity_viol(hit, || match arg {
                    None => format!("the result of `{effect}.{op}`"),
                    Some(k) => format!("argument {} of `{effect}.{op}`", k + 1),
                });
            }
        }
        Ok(())
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Whether a walk of a value at written type `t` can find what its construction or a later
    /// typed binding did not: `t` names a region a walk reads (a box's, a `dyn` box's, an `Rc`
    /// cell's, a `Ref`'s, a `Gen`'s or a `Ptr`'s, an owner's brand, a homed type's home, in its
    /// type arguments, an array's elements, or a field its declaration types at a region:
    /// `fields_name_region`), or a type parameter whose argument (`targ`) does. Of a type
    /// parameter no argument stands for, a walk checks nothing.
    pub(super) fn names_region_in<'x>(
        &self,
        t: &Ty,
        targ: &dyn Fn(&str) -> Option<&'x Ty>,
    ) -> bool {
        match t {
            Ty::Boxed(..) | Ty::Dyn(..) | Ty::Rc(..) | Ty::Gen(..) | Ty::RRef(..) | Ty::Ptr(..) => {
                true
            }
            Ty::Param(n) => targ(n).is_some_and(|a| self.names_region(a)),
            Ty::Owner(_, b, _) => b.is_some(),
            Ty::Named(n, h, args) => {
                h.is_some()
                    || self.fields_name_region(n)
                    || args.iter().any(|a| self.names_region_in(a, targ))
            }
            Ty::Array(_, t) => self.names_region_in(t, targ),
            _ => false,
        }
    }

    /// `names_region_in` where no type parameter stands for anything: a type written with its
    /// arguments substituted.
    pub(super) fn names_region(&self, t: &Ty) -> bool {
        self.names_region_in(t, &|_| None)
    }

    /// Whether struct or enum `n`'s declaration types a field at a region, through the named
    /// types and arrays its fields are: a store into such a field is not observed, so a value
    /// of the type is walked where it is next bound at a written type. Once per name.
    fn fields_name_region(&self, n: &TyName) -> bool {
        self.prep
            .fields_region(n.addr(), || self.decl_names_region(n, &mut Vec::new()))
    }

    /// `fields_name_region` of the declaration named `n`, `seen` the declarations above it.
    fn decl_names_region(&self, n: &str, seen: &mut Vec<usize>) -> bool {
        let (key, fields): (usize, Vec<&'p Ty>) = if let Some(s) = self.idx.struct_decl(n) {
            let tys = s.fields.iter().map(|f| &f.ty).collect();
            (std::ptr::from_ref(s).addr(), tys)
        } else if let Some(e) = self.idx.enum_decl(n) {
            let tys = (e.variants.iter()).flat_map(|v| v.fields.iter().map(|f| &f.0));
            (std::ptr::from_ref(e).addr(), tys.collect())
        } else {
            return false;
        };
        if seen.contains(&key) {
            return false;
        }
        seen.push(key);
        fields.into_iter().any(|t| self.decl_field_region(t, seen))
    }

    /// Whether declared field type `t` names a region whatever its declaration's type
    /// arguments (a type parameter is its argument's, which the type naming the declaration
    /// carries).
    fn decl_field_region(&self, t: &Ty, seen: &mut Vec<usize>) -> bool {
        match t {
            Ty::Boxed(..) | Ty::Dyn(..) | Ty::Rc(..) | Ty::Gen(..) | Ty::RRef(..) | Ty::Ptr(..) => {
                true
            }
            Ty::Owner(_, b, _) => b.is_some(),
            Ty::Named(n, h, args) => {
                h.is_some()
                    || args.iter().any(|a| self.decl_field_region(a, seen))
                    || self.decl_names_region(n, seen)
            }
            Ty::Array(_, t) => self.decl_field_region(t, seen),
            _ => false,
        }
    }

    /// The `Header` of written types `tys`, `Always` where `always`.
    pub(super) fn classify<'x>(
        &self,
        always: bool,
        tys: impl IntoIterator<Item = &'x Ty>,
    ) -> Header {
        if always {
            return Header::Always;
        }
        let mut depends = false;
        for t in tys {
            if self.names_region(t) {
                return Header::Always;
            }
            depends |= names_param(t);
        }
        match depends {
            true => Header::Depends,
            false => Header::Never,
        }
    }
}

/// The type argument `env` binds to a type parameter.
pub(super) fn env_targ<'e>(env: &'e Env<'_>) -> impl Fn(&str) -> Option<&'e Ty> {
    let ts = type_args(env);
    move |n| ts?.iter().find(|(x, _)| *x == n).map(|(_, t)| t)
}

/// The argument among `args` that declaration parameters `tparams` give a type parameter.
fn targ_of<'t>(tparams: &[TypeParam], args: &'t [Ty]) -> impl Fn(&str) -> Option<&'t Ty> {
    move |n| {
        let k = TypeParam::types(tparams).position(|tp| tp.name == n)?;
        args.get(k)
    }
}

/// What a declaration's written header asks of `region-identity` whatever its type arguments.
#[derive(Clone, Copy)]
pub(super) enum Header {
    /// No type names a region or a type parameter a walk reads, and nothing fixes a slot:
    /// nothing to check, no scope.
    Never,
    /// A region binder, a capability whose effect carries a region, or a type naming a region.
    Always,
    /// Only a type parameter, as its argument names a region or not (`names_region_in`).
    Depends,
}

/// Whether `t` names a type parameter where a walk reads one (`names_region_in`).
fn names_param(t: &Ty) -> bool {
    match t {
        Ty::Param(_) => true,
        Ty::Named(_, _, args) => args.iter().any(names_param),
        Ty::Array(_, t) => names_param(t),
        _ => false,
    }
}
