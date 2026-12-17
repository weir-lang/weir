//! Passes over a parsed program: `fill_homes` (R-Home) and `fill_values` (const values).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::*;

/// What normalising a written type needs: the homed structs and enums, and the effects that
/// carry a region.
#[derive(Clone)]
pub struct Homes {
    homed: HashSet<String>,
    /// The structs one of whose fields holds their home's owner (R-Home clause 15).
    owned: HashSet<String>,
    /// The effects whose capabilities serve a region (R-Home clause 5): `Alloc` and `Free`,
    /// and those whose op signatures, filled, name `_`, which their instance fixes.
    served: HashSet<String>,
}

impl Homes {
    /// The structs and enums with home-relative fields or payloads, transitively.
    pub fn new<'a>(
        structs: impl Iterator<Item = &'a StructDecl> + Clone,
        enums: impl Iterator<Item = &'a EnumDecl> + Clone,
        effects: impl Iterator<Item = &'a EffectDecl> + Clone,
    ) -> Homes {
        let mut cx = Homes {
            homed: HashSet::new(),
            owned: HashSet::new(),
            served: (effects.clone())
                .filter(|e| RootEffect::from_name(&e.name).is_some_and(RootEffect::serves_region))
                .map(|e| e.name.clone())
                .collect(),
        };
        // Each set below is the least fixpoint of a monotone test, reached by a worklist: an
        // item is tested once, then again only when a name its types mention joins the set
        // (`grow`), so a chain of N items costs N tests, not N rounds of N.
        let defaults = EffectDefaults::new(effects.clone());
        // An effect whose op signature holds a `fn` type with a capability of a served effect
        // names `_` once that capability's region is filled, so it is served too.
        let effects: Vec<&EffectDecl> = effects.collect();
        let deps = |&e: &&'a EffectDecl, out: &mut Vec<&'a str>| {
            for o in &e.ops {
                for t in o.params.iter().map(|p| &p.ty).chain([&o.ret]) {
                    defaults.names(t, out);
                }
            }
        };
        grow(&effects, deps, |&e| {
            if cx.served.contains(&e.name) {
                return None;
            }
            let tps: Vec<String> = (TypeParam::types(&e.tparams))
                .map(|tp| tp.name.clone())
                .collect();
            let mut regions = Vec::new();
            for o in &e.ops {
                for t in o.params.iter().map(|p| &p.ty).chain([&o.ret]) {
                    let mut t = t.clone();
                    cx.fill(&mut t, &tps, AMBIENT);
                    t.regions(&mut regions);
                }
            }
            (regions.iter().any(|r| r == AMBIENT) && cx.served.insert(e.name.clone()))
                .then_some(e.name.as_str())
        });
        let mut regions = Vec::new();
        // A declaration's own type parameters shadow items of the same name: `T` in
        // `enum Option<T>` is the parameter, never a user `struct T`.
        let mut mentions_home = |t: &Ty, tps: &[String], cx: &Homes| {
            let mut t = t.clone();
            cx.fill(&mut t, tps, HOME);
            regions.clear();
            t.regions(&mut regions);
            regions.iter().any(|r| r == HOME)
        };
        let names = |tps: &[TypeParam]| -> Vec<String> {
            TypeParam::types(tps).map(|tp| tp.name.clone()).collect()
        };
        // Homing only adds homes, so an item found homed stays so.
        let items: Vec<Holder<'a>> = (structs.clone().map(Holder::Struct))
            .chain(enums.map(Holder::Enum))
            .collect();
        let deps = |&h: &Holder<'a>, out: &mut Vec<&'a str>| match h {
            Holder::Struct(s) => s.fields.iter().for_each(|f| defaults.names(&f.ty, out)),
            Holder::Enum(e) => (e.variants.iter().flat_map(|v| &v.fields))
                .for_each(|(t, _)| defaults.names(t, out)),
        };
        grow(&items, deps, |&h| match h {
            Holder::Struct(s) => {
                if cx.homed.contains(&s.name) {
                    return None;
                }
                let tps = names(&s.tparams);
                (s.fields.iter().any(|f| mentions_home(&f.ty, &tps, &cx))
                    && cx.homed.insert(s.name.clone()))
                .then_some(s.name.as_str())
            }
            Holder::Enum(e) => {
                if cx.homed.contains(&e.name) {
                    return None;
                }
                let tps = names(&e.tparams);
                let mut payloads = e.variants.iter().flat_map(|v| &v.fields);
                (payloads.any(|(t, _)| mentions_home(t, &tps, &cx))
                    && cx.homed.insert(e.name.clone()))
                .then_some(e.name.as_str())
            }
        });
        // A homed struct with a region owner field, or a field of such a struct in the same
        // home, is owned: that owner owns its home (R-Home clause 15).
        let structs: Vec<&StructDecl> = structs.collect();
        let deps = |&s: &&'a StructDecl, out: &mut Vec<&'a str>| {
            s.fields.iter().for_each(|f| defaults.names(&f.ty, out));
        };
        grow(&structs, deps, |&s| {
            (cx.homed.contains(&s.name)
                && !cx.owned.contains(&s.name)
                && (s.fields.iter()).any(|f| owner_field(&f.ty, |n| cx.owned.contains(n)))
                && cx.owned.insert(s.name.clone()))
            .then_some(s.name.as_str())
        });
        cx
    }

    pub fn contains(&self, name: &str) -> bool {
        self.homed.contains(name)
    }

    /// Whether struct `name` is owned: a field holds its home's owner (`owner_field`).
    pub fn owned(&self, name: &str) -> bool {
        self.owned.contains(name)
    }
}

/// Whether a homed struct's field of type `t` holds its home's owner (R-Home clause 15): a
/// region owner, or an `owned` struct in the same home.
pub fn owner_field(t: &Ty, owned: impl Fn(&str) -> bool) -> bool {
    match t {
        Ty::Owner(..) => true,
        Ty::Named(n, h, _) => h.as_deref().is_none_or(|h| h == HOME) && owned(n),
        _ => false,
    }
}

/// A struct or enum, as the homing fixpoint tests them.
#[derive(Clone, Copy)]
enum Holder<'a> {
    Struct(&'a StructDecl),
    Enum(&'a EnumDecl),
}

/// Grows a set to the least fixpoint of a monotone test over `items`: `test` adds an item to
/// the set when it passes and returns its name when the set grew; each item is tested first in
/// order, and again only when a name `deps` lists for it joins the set.
fn grow<'a, T>(
    items: &[T],
    deps: impl Fn(&T, &mut Vec<&'a str>),
    mut test: impl FnMut(&T) -> Option<&'a str>,
) {
    let mut dependents: HashMap<&'a str, Vec<usize>> = HashMap::new();
    let mut names = Vec::new();
    for (i, item) in items.iter().enumerate() {
        deps(item, &mut names);
        for n in names.drain(..) {
            dependents.entry(n).or_default().push(i);
        }
    }
    let mut queued = vec![true; items.len()];
    let mut work: Vec<usize> = (0..items.len()).rev().collect();
    while let Some(i) = work.pop() {
        queued[i] = false;
        let Some(grew) = test(&items[i]) else {
            continue;
        };
        for &j in dependents.get(grew).into_iter().flatten() {
            if !queued[j] {
                queued[j] = true;
                work.push(j);
            }
        }
    }
}

/// Each effect's type parameter defaults, by effect name: a capability's effect brings them
/// into the type that names it (`Homes::fill`).
struct EffectDefaults<'a>(HashMap<&'a str, Vec<&'a Ty>>);

impl<'a> EffectDefaults<'a> {
    fn new(effects: impl Iterator<Item = &'a EffectDecl>) -> EffectDefaults<'a> {
        let mut by_name: HashMap<&'a str, Vec<&'a Ty>> = HashMap::new();
        for e in effects {
            let defaults = e
                .tparams
                .iter()
                .filter_map(|tp| Some(&tp.default.as_ref()?.0));
            by_name.entry(&e.name).or_default().extend(defaults);
        }
        EffectDefaults(by_name)
    }

    /// Every name `t` mentions, at any depth, that a test over it may read: a struct's or
    /// enum's, a capability's effect, and those of that effect's defaults.
    fn names(&self, t: &'a Ty, out: &mut Vec<&'a str>) {
        let mut seen = HashSet::new();
        self.walk(t, out, &mut seen);
    }

    fn walk(&self, t: &'a Ty, out: &mut Vec<&'a str>, seen: &mut HashSet<&'a str>) {
        let effect = |e: &'a str, out: &mut Vec<&'a str>, seen: &mut HashSet<&'a str>| {
            out.push(e);
            if seen.insert(e) {
                for d in self.0.get(e).into_iter().flatten() {
                    self.walk(d, out, seen);
                }
            }
        };
        match t {
            Ty::Named(n, ..) => out.push(n),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                f.caps.iter().for_each(|c| effect(&c.effect, out, seen));
            }
            _ => {}
        }
        t.children().for_each(|c| self.walk(c, out, seen));
    }
}

/// The type parameter names a written type is filled under: a list, scanned, or the walk's set
/// (`walk_items`), whose items may each have many.
pub trait TpNames {
    fn has(&self, n: &str) -> bool;
}

impl TpNames for [String] {
    fn has(&self, n: &str) -> bool {
        self.iter().any(|tp| tp == n)
    }
}

impl TpNames for Vec<String> {
    fn has(&self, n: &str) -> bool {
        self[..].has(n)
    }
}

impl TpNames for HashSet<String> {
    fn has(&self, n: &str) -> bool {
        self.contains(n)
    }
}

impl Homes {
    /// Gives `t`'s homed structs their homes (unwritten ones `dflt`) and turns the names in
    /// `tps` into parameters.
    pub fn fill(&self, t: &mut Ty, tps: &(impl TpNames + ?Sized), dflt: &str) {
        match t {
            Ty::Named(n, None, args) if args.is_empty() && tps.has(n) => {
                *t = Ty::Param(n.to_string());
            }
            Ty::Named(n, h, args) => {
                if h.is_none() && self.homed.contains(n.as_str()) {
                    *h = Some(dflt.into());
                }
                args.iter_mut().for_each(|a| self.fill(a, tps, dflt));
            }
            Ty::Boxed(r, t) | Ty::RRef(r, t) | Ty::Ptr(r, t) | Ty::Gen(r, t) | Ty::Rc(_, r, t) => {
                self.fill(t, tps, r)
            }
            // A `Mutex` payload holding its home's owner is homed in the mutex's own region,
            // which `with_lock`'s callback binds (R-Home clause 15).
            Ty::Mutex(t) if matches!(&**t, Ty::Named(n, None, _) if self.owned.contains(n.as_str())) => {
                self.fill(t, tps, HOME)
            }
            Ty::Borrow(_, t, _)
            | Ty::Atomic(t)
            | Ty::Mutex(t)
            | Ty::Cont(t, _)
            | Ty::Queue(t, _)
            | Ty::Slots(t, _)
            | Ty::Slice(t)
            | Ty::Array(_, t) => self.fill(t, tps, dflt),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                let FnTy {
                    caps,
                    params: ps,
                    ret: r,
                    ..
                } = &mut **f;
                self.fill_caps(caps, tps);
                ps.iter_mut().for_each(|p| self.fill(p, tps, AMBIENT));
                self.fill(r, tps, AMBIENT);
            }
            // What a tracked owner lists lives in its own region.
            Ty::Owner(_, _, ts) => ts.iter_mut().for_each(|t| self.fill(t, tps, HOME)),
            scalar_ty!() | Ty::Mem(_) | Ty::Param(_) => {}
        }
    }

    /// A `fn` or `dyn` type's capabilities, or a closure literal's: their effect arguments, and
    /// the unwritten region of one whose effect carries a region, which is the `_` of the code
    /// that wrote it (R-Home clause 5), so every instantiation renames it.
    fn fill_caps(&self, caps: &mut [CapParam], tps: &(impl TpNames + ?Sized)) {
        for c in caps {
            (c.effect_args.iter_mut()).for_each(|(a, _)| self.fill(a, tps, AMBIENT));
            if c.region.is_none() && self.served.contains(&c.effect) {
                c.region = Some(AMBIENT.to_string());
            }
        }
    }
}

/// Gives every struct type with home-relative fields an explicit home (R-Home): a field's
/// unwritten home is the holder's `home`, a value inside `Box[r]`/`Ref[r]` lives in `r`, and any
/// other unwritten home is the ambient region `_` (design §4.5 rule 2). Structs without
/// home-relative fields keep `None`, so `Named(_, Some(_))` exactly marks homed structs. Then
/// brands the owners whose region a binder names (`brand_owners`).
pub fn fill_homes(prog: &mut Program) {
    let homes = Homes::new(prog.structs.iter(), prog.enums.iter(), prog.effects.iter());
    walk_items(prog, |_| true, &mut HomeSites(&homes));
    brand_owners(prog, &homes);
    super::derive_canon_bounds(prog);
}

/// Checks whether a `let`'s inferred type requires a type annotation in Core W (surface.md §8):
/// "a `let` whose type is (or holds) a homed type whose home is not `_` is annotated with its
/// inferred type, because Core W fills an unwritten home with `_`".
/// Note: inside `Box[r] T`, `Ref[r] T`, `Ptr[r] T`, `Gen[r] T` and `Rc[r] T`, Core W
/// fills an unwritten home of `T` with `r` (`syntax::fill_homes`), so `T` only needs annotation if
/// its home is not `r`.
/// Also note: Core W rejects `let` annotations of `Fn` types (W-FnValue / closures are unnameable in let).
pub(crate) fn needs_homed_let_annotation(ty: &Ty) -> bool {
    if matches!(ty, Ty::Fn(..)) {
        return false;
    }
    has_non_default_home(ty, AMBIENT)
}

/// Mirrors `syntax::fill_homes`: whether a home in `ty` differs from the one Core W would fill in.
fn has_non_default_home(ty: &Ty, default_home: &str) -> bool {
    match ty {
        Ty::Named(_, h, args) => {
            h.as_deref().is_some_and(|r| r != default_home)
                || args.iter().any(|a| has_non_default_home(a, default_home))
        }
        Ty::Boxed(r, inner)
        | Ty::RRef(r, inner)
        | Ty::Ptr(r, inner)
        | Ty::Gen(r, inner)
        | Ty::Rc(_, r, inner) => has_non_default_home(inner, r),
        Ty::Borrow(_, inner, _)
        | Ty::Slice(inner)
        | Ty::Atomic(inner)
        | Ty::Mutex(inner)
        | Ty::Array(_, inner)
        | Ty::Cont(inner, _)
        | Ty::Queue(inner, _)
        | Ty::Slots(inner, _) => has_non_default_home(inner, default_home),
        Ty::Owner(_, _, ts) => ts.iter().any(|t| has_non_default_home(t, HOME)),
        Ty::Dyn(_, _, _, f) => {
            (f.caps.iter().flat_map(|c| &c.effect_args))
                .any(|(a, _)| has_non_default_home(a, AMBIENT))
                || f.params.iter().any(|p| has_non_default_home(p, AMBIENT))
                || has_non_default_home(&f.ret, AMBIENT)
        }
        Ty::Fn(f) => {
            (f.caps.iter().flat_map(|c| &c.effect_args))
                .any(|(a, _)| has_non_default_home(a, AMBIENT))
                || f.params.iter().any(|p| has_non_default_home(p, AMBIENT))
                || has_non_default_home(&f.ret, AMBIENT)
        }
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
        | Ty::Param(_)
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..) => false,
    }
}

/// R-Owner: an owner field takes the region it owns as its brand: a homed struct's, `home`
/// (R-Home clause 15), and a handler's, the instance's `_`, unless the handler is an allocator,
/// whose owner field owns no region of the instance's types. A parameter that is or borrows an
/// owner is a binder of its signature, branded where it is checked and called. Elsewhere (a
/// result, a `let` annotation, a type argument, an enum payload, an unhomed field) an owner
/// names no binder and stays unbranded.
fn brand_owners(prog: &mut Program, homes: &Homes) {
    let brand = |f: &mut Param, r: &str| {
        if let Ty::Owner(_, b @ None, _) = &mut f.ty {
            *b = Some(r.to_string());
        }
    };
    for s in prog.structs.iter_mut().filter(|s| homes.contains(&s.name)) {
        s.fields.iter_mut().for_each(|f| brand(f, HOME));
    }
    let allocator = |e: &str| {
        [RootEffect::Alloc, RootEffect::Free]
            .map(RootEffect::name)
            .contains(&e)
    };
    for h in prog.handlers.iter_mut().filter(|h| !allocator(&h.effect)) {
        h.fields.iter_mut().for_each(|f| brand(f, AMBIENT));
    }
}

struct HomeSites<'a>(&'a Homes);

impl Sites for HomeSites<'_> {
    fn ty(&mut self, t: &mut Ty, tps: &Tps, dflt: &str) {
        self.0.fill(t, tps, dflt);
    }
    fn closure_caps(&mut self, cs: &mut [CapParam], tps: &Tps) {
        self.0.fill_caps(cs, tps);
    }
}

/// Writes the evaluations in `values` into `prog`, the only place values enter a parse: each
/// `const`'s `eval`, each use's value (`ExprKind::Const`), each type length naming a `const`,
/// and each fact term's `const`. A `const` the table lacks is `Pending`, so filling with
/// another table overwrites every value an earlier one wrote. Only the items `const_refs` lists
/// name a `const`.
pub fn fill_values(prog: &mut Program, values: &ConstTable) {
    let items: HashSet<ItemId> = (prog.const_refs.iter().map(|r| r.item))
        .chain(prog.consts.iter().map(|c| c.span.item))
        .collect();
    if items.is_empty() {
        return;
    }
    let mine = |s: &Span| items.contains(&s.item);
    for c in prog.consts.iter_mut().filter(|c| mine(&c.span)) {
        c.eval = values.get(&c.name).cloned().unwrap_or(ConstEval::Pending);
    }
    walk_items(prog, mine, &mut Values { values });
    super::derive_canon_bounds(prog);
}

/// `fill_values`'s visit of each site.
struct Values<'a> {
    values: &'a ConstTable,
}

impl Values<'_> {
    fn value(&self, c: &str) -> Option<&Arc<ConstValue>> {
        self.values.get(c).and_then(ConstEval::value)
    }

    fn term(&self, t: &mut FactTerm) {
        for c in &mut t.consts {
            c.value = self.value(&c.name).and_then(|x| x.as_int());
        }
    }

    fn fill(&self, t: &mut Ty) {
        match t {
            Ty::Simd(Len::Const(c, n), _)
            | Ty::Mask(Len::Const(c, n), _)
            | Ty::Array(Len::Const(c, n), _) => *n = self.value(c).and_then(|v| v.as_len()),
            Ty::Borrow(_, _, origs) => {
                for (lo, hi) in origs.iter_mut().flatten().filter_map(|o| o.range.as_mut()) {
                    self.term(lo);
                    self.term(hi);
                }
            }
            _ => {}
        }
        t.children_mut().for_each(|a| self.fill(a));
    }
}

impl Sites for Values<'_> {
    fn ty(&mut self, t: &mut Ty, _: &Tps, _: &str) {
        self.fill(t);
    }

    fn expr(&mut self, e: &mut ExprKind) {
        if let ExprKind::Const(c, v) = e {
            *v = self.value(c).cloned();
        }
    }

    fn requires(&mut self, rs: &mut [Require]) {
        for r in rs {
            self.term(&mut r.lhs);
            self.term(&mut r.rhs);
        }
    }
}

/// What a pass over every written type and expression of a program visits.
/// The type parameter names in scope at a site `walk_items` visits.
type Tps = HashSet<String>;

trait Sites {
    /// A written type in an item with type parameters `tps`, where an unwritten home is `dflt`.
    fn ty(&mut self, t: &mut Ty, tps: &Tps, dflt: &str);
    /// An expression, before its parts.
    fn expr(&mut self, _: &mut ExprKind) {}
    /// A closure or `dyn` literal's capability list.
    fn closure_caps(&mut self, cs: &mut [CapParam], tps: &Tps)
    where
        Self: Sized,
    {
        caps(cs, self, tps);
    }
    /// A `requires` or `invariant` list.
    fn requires(&mut self, _: &mut [Require]) {}
}

/// Visits the written types, expressions and fact lists of the items whose span `keep` accepts.
fn walk_items(prog: &mut Program, keep: impl Fn(&Span) -> bool, v: &mut impl Sites) {
    // The defaults first, each under the item's (non-region) type parameters.
    fn tparams(tps: &mut [TypeParam], v: &mut impl Sites) -> Tps {
        let names: Tps = (TypeParam::types(tps)).map(|tp| tp.name.clone()).collect();
        for (t, _) in tps.iter_mut().filter_map(|tp| tp.default.as_mut()) {
            v.ty(t, &names, AMBIENT);
        }
        for c in tps.iter_mut().flat_map(|tp| &mut tp.bound.canon) {
            targs(&mut c.args, v, &names);
        }
        names
    }
    for c in prog.consts.iter_mut().filter(|c| keep(&c.span)) {
        v.ty(&mut c.ty, &Tps::new(), AMBIENT);
        walk_block(&mut c.body, v, &Tps::new());
    }
    for e in prog.effects.iter_mut().filter(|e| keep(&e.span)) {
        let tps = tparams(&mut e.tparams, v);
        for o in &mut e.ops {
            params(&mut o.params, v, &tps, AMBIENT);
            v.ty(&mut o.ret, &tps, AMBIENT);
            for e in &mut o.ensures {
                v.requires(std::slice::from_mut(&mut e.fact));
            }
        }
    }
    for s in prog.structs.iter_mut().filter(|s| keep(&s.span)) {
        let tps = tparams(&mut s.tparams, v);
        params(&mut s.fields, v, &tps, HOME);
        v.requires(&mut s.invariant);
        if let Some(d) = &mut s.drop {
            caps(&mut d.caps, v, &tps);
            walk_block(&mut d.body, v, &tps);
        }
    }
    for e in prog.enums.iter_mut().filter(|e| keep(&e.span)) {
        let tps = tparams(&mut e.tparams, v);
        for (t, _) in e.variants.iter_mut().flat_map(|var| &mut var.fields) {
            v.ty(t, &tps, HOME);
        }
    }
    for f in prog.fns.iter_mut().filter(|f| keep(&f.span)) {
        let tps = tparams(&mut f.tparams, v);
        caps(&mut f.caps, v, &tps);
        params(&mut f.params, v, &tps, AMBIENT);
        v.ty(&mut f.ret, &tps, AMBIENT);
        v.requires(&mut f.requires);
        for e in &mut f.ensures {
            v.requires(std::slice::from_mut(&mut e.fact));
        }
        walk_block(&mut f.body, v, &tps);
    }
    for x in prog.externs.iter_mut().filter(|x| keep(&x.span)) {
        params(&mut x.params, v, &Tps::new(), AMBIENT);
        v.ty(&mut x.ret, &Tps::new(), AMBIENT);
        if let Some(b) = &mut x.body {
            walk_block(b, v, &Tps::new());
        }
    }
    for h in prog.handlers.iter_mut().filter(|h| keep(&h.span)) {
        let tps = tparams(&mut h.tparams, v);
        caps(&mut h.caps, v, &tps);
        targs(&mut h.effect_args, v, &tps);
        params(&mut h.fields, v, &tps, AMBIENT);
        for c in &mut h.clauses {
            params(&mut c.params, v, &tps, AMBIENT);
            walk_block(&mut c.body, v, &tps);
        }
        if let Some(b) = &mut h.finally {
            walk_block(b, v, &tps);
        }
    }
    for c in prog.canons.iter_mut().filter(|c| keep(&c.span)) {
        let tps = tparams(&mut c.tparams, v);
        targs(&mut c.effect_args, v, &tps);
        targs(&mut c.targs, v, &tps);
    }
}

fn params(ps: &mut [Param], v: &mut impl Sites, tps: &Tps, dflt: &str) {
    ps.iter_mut().for_each(|p| v.ty(&mut p.ty, tps, dflt));
}

fn targs(ts: &mut [(Ty, Span)], v: &mut impl Sites, tps: &Tps) {
    ts.iter_mut().for_each(|(t, _)| v.ty(t, tps, AMBIENT));
}

fn caps(cs: &mut [CapParam], v: &mut impl Sites, tps: &Tps) {
    cs.iter_mut()
        .for_each(|c| targs(&mut c.effect_args, v, tps));
}

fn walk_block(b: &mut Block, v: &mut impl Sites, tps: &Tps) {
    for s in &mut b.stmts {
        match s {
            Stmt::Let { ty, init, .. } => {
                if let Some(t) = ty {
                    v.ty(t, tps, AMBIENT);
                }
                walk_expr(init, v, tps);
            }
            Stmt::Expr(e) => walk_expr(e, v, tps),
        }
    }
    if let Some(t) = &mut b.tail {
        walk_expr(t, v, tps);
    }
}

fn walk_expr(e: &mut Expr, v: &mut impl Sites, tps: &Tps) {
    v.expr(&mut e.kind);
    match &mut e.kind {
        ExprKind::Reflect(ReflectQuery::TypeName(t, _)) | ExprKind::Hole(_, Some((t, _))) => {
            v.ty(t, tps, AMBIENT)
        }
        ExprKind::StructLit(_, ts, _)
        | ExprKind::New { targs: ts, .. }
        | ExprKind::Call { targs: ts, .. }
        | ExprKind::With { targs: ts, .. }
        | ExprKind::WithCanon { targs: ts, .. } => targs(ts, v, tps),
        ExprKind::Closure {
            caps: cs,
            params: ps,
            ret,
            ..
        } => {
            v.closure_caps(cs, tps);
            params(ps, v, tps, AMBIENT);
            v.ty(ret, tps, AMBIENT);
        }
        ExprKind::FieldLoop {
            var: x,
            domain,
            body,
            ..
        }
        | ExprKind::ReflectLit {
            domain,
            clause:
                Some(FieldClause {
                    field: x,
                    value: body,
                    ..
                }),
        } => {
            if let LoopDomain::Fields(t, _) | LoopDomain::Variants(t, _) = domain {
                v.ty(t, tps, AMBIENT);
            }
            // A field binder also names the field's type in its body; a variant binder none.
            if !matches!(domain, LoopDomain::Variants(..)) {
                let inner: Tps = tps.iter().cloned().chain([x.clone()]).collect();
                return walk_block(body, v, &inner);
            }
        }
        _ => {}
    }
    ChildMut::Expr(e).children(|c| match c {
        ChildMut::Expr(x) => walk_expr(x, v, tps),
        ChildMut::Block(b) => walk_block(b, v, tps),
    });
}
