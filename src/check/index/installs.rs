//! Which `canon` declarations each item enters (`ConstGraph::edges`): those its code's
//! installations and the bounds it instantiates resolve to (R-Canon clause 5), read from the
//! declarations alone. An installation at a type parameter or a field binder resolves through a
//! bound, so it is the item instantiating that bound that enters what serves it. One this
//! cannot follow enters every declaration of its trait, so what a run installs is entered.

use super::canon::{CANON_LIMIT, ty_size_upto};
use super::*;

/// Type arguments as a type writes them, or as code does.
#[derive(Clone, Copy)]
pub(super) enum Args<'p> {
    Ty(&'p [Ty]),
    Code(&'p [(Ty, Span)]),
}

impl<'p> Args<'p> {
    fn iter(self) -> impl ExactSizeIterator<Item = &'p Ty> {
        let (tys, code) = match self {
            Args::Ty(ts) => (ts, &[][..]),
            Args::Code(ts) => (&[][..], ts),
        };
        let n = tys.len() + code.len();
        (0..n).map(move |i| match self {
            Args::Ty(_) => &tys[i],
            Args::Code(_) => &code[i].0,
        })
    }
}

/// What an item's declaration and bodies ask of the `canon` table.
#[derive(Default)]
pub(super) struct Installs<'p> {
    /// Each declaration it names, at the type arguments it writes.
    pub(super) insts: Vec<(&'p str, Args<'p>)>,
    /// Each `with h = canon E<τ̄>`: `E` and its `Self` argument.
    pub(super) canons: Vec<(&'p str, Option<&'p Ty>)>,
}

/// The type parameters `item` declares.
fn tparams(item: ItemRef<'_>) -> &[TypeParam] {
    match item {
        ItemRef::Effect(e) => &e.tparams,
        ItemRef::Struct(s) => &s.tparams,
        ItemRef::Enum(e) => &e.tparams,
        ItemRef::Fn(f) => &f.tparams,
        ItemRef::Handler(h) => &h.tparams,
        ItemRef::Canon(c) => &c.tparams,
        ItemRef::Limit(_) | ItemRef::Extern(_) | ItemRef::Const(_) => &[],
    }
}

/// Stands for a type the walk does not know: no program names a parameter so.
const UNKNOWN: &str = "?";

fn unknown() -> Ty {
    Ty::Param(UNKNOWN.to_string())
}

/// The requirements of one item, resolved in turn.
struct Walk<'a, 'p> {
    canons: &'a CanonTable<'p>,
    /// The declaration a name names.
    decl: &'a dyn Fn(&str) -> Option<ItemRef<'p>>,
    work: Vec<(&'p str, Ty)>,
    seen: HashSet<(&'p str, Ty)>,
    /// What is left to spend, as a resolution's (R-Canon clause 13).
    left: usize,
    out: Vec<&'p CanonDecl>,
}

/// The `canon` declarations `item`, asking `asks`, enters.
pub(super) fn installed<'p>(
    canons: &CanonTable<'p>,
    decl: &dyn Fn(&str) -> Option<ItemRef<'p>>,
    item: ItemRef<'p>,
    asks: &Installs<'p>,
) -> Vec<&'p CanonDecl> {
    let mut w = Walk {
        canons,
        decl,
        work: Vec::new(),
        seen: HashSet::new(),
        left: CANON_LIMIT,
        out: Vec::new(),
    };
    for &(e, this) in &asks.canons {
        w.work.push((e, this.cloned().unwrap_or_else(unknown)));
    }
    for &(n, args) in &asks.insts {
        let Some(d) = decl(n) else { continue };
        w.instantiate(tparams(d), args.iter());
    }
    if let ItemRef::Canon(c) = item {
        w.open(c, c.targs.iter().map(|(t, _)| t.clone()).collect());
    }
    while let Some((e, t)) = w.work.pop() {
        w.resolve(e, t);
    }
    w.out
}

impl<'p> Walk<'_, 'p> {
    /// Every declaration of `effect`.
    fn every(&mut self, effect: &str) {
        let all = self.canons.get(effect).into_iter().flatten();
        self.out.extend(all);
    }

    /// What the bounds of `tps` require at `args`; at arguments not written in full, unknown.
    fn instantiate<'t>(
        &mut self,
        tps: &'p [TypeParam],
        args: impl ExactSizeIterator<Item = &'t Ty>,
    ) {
        let bounded = |tp: &TypeParam| !tp.bound.canon.is_empty() || tp.bound.reflect.is_some();
        if !tps.iter().any(bounded) {
            return;
        }
        let whole = args.len() == TypeParam::types(tps).count();
        let mut args = args.filter(|_| whole);
        for tp in TypeParam::types(tps) {
            let t = args.next();
            if bounded(tp) {
                self.bound(tp, t.cloned().unwrap_or_else(unknown));
            }
        }
    }

    /// What `tp`'s bounds require at `t` (R-Canon clause 5, R-Reflect clause 3).
    fn bound(&mut self, tp: &'p TypeParam, t: Ty) {
        for c in &tp.bound.canon {
            self.work.push((&c.effect, t.clone()));
        }
        for (e, _) in tp.bound.reflect.iter().flat_map(|r| &r.traits) {
            self.reflect(e, &t);
        }
    }

    /// `effect` at each field type of `t`; at a type parameter, at the parameter, whose bound
    /// has it of its fields.
    fn reflect(&mut self, effect: &'p str, t: &Ty) {
        let Ty::Named(n, _, args) = t else {
            if let Ty::Param(_) = t {
                self.work.push((effect, t.clone()));
            }
            return;
        };
        let (tps, fields): (_, Vec<&Ty>) = match (self.decl)(n) {
            Some(ItemRef::Struct(s)) => (&s.tparams, s.fields.iter().map(|f| &f.ty).collect()),
            Some(ItemRef::Enum(e)) => {
                let payloads = e.variants.iter().flat_map(|v| &v.fields);
                (&e.tparams, payloads.map(|(t, _)| t).collect())
            }
            _ => return,
        };
        let inst = Instance::new(tps, args);
        for f in fields {
            self.work.push((effect, inst.field(f).into_owned()));
        }
    }

    /// What declaration `c`'s handler installs in turn at type arguments `targs`: its trait
    /// capabilities at its type parameters and its bounds.
    fn open(&mut self, c: &'p CanonDecl, targs: Vec<Ty>) {
        let Some(ItemRef::Handler(h)) = (self.decl)(&c.handler) else {
            return;
        };
        let sub = subst_for(&h.tparams, &targs);
        for cap in &h.caps {
            if let Some((Ty::Param(p), _)) = cap.effect_args.first()
                && let Some((_, t)) = sub.iter().find(|(n, _)| n == p)
            {
                self.work.push((&cap.effect, t.clone()));
            }
        }
        self.instantiate(&h.tparams, targs.iter());
    }

    /// Enters what serves `effect` at `t`: at a type parameter or field binder, nothing, as
    /// whoever instantiates its bound requires it there (one without the bound is R-Canon).
    fn resolve(&mut self, effect: &'p str, t: Ty) {
        let at = (effect, t);
        if self.seen.contains(&at) {
            return;
        }
        let t = &at.1;
        if let Ty::Param(p) = t {
            if p == UNKNOWN {
                self.every(effect);
            }
            return;
        }
        let table = self.canons.clone();
        for &c in table.get(effect).into_iter().flatten() {
            let Some((pat, _)) = c.effect_args.first() else {
                continue;
            };
            let mut sub = Vec::new();
            if !match_pattern(pat, t, &c.tparams, &mut sub) {
                continue;
            }
            match ty_size_upto(t, self.left) {
                Some(n) => self.left -= n,
                None => {
                    // Past the limit the program is refused where it resolves this.
                    self.work.clear();
                    table.keys().for_each(|e| self.every(e));
                    return;
                }
            }
            for tp in TypeParam::types(&c.tparams) {
                let t = match sub.iter().find(|(n, _)| *n == tp.name) {
                    Some((_, t)) => t.clone(),
                    None => {
                        sub.push((tp.name.clone(), unknown()));
                        unknown()
                    }
                };
                self.bound(tp, t);
            }
            self.out.push(c);
            self.open(c, c.targs.iter().map(|(t, _)| t.subst_ty(&sub)).collect());
        }
        self.seen.insert(at);
    }
}
