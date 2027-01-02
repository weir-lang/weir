//! `canon` resolution (R-Canon, R-Reflect): which declaration and handler serve `canon E<τ̄>` at
//! a type, the regions an installation binds, and a type's reflected variants and fields; shared
//! by the checker, the interpreter and native lowering so the three agree on what a `canon`
//! installation and a field loop mean.

use super::*;

/// What `canon E<τ̄>` names at concrete `τ̄`: the declaration and its handler at its arguments.
#[derive(Clone, Debug)]
pub struct Resolved<'p> {
    pub decl: &'p CanonDecl,
    pub handler: &'p HandlerDecl,
    /// The handler's type arguments, the declaration's `ā` with `σ̄` bound by the match.
    pub targs: Vec<Ty>,
}

/// How a canonical handler's capability parameter is supplied where it is installed
/// (R-Canon clause 2).
#[derive(Clone, Debug, PartialEq)]
pub enum CanonCap {
    /// A trait effect at one of the handler's type parameters, at its instantiated arguments:
    /// installed by `canon` resolution at those arguments.
    Trait(String, Vec<Ty>),
    /// An effect of the trait's row at its instantiated arguments: the installation's
    /// capability of that instance.
    Row(String, Vec<Ty>),
}

/// One variant of a reflected type; a struct reflects as one variant named as the struct.
#[derive(Clone, Debug, PartialEq)]
pub struct ReflVariant {
    /// The Core W name: the variant a view or a reflected literal names.
    pub name: String,
    /// The name the program wrote (`as N`), which `v.name` yields.
    pub shown: String,
    pub index: usize,
    pub fields: Vec<ReflField>,
}

/// One field of a reflected variant: a struct field by name, a payload field by position,
/// whose name is the one it declares, else its index in decimal.
#[derive(Clone, Debug, PartialEq)]
pub struct ReflField {
    pub name: String,
    pub index: usize,
    /// The field's type at the reflected type's arguments and home.
    pub ty: Ty,
}

/// How much one resolution may spend (R-Canon clause 13): each declaration it matches costs the
/// size of the type matched, in type constructors (`Fuel`). The repository's accepted programs
/// spend at most 591 (decision 10830), and a type nested 126 deep resolves structurally.
pub const CANON_LIMIT: usize = 8192;

/// One resolution's budget (R-Canon clause 13): the requirement a use needs, every requirement
/// it opens in turn and every declaration match they make spend from one `CANON_LIMIT`, so
/// resolution ends however the declarations nest or grow the types they hand on. It keeps what
/// `Index::self_args` found at each `Self`, so a chain of bounds is walked once, and each
/// requirement the checker resolved without meeting one being resolved, so a requirement many
/// others open is resolved and spent for once.
pub struct Fuel {
    left: std::cell::Cell<usize>,
    out: std::cell::Cell<bool>,
    /// Per effect and `Self`, what `self_args` knows.
    memo: RefCell<HashMap<String, HashMap<Ty, Found>>>,
    /// How often a `self_args` requirement was needed again while being found.
    cuts: std::cell::Cell<usize>,
    /// How often the checker's resolution met a requirement it was resolving (`agains`).
    agains: std::cell::Cell<usize>,
    /// By hash, the requirements the checker's resolution resolved whose answer met none.
    resolved: RefCell<HashMap<u64, Vec<Requirement>>>,
    /// The outermost and innermost bounds a spent resolution was following, as `note`d.
    first: RefCell<Option<String>>,
    last: RefCell<Option<String>>,
    /// The region the installation's row capabilities serve, which a region-bound handler's
    /// declaration writes as its own (clause 8).
    served: String,
}

/// A `canon` requirement: an effect at its arguments.
type Requirement = (String, Vec<Ty>);

/// What `Index::self_args` knows of an effect's arguments at one `Self`.
#[derive(Clone)]
enum Found {
    /// It is being found: needed again, it determines nothing.
    Finding,
    Args(Option<Vec<Ty>>),
}

impl Fuel {
    /// A budget for an installation whose row capabilities serve region `served`.
    pub(in crate::check) fn serving(served: &str) -> Fuel {
        Fuel {
            left: std::cell::Cell::new(CANON_LIMIT),
            out: std::cell::Cell::new(false),
            memo: RefCell::new(HashMap::new()),
            cuts: std::cell::Cell::new(0),
            agains: std::cell::Cell::new(0),
            resolved: RefCell::new(HashMap::new()),
            first: RefCell::new(None),
            last: RefCell::new(None),
            served: served.to_string(),
        }
    }

    /// Spends the size of `t`; false, and spent for good, when less is left.
    fn spend(&self, t: &Ty) -> bool {
        let left = self.left.get();
        match ty_size_upto(t, left) {
            Some(n) => {
                self.left.set(left - n);
                true
            }
            None => {
                self.left.set(0);
                self.out.set(true);
                false
            }
        }
    }

    /// Whether the resolution ran past `CANON_LIMIT`.
    pub fn out(&self) -> bool {
        self.out.get()
    }

    /// A spent resolution unwinds through the bound `bound()` names: innermost first, so the
    /// first note is the chain's last bound and the latest its first.
    pub fn note(&self, bound: impl FnOnce() -> String) {
        let b = bound();
        self.last.borrow_mut().get_or_insert_with(|| b.clone());
        *self.first.borrow_mut() = Some(b);
    }

    /// The chain's first and last bounds as `note`d.
    pub fn chain(&self) -> (Option<String>, Option<String>) {
        (self.first.borrow().clone(), self.last.borrow().clone())
    }

    /// How often the checker's resolution has met a requirement it was resolving.
    pub fn agains(&self) -> usize {
        self.agains.get()
    }

    /// The checker's resolution met a requirement it was resolving.
    pub fn again(&self) {
        self.agains.set(self.agains.get() + 1);
    }

    /// Whether `canon effect<args>`, hashed `hash`, was resolved meeting no requirement being
    /// resolved, so that it resolves wherever this resolution needs it.
    pub fn resolved(&self, hash: u64, effect: &str, args: &[Ty]) -> bool {
        (self.resolved.borrow().get(&hash))
            .is_some_and(|v| v.iter().any(|(e, a)| e == effect && a == args))
    }

    /// Keeps that `canon effect<args>`, hashed `hash`, resolved meeting none being resolved.
    pub fn keep_resolved(&self, hash: u64, effect: &str, args: &[Ty]) {
        (self.resolved.borrow_mut().entry(hash).or_default())
            .push((effect.to_string(), args.to_vec()));
    }

    /// `Index::self_args` of `effect` at `this`: what `find` finds, kept unless it needed a
    /// requirement being found or ran out; needed again while it is found, nothing.
    fn self_found(
        &self,
        effect: &str,
        this: &Ty,
        find: impl FnOnce() -> Option<Vec<Ty>>,
    ) -> Option<Vec<Ty>> {
        let known = (self.memo.borrow().get(effect)).and_then(|m| m.get(this).cloned());
        match known {
            Some(Found::Args(found)) => return found,
            Some(Found::Finding) => {
                self.cuts.set(self.cuts.get() + 1);
                return None;
            }
            None => {}
        }
        (self
            .memo
            .borrow_mut()
            .entry(effect.to_string())
            .or_default())
        .insert(this.clone(), Found::Finding);
        let cuts = self.cuts.get();
        let found = find();
        let mut memo = self.memo.borrow_mut();
        let m = memo.get_mut(effect).expect("entered above");
        if self.cuts.get() == cuts && !self.out() {
            m.insert(this.clone(), Found::Args(found.clone()));
        } else {
            m.remove(this);
        }
        found
    }
}

/// The number of type constructors in `t`, if at most `cap`.
pub(super) fn ty_size_upto(t: &Ty, cap: usize) -> Option<usize> {
    let mut n = 1usize;
    for c in t.children() {
        n += ty_size_upto(c, cap.checked_sub(n)?)?;
    }
    (n <= cap).then_some(n)
}

/// A `canon` declaration's bound `c` on `tp`, as a resolution past `CANON_LIMIT` names it: by
/// the declaration's handler, which a surface program's message shows as its `impl`.
pub(in crate::check) fn bound_text(decl: &CanonDecl, tp: &TypeParam, c: &CanonBound) -> String {
    let args: Vec<Ty> = c.args.iter().map(|(t, _)| t.clone()).collect();
    format!(
        "`{}: canon({})` of `{}`",
        tp.name,
        fmt_effect(&c.effect, &args),
        decl.handler
    )
}

/// A canonical handler `h`'s trait capability `c`, as a resolution past `CANON_LIMIT` names it.
pub(in crate::check) fn cap_text(h: &HandlerDecl, c: &CapParam) -> String {
    let args: Vec<Ty> = c.effect_args.iter().map(|(t, _)| t.clone()).collect();
    format!(
        "capability `{}: {}` of handler `{}`",
        c.name,
        fmt_effect(&c.effect, &args),
        h.name
    )
}

/// A canonical handler `h`'s parameter `tp`'s bound `c`, as a resolution past `CANON_LIMIT`
/// names it: by the handler, where `bound_text` names a declaration's parameter by the handler
/// that a surface program shows as its `impl`.
pub(in crate::check) fn handler_bound_text(
    h: &HandlerDecl,
    tp: &TypeParam,
    c: &CanonBound,
) -> String {
    let args: Vec<Ty> = c.args.iter().map(|(t, _)| t.clone()).collect();
    format!(
        "`{}: canon({})` of handler `{}`",
        tp.name,
        fmt_effect(&c.effect, &args),
        h.name
    )
}

/// The capability of trait `effect` at its first type parameters that function `f` takes, by its
/// index: one of a trait with a row is taken by a `canon` bound instead.
pub(in crate::check) fn trait_cap(f: &FnDecl, effect: &str) -> Option<usize> {
    let this = TypeParam::types(&f.tparams).next()?;
    (f.caps.iter()).position(|c| {
        c.effect == effect
            && matches!(c.effect_args.first(), Some((Ty::Param(p), _)) if *p == this.name)
    })
}

/// Binds the type parameters of `tparams` in pattern `pat` so that it is `ty` up to regions; a
/// bound parameter takes `ty`'s part with its regions, and only a sized one.
pub fn match_pattern(
    pat: &Ty,
    ty: &Ty,
    tparams: &[TypeParam],
    sub: &mut Vec<(String, Ty)>,
) -> bool {
    if let Ty::Param(p) = pat
        && TypeParam::types(tparams).any(|tp| tp.name == *p)
    {
        return match sub.iter().find(|(n, _)| n == p) {
            Some((_, t)) => t.eq_up_to_regions(ty),
            None => {
                sub.push((p.clone(), ty.clone()));
                ty.is_sized()
            }
        };
    }
    pat.same_head_up_to_regions(ty)
        && (pat.args().zip(ty.args())).all(|((_, p), (_, t))| match_pattern(p, t, tparams, sub))
}

impl<'p> Index<'p> {
    /// The declaration serving `canon effect<args>` (R-Canon clause 5) and its type parameters'
    /// instances: the one whose `Self` argument matches `args[0]` up to regions (declarations
    /// do not overlap there, clause 1), its parameters bound by that match, then through its
    /// `canon(E<τ̄>)` bounds (`determine`), then by its other arguments matching `args[1..]`.
    /// `params` gives a type parameter in scope's arguments of a trait it is bounded by; `None`
    /// once `fuel` is spent.
    pub(in crate::check) fn canon_match(
        &self,
        effect: &str,
        args: &[Ty],
        params: &dyn Fn(&str, &str) -> Option<Vec<Ty>>,
        fuel: &Fuel,
    ) -> Option<(&'p CanonDecl, Vec<(String, Ty)>)> {
        let (decl, mut sub) = self.canon_by_self(effect, args.first()?, params, fuel)?;
        // What a bound determined is its declaration's to say up to regions; the instance is the
        // use's, whose regions that declaration is then resolved at (clause 8).
        let mut given = Vec::new();
        let hit = decl.effect_args.len() == args.len()
            && (decl.effect_args.iter().zip(args).skip(1))
                .all(|((p, _), t)| match_pattern(p, t, &decl.tparams, &mut given))
            && given.into_iter().all(|(n, t)| {
                match sub.iter_mut().find(|(m, _)| *m == n) {
                    Some((_, s)) if !s.eq_up_to_regions(&t) => return false,
                    Some((_, s)) => *s = t,
                    None => sub.push((n, t)),
                }
                true
            });
        (hit && !fuel.out()).then_some((decl, sub))
    }

    /// The declaration of `effect` whose `Self` argument matches `this`, its parameters bound by
    /// that match and through its bounds, each match spending `this`'s size from `fuel`.
    fn canon_by_self(
        &self,
        effect: &str,
        this: &Ty,
        params: &dyn Fn(&str, &str) -> Option<Vec<Ty>>,
        fuel: &Fuel,
    ) -> Option<(&'p CanonDecl, Vec<(String, Ty)>)> {
        if !fuel.spend(this) {
            return None;
        }
        self.canons_by_self(effect, this).find_map(|decl| {
            let mut sub = Vec::new();
            let (p, _) = decl.effect_args.first()?;
            let hit = match_pattern(p, this, &decl.tparams, &mut sub)
                && self.determine(decl, &mut sub, params, fuel);
            hit.then_some((decl, sub))
        })
    }

    /// Binds `decl`'s parameters its `canon(E<τ̄>)` bounds determine (R-Canon clause 5): a
    /// bound parameter's instance fixes `E`'s other arguments (`self_args`), which `τ̄` must
    /// match. False when a bound contradicts what is bound, or `fuel` is spent.
    fn determine(
        &self,
        decl: &CanonDecl,
        sub: &mut Vec<(String, Ty)>,
        params: &dyn Fn(&str, &str) -> Option<Vec<Ty>>,
        fuel: &Fuel,
    ) -> bool {
        let mut done: Vec<(usize, usize)> = Vec::new();
        loop {
            let mut progress = false;
            for (i, tp) in TypeParam::types(&decl.tparams).enumerate() {
                let Some(t) = sub
                    .iter()
                    .find(|(n, _)| *n == tp.name)
                    .map(|(_, t)| t.clone())
                else {
                    continue;
                };
                for (j, c) in tp.bound.canon.iter().enumerate() {
                    if c.args.is_empty() || done.contains(&(i, j)) {
                        continue;
                    }
                    done.push((i, j));
                    progress = true;
                    let Some(full) = self.self_args(&c.effect, &t, params, fuel) else {
                        if fuel.out() {
                            fuel.note(|| bound_text(decl, tp, c));
                            return false;
                        }
                        // Resolution reports it; what it would bind stays unbound.
                        continue;
                    };
                    for ((p, _), got) in c.args.iter().zip(full.iter().skip(1)) {
                        if !match_pattern(p, got, &decl.tparams, sub) {
                            return false;
                        }
                    }
                }
            }
            if !progress {
                return true;
            }
        }
    }

    /// `effect`'s arguments at `Self` `this`, which `Self` determines (R-Canon clause 1): a
    /// type parameter's from its bound, else those of the declaration matching it. A
    /// requirement needed again while it is found determines nothing (as clause 5's
    /// induction); an answer that read none is kept in `fuel`.
    fn self_args(
        &self,
        effect: &str,
        this: &Ty,
        params: &dyn Fn(&str, &str) -> Option<Vec<Ty>>,
        fuel: &Fuel,
    ) -> Option<Vec<Ty>> {
        if let Ty::Param(p) = this
            && let Some(args) = params(p, effect)
        {
            return Some(args);
        }
        fuel.self_found(effect, this, || self.found_args(effect, this, params, fuel))
    }

    /// `self_args` at a `Self` that is no type parameter in scope, found afresh.
    fn found_args(
        &self,
        effect: &str,
        this: &Ty,
        params: &dyn Fn(&str, &str) -> Option<Vec<Ty>>,
        fuel: &Fuel,
    ) -> Option<Vec<Ty>> {
        let (decl, sub) = self.canon_by_self(effect, this, params, fuel)?;
        let at = self.decl_regions(decl, this, &fuel.served);
        let mut out = Vec::with_capacity(decl.effect_args.len());
        out.push(this.clone());
        for (a, _) in decl.effect_args.iter().skip(1) {
            // A parameter neither `Self` nor a bound determines leaves the arguments open; what
            // one is bound to may name a parameter of its own name, the use's.
            let open = |tp: &TypeParam| {
                super::expansive::mentions(a, &tp.name) && !sub.iter().any(|(n, _)| *n == tp.name)
            };
            if TypeParam::types(&decl.tparams).any(open) {
                return None;
            }
            out.push(a.map_regions(&at).subst_ty(&sub));
        }
        Some(out)
    }

    /// The region each region `decl` writes outside its parameters is where it serves `this`
    /// (clause 8): the served one where its handler is region-bound, else the one it names in
    /// `Self` too, else itself.
    fn decl_regions<'t>(
        &self,
        decl: &'t CanonDecl,
        this: &'t Ty,
        served: &'t str,
    ) -> impl Fn(&str) -> String + 't {
        let bound = (self.handler(&decl.handler)).is_some_and(|h| self.region_bound(h));
        let mut held = Vec::new();
        if let Some((p, _)) = decl.effect_args.first() {
            let own = |t: &Ty| matches!(t, Ty::Param(p) if TypeParam::types(&decl.tparams).any(|tp| tp.name == *p));
            p.region_pairs(this, &own, &mut held);
        }
        move |r| match held.iter().find(|(o, _)| *o == r) {
            _ if bound => served.to_string(),
            Some((_, got)) => got.to_string(),
            None => r.to_string(),
        }
    }

    /// `decl`'s handler's type arguments where it serves `this` with its parameters at `sub` and
    /// the installation's row capabilities serve `served`.
    pub(in crate::check) fn canon_targs(
        &self,
        decl: &CanonDecl,
        sub: &[(String, Ty)],
        this: &Ty,
        served: &str,
    ) -> Vec<Ty> {
        let at = self.decl_regions(decl, this, served);
        (decl.targs.iter())
            .map(|(t, _)| t.map_regions(&at).subst_ty(sub))
            .collect()
    }

    /// The canonical handler of `effect` at concrete `args` (R-Canon clause 5): `canon_match`'s
    /// declaration's handler at its arguments, where the installation's row capabilities serve
    /// region `served` (clause 8). The checker, the interpreter and native code resolve by
    /// `canon_match` alone, each saying it, so no two of them differ in a region.
    pub fn canon_resolve(&self, effect: &str, args: &[Ty], served: &str) -> Option<Resolved<'p>> {
        self.canon_resolve_in(effect, args, &Fuel::serving(served))
    }

    /// `canon_resolve` spending from `fuel`.
    pub(in crate::check) fn canon_resolve_in(
        &self,
        effect: &str,
        args: &[Ty],
        fuel: &Fuel,
    ) -> Option<Resolved<'p>> {
        let (decl, sub) = self.canon_match(effect, args, &|_, _| None, fuel)?;
        Some(Resolved {
            decl,
            handler: self.handler(&decl.handler)?,
            targs: self.canon_targs(decl, &sub, args.first()?, &fuel.served),
        })
    }

    /// What a call of function `f` at concrete `targs` runs instead of its body (R-Override):
    /// the function the `canon` declaration serving its trait's arguments names for it, at its
    /// own, unless the capability of the trait the call supplies is another handler's
    /// (`is_canon`, by the capability's index and the declaration's handler).
    pub fn overridden_by(
        &self,
        f: &FnDecl,
        targs: &[Ty],
        is_canon: impl FnOnce(usize, &str) -> bool,
    ) -> Option<(&'p FnDecl, Vec<Ty>)> {
        let effect = &self.overriding(&f.name)?.effect;
        let n = TypeParam::types(&self.effect_decl(effect)?.tparams).count();
        let (of, own) = targs.split_at_checked(n)?;
        let fuel = Fuel::serving(AMBIENT);
        let (decl, sub) = self.canon_match(effect, of, &|_, _| None, &fuel)?;
        let o = decl.overrides.iter().find(|o| o.provided == f.name)?;
        if let Some(i) = trait_cap(f, effect)
            && !is_canon(i, &decl.handler)
        {
            return None;
        }
        let bound = |tp: &TypeParam| {
            let (_, t) = sub.iter().find(|(p, _)| *p == tp.name)?;
            Some(t.clone())
        };
        let mut at = (TypeParam::types(&decl.tparams).map(bound)).collect::<Option<Vec<Ty>>>()?;
        at.extend_from_slice(own);
        Some((self.fn_decl(&o.by)?, at))
    }

    /// How each of `h`'s capability parameters is supplied when `h` is installed canonically at
    /// type arguments `targs` (R-Canon clause 2).
    pub fn canon_caps(&self, h: &HandlerDecl, targs: &[Ty]) -> Vec<CanonCap> {
        let sub = subst_for(&h.tparams, targs);
        (h.caps.iter())
            .map(|c| {
                let args = c
                    .effect_args
                    .iter()
                    .map(|(t, _)| t.subst_ty(&sub))
                    .collect();
                let at_param = matches!(c.effect_args.first(), Some((Ty::Param(p), _))
                    if TypeParam::types(&h.tparams).any(|tp| tp.name == *p));
                if at_param && self.is_trait_effect(&c.effect) {
                    CanonCap::Trait(c.effect.clone(), args)
                } else {
                    CanonCap::Row(c.effect.clone(), args)
                }
            })
            .collect()
    }

    /// Per capability of `h`, whether it is a trait capability `h` takes as a canonical
    /// installation: `h` is canonical (a `canon` declaration names it), so it is installed only
    /// canonically (R-Canon clause 10), and the capability is at a type parameter (clause 2).
    pub fn nested_trait_caps(&self, h: &HandlerDecl) -> Vec<bool> {
        if self.canons_naming(&h.name).is_empty() {
            return vec![false; h.caps.len()];
        }
        let params: Vec<Ty> = (TypeParam::types(&h.tparams))
            .map(|tp| Ty::Param(tp.name.clone()))
            .collect();
        (self.canon_caps(h, &params).iter())
            .map(|c| matches!(c, CanonCap::Trait(..)))
            .collect()
    }

    /// A trait effect's row: the effects its ops' rows name, in first-written order
    /// (R-Canon clause 2). A `canon` installation supplies one capability of each.
    pub fn trait_row(&self, effect: &str) -> Vec<&'p str> {
        let mut out: Vec<&'p str> = Vec::new();
        let ops = self
            .effect_decl(effect)
            .map_or(&[][..], |e| e.ops.as_slice());
        for (n, _) in ops.iter().flat_map(|o| o.row.iter().flatten()) {
            if !out.contains(&n.as_str()) {
                out.push(n);
            }
        }
        out
    }

    /// The op of trait `effect` that names `_` beside `Self`, which an installation types in its
    /// own region (R-Canon clause 8), if one does.
    pub(in crate::check) fn op_naming_ambient(&self, effect: &str) -> Option<&'p OpDecl> {
        let ambient = |t: &Ty| {
            let mut rs = Vec::new();
            t.regions(&mut rs);
            rs.iter().any(|r| r == AMBIENT)
        };
        (self.effect_decl(effect)?.ops.iter())
            .find(|o| o.params.iter().any(|p| ambient(&p.ty)) || ambient(&o.ret))
    }

    /// Whether trait `effect` admits a region-bound canonical handler (R-Canon clause 8): a
    /// capability of its row serves a region, and no op names `_` beside `Self`.
    pub(in crate::check) fn may_bind(&self, effect: &str) -> bool {
        (self.trait_row(effect).iter()).any(|x| self.carries_region(x))
            && self.op_naming_ambient(effect).is_none()
    }

    /// Whether canonical handler `h` is region-bound (R-Canon clause 8): a row capability of
    /// its serves its `_`, which its handled types name.
    pub(in crate::check) fn region_bound(&self, h: &HandlerDecl) -> bool {
        (h.caps.iter()).any(|c| {
            self.carries_region(&c.effect) && c.region.as_deref().is_none_or(|r| r == AMBIENT)
        })
    }

    /// Where instance `args` differs from what the handler of `decl` binds (R-Canon clause 8):
    /// resolution matches a region aside only where the handler's clauses hold at any, a
    /// region the types it handles at the declaration's arguments name once that is a region
    /// parameter of the handler, `_` unless a row capability serves it, or inside the instance
    /// of a declaration's type parameter. Every other region binds: one named twice to one
    /// region, a fixed one to itself, `_` to `served`, the region the installation's row
    /// capabilities serve, whether the handler or the declaration writes it, since a row
    /// capability serves one region. Below the declaration's type parameters `twice_bound` and
    /// their bounds hold the instance. `root`, the code's root region, is its `_`. The
    /// handler's region, the instance's there, the region it binds to, and why it binds it.
    pub(in crate::check) fn unbound(
        &self,
        decl: &CanonDecl,
        args: &[Ty],
        served: &str,
        root: &str,
    ) -> Option<(String, String, String, Binds)> {
        let h = self.handler(&decl.handler)?;
        let targs: Vec<Ty> = decl.targs.iter().map(|(t, _)| t.clone()).collect();
        let sub = subst_for(&h.tparams, &targs);
        let handled: Vec<Ty> = (h.effect_args.iter())
            .map(|(t, _)| t.subst_ty(&sub))
            .collect();
        let of = |tps: &[TypeParam], t: &Ty| matches!(t, Ty::Param(p) if TypeParam::types(tps).any(|tp| tp.name == *p));
        // Every region the handled types name at the declaration's arguments, those the
        // handler's own name, and those the declaration writes in its arguments.
        let (mut all, mut own, mut written) = (Vec::new(), Vec::new(), Vec::new());
        for (pat, t) in handled.iter().zip(args) {
            pat.region_pairs(t, &|t| of(&decl.tparams, t), &mut all);
        }
        let mut inst = Vec::new();
        for ((pat, _), t) in h.effect_args.iter().zip(args) {
            pat.region_pairs(t, &|t| of(&h.tparams, t), &mut own);
            match_pattern(pat, t, &h.tparams, &mut inst);
        }
        for (tp, a) in TypeParam::types(&h.tparams).zip(&targs) {
            if let Some((_, t)) = inst.iter().find(|(n, _)| *n == tp.name) {
                a.region_pairs(t, &|t| of(&decl.tparams, t), &mut written);
            }
        }
        let at = |r: &str, want: &str| {
            let norm = |x: &str| x == root || x == AMBIENT;
            r == want || (norm(r) && norm(want))
        };
        let region_param = |tps: &[TypeParam], r: &str| {
            (tps.iter()).any(|tp| tp.bound.sort == ParamSort::Region && tp.name == r)
        };
        let grows = self.region_bound(h);
        let miss = |own: &str, got: &str, want: &str, why| {
            Some((own.to_string(), got.to_string(), want.to_string(), why))
        };
        for (i, &(r, got)) in all.iter().enumerate() {
            if let Some(&(_, first)) = all[..i].iter().find(|(o, _)| *o == r)
                && !at(got, first)
            {
                return miss(r, got, first, Binds::Twice);
            }
        }
        for &(r, got) in &own {
            if r == AMBIENT {
                if grows && !at(got, served) {
                    return miss(r, got, served, Binds::Grows);
                }
            } else if !region_param(&h.tparams, r) && !at(got, r) {
                return miss(r, got, r, Binds::Fixed);
            }
        }
        for &(r, got) in &written {
            if grows && !region_param(&decl.tparams, r) && !at(got, served) {
                return miss(r, got, served, Binds::Grows);
            }
        }
        None
    }

    /// The variants and fields of `ty`, a struct or enum type with its arguments, as a field
    /// or variant loop runs over them; `None` for any other type.
    pub fn reflect(&self, ty: &Ty) -> Option<Vec<ReflVariant>> {
        let Ty::Named(n, home, args) = ty else {
            return None;
        };
        let at = |tps: &[TypeParam], t: &Ty| {
            let t = t.subst_ty(&subst_for(tps, args));
            match home {
                Some(h) => t.subst_region(HOME, h),
                None => t,
            }
        };
        if let Some(s) = self.struct_decl(n) {
            let fields = (s.fields.iter().enumerate())
                .map(|(index, f)| ReflField {
                    name: f.name.clone(),
                    index,
                    ty: at(&s.tparams, &f.ty),
                })
                .collect();
            return Some(vec![ReflVariant {
                name: s.name.clone(),
                shown: s.shown_name().to_string(),
                index: 0,
                fields,
            }]);
        }
        let e = self.enum_decl(n)?;
        let variants = (e.variants.iter().enumerate())
            .map(|(index, v)| ReflVariant {
                name: v.name.clone(),
                shown: v.shown_name().to_string(),
                index,
                fields: (v.fields.iter().enumerate())
                    .map(|(i, (t, _))| ReflField {
                        name: v.field_name(i),
                        index: i,
                        ty: at(&e.tparams, t),
                    })
                    .collect(),
            })
            .collect();
        Some(variants)
    }

    /// `type_name<T>()` at concrete `ty`: a struct's or enum's name as the program wrote it
    /// (its `as N`), else the type as written with its regions erased and each struct and enum
    /// in it named so.
    pub fn type_name(&self, ty: &Ty) -> String {
        let shown = |n: &str| match self.struct_decl(n) {
            Some(s) => s.shown.clone(),
            None => self.enum_decl(n).and_then(|e| e.shown.clone()),
        };
        match ty {
            Ty::Named(n, ..) => shown(n).unwrap_or_else(|| n.to_string()),
            t => t.erase_regions().map_names(&shown).to_string(),
        }
    }
}

/// Why a canonical handler binds a region of its handled types rather than matching it aside
/// (R-Canon clause 8).
#[derive(Clone, Copy)]
pub(in crate::check) enum Binds {
    /// The handled types name it twice.
    Twice,
    /// It is a fixed region.
    Fixed,
    /// It is the `_` a row capability serves (a region-bound handler).
    Grows,
}
