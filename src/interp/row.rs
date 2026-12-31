//! The `effect-row` monitor (core.md §8.22, research/effect-monitor.md): what runs inside a
//! bounded extent (a function declared `with B`, a `within B { … }` block, a closure handed as
//! `fn(…) env B`, a `dyn` box's body, a canonical capability's clause, a `terminal` clause),
//! held to the bound (R-Residual, R-BoundSupply, R-GroundCharge, R-NoAmbient, R-Envelope,
//! R-Dyn, R-Canon, R-Conform). Every charge is decided by `bound::Bound::admits`, the
//! checker's predicate.

use super::*;
use crate::bound::{Charge, EdgeKind};
use crate::syntax::{Ground, GroundAtom};

/// A bounded extent on the stack (`K::Call` of a function declared `with B` or of a closure
/// carrying an envelope, `K::Within`, `K::Clause` of a canonical capability or a `terminal`
/// clause): what it is, its bound as written and resolved, and the activation's id, which
/// instances made while it is on the stack record (`Inst::within`).
#[derive(Clone)]
pub(super) struct Bounded<'p> {
    pub(super) extent: Extent<'p>,
    pub(super) bound: Rc<crate::bound::Bound>,
    pub(super) act: u32,
}

/// What a bounded extent is, with its bound as written.
#[derive(Clone)]
pub(super) enum Extent<'p> {
    /// A call of function `.0` declared `with .1`.
    Fn(&'p str, &'p BoundExpr),
    /// A `within B { … }` block.
    Within(&'p BoundExpr),
    /// A call of a closure handed where a type said `fn(…) -> τ env B` (R-Envelope clause 12),
    /// each envelope it was handed as (`Envelope`), with the instances the call supplies for
    /// the closure's capability parameters: an edge toward one of those is the call's, taken
    /// where the caller supplies it (R-Call clause 3: a closure binds them as a `with` binds its
    /// capability, one level outside its body), not the callback's; their clause rows are
    /// held, as R-BoundSupply clause 1 hands them in.
    Callback {
        written: Rc<[&'p BoundExpr]>,
        supplied: Vec<Id>,
    },
    /// A call of a `dyn` box (R-Dyn clause 2): its body runs within its type's row, the
    /// effects of its capability parameters, and `diverge` (`Prepared::dyn_envelope`); the
    /// capabilities each call supplies and the backings its arguments bring run for the caller
    /// (clause 8), so only the body's own code is held (`Extent::own`).
    Dyn,
    /// A clause `op` of a canonical capability of handler `handler` (R-Canon clause 7): its
    /// own code runs within the trait row, the effects of its row and nested trait
    /// capabilities, and `diverge` (`Prepared::canon_bound`); what those capabilities, and the
    /// owners its op arguments bring, run is the installer's or the performer's (`Extent::own`).
    Canon { handler: &'p str, op: &'p str },
    /// A `terminal` clause `op` (R-Conform clause 6): no S edge escapes the code it runs. An A
    /// edge escaping it is terminal-return's, which sees the unwind leave the clause.
    Terminal { op: &'p str },
}

impl Extent<'_> {
    /// Whether only the extent's own code is held: no use of an instance made outside it (the
    /// capabilities a call or installation supplies, an owner's backing an argument brings:
    /// R-Dyn clause 8, R-Canon clause 7), and nothing a clause of one runs. The other extents
    /// hold what they are handed (R-BoundSupply).
    fn own(&self) -> bool {
        matches!(self, Extent::Dyn | Extent::Canon { .. })
    }
}

/// The envelopes a closure value was handed as (a parameter, a `let`, an op argument typed
/// `fn(…) -> τ env B`; R-Envelope clause 12, R-BoundSupply clause 1), as written, and their
/// meet: each call of it is an extent bounded by that (`Extent::Callback`). A `dyn` box's
/// closure carries its type's row instead (`boxed`, `Extent::Dyn`).
pub(super) struct Envelope<'p> {
    written: Rc<[&'p BoundExpr]>,
    bound: Rc<crate::bound::Bound>,
    boxed: bool,
}

/// What R-Dyn clause 2 and R-Canon clause 7 leave a body's own code besides its
/// capabilities' effects.
const OWN_GROUND: Ground = Ground::of(&[GroundAtom::Diverge]);

impl Bounded<'_> {
    /// The extent, for a report: `` `f` ``, `` a `within` block ``, a callback, a box or a
    /// clause.
    fn name(&self) -> String {
        match &self.extent {
            Extent::Fn(f, _) => format!("`{f}`"),
            Extent::Within(_) => "a `within` block".to_string(),
            Extent::Callback { .. } => "a callback".to_string(),
            Extent::Dyn { .. } => "a `dyn` box's body".to_string(),
            Extent::Canon { handler, op } => {
                format!("clause `{op}` of canonical handler `{handler}`")
            }
            Extent::Terminal { op } => format!("`terminal` clause `{op}`"),
        }
    }

    /// The bound as written: each envelope of a callback, met; the row a box's type, a trait
    /// or a `terminal` clause gives, resolved.
    fn written(&self) -> String {
        match &self.extent {
            Extent::Fn(_, w) | Extent::Within(w) => w.to_string(),
            Extent::Callback { written, .. } => (written.iter().map(|w| w.to_string()))
                .collect::<Vec<_>>()
                .join(" + "),
            Extent::Dyn { .. } | Extent::Canon { .. } | Extent::Terminal { .. } => {
                self.bound.to_string()
            }
        }
    }
}

/// The envelope a value typed `ty` is handed as: a `fn` type's `env B`.
pub(super) fn envelope_of(ty: &Ty) -> Option<&BoundExpr> {
    match ty {
        Ty::Fn(f) => f.limit.as_ref(),
        _ => None,
    }
}

impl<'p> Prepared<'p> {
    /// Bound expression `e` resolved, once per expression: a function's through
    /// `Index::fn_bound`, a `within` block's or an envelope's through `Index::resolve_bound`.
    fn bound(
        &self,
        idx: &Index<'p>,
        func: Option<&str>,
        e: &'p BoundExpr,
    ) -> Rc<crate::bound::Bound> {
        let key = std::ptr::from_ref(e) as usize;
        if let Some(b) = self.bounds.borrow().get(&key) {
            return b.clone();
        }
        let b = match func.and_then(|f| idx.fn_bound(f)) {
            Some(b) => b.clone(),
            None => idx.resolve_bound(e),
        };
        let b = Rc::new(b);
        self.bounds.borrow_mut().insert(key, b.clone());
        b
    }

    /// The bound cached under `key` (an AST node's address), else `make`'s.
    fn cached(
        &self,
        key: usize,
        make: impl FnOnce() -> crate::bound::Bound,
    ) -> Rc<crate::bound::Bound> {
        if let Some(b) = self.bounds.borrow().get(&key) {
            return b.clone();
        }
        let b = Rc::new(make());
        self.bounds.borrow_mut().insert(key, b.clone());
        b
    }

    /// The envelope of `dyn` literal `lit`'s closure, whose capability parameters are `caps`
    /// (R-Dyn clause 2): `names only {c̄'s effects} ground {diverge}`, as `dyn_within_type`.
    pub(super) fn dyn_envelope(
        &self,
        idx: &Index<'p>,
        lit: &'p Expr,
        caps: &'p [CapParam],
    ) -> Rc<Envelope<'p>> {
        let bound = self.cached(std::ptr::from_ref(lit) as usize, || crate::bound::Bound {
            names: crate::bound::Names::only(caps.iter().map(|c| c.effect.as_str()), idx),
            ground: OWN_GROUND,
            edges: Edges::ALL,
        });
        Rc::new(Envelope {
            written: Rc::from([]),
            bound,
            boxed: true,
        })
    }

    /// The bound a canonical capability's clause runs its own code under (R-Canon clause 7):
    /// the trait row, the effects of handler `h`'s capabilities and of its effect's ops' `row`
    /// lists, and `diverge`.
    fn canon_bound(&self, idx: &Index<'p>, h: &'p HandlerDecl) -> Rc<crate::bound::Bound> {
        self.cached(std::ptr::from_ref(h) as usize, || {
            let rows = (idx.effect_decl(&h.effect).into_iter())
                .flat_map(|e| e.ops.iter())
                .flat_map(|o| o.row.iter().flatten())
                .map(|(e, _)| e.as_str());
            let names = h.caps.iter().map(|c| c.effect.as_str()).chain(rows);
            crate::bound::Bound {
                names: crate::bound::Names::only(names, idx),
                ground: OWN_GROUND,
                edges: Edges::ALL,
            }
        })
    }

    /// The bound of `terminal` clause `cl` (R-Conform clause 6): no S edge; an A edge is
    /// terminal-return's (`Extent::Terminal`).
    fn terminal_bound(&self, cl: &'p Clause) -> Rc<crate::bound::Bound> {
        self.cached(std::ptr::from_ref(cl) as usize, || crate::bound::Bound {
            edges: Edges { a: true, s: false },
            ..crate::bound::Bound::UNBOUNDED
        })
    }

    /// `v` handed where a type says `within e`: a closure carries `e` too, unless an envelope it
    /// carries already is within it (the tightest is kept: R-Envelope clause 12's
    /// `fn() within B <: fn() within B'` when `B` is within `B'`).
    pub(super) fn envelope(&self, idx: &Index<'p>, e: &'p BoundExpr, v: Value<'p>) -> Value<'p> {
        let Value::Closure(c) = &v else {
            return v;
        };
        let b = self.bound(idx, None, e);
        let envelope = match &c.envelope {
            Some(old) if old.bound.within(&b) => return v,
            Some(old) => Envelope {
                written: old.written.iter().copied().chain([e]).collect(),
                bound: Rc::new(old.bound.meet(&b)),
                boxed: false,
            },
            None => Envelope {
                written: Rc::from([e]),
                bound: b,
                boxed: false,
            },
        };
        Value::Closure(Shared::new(Closure {
            envelope: Some(Rc::new(envelope)),
            ..Closure::clone(c)
        }))
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A fresh bounded extent: a call of function `f` declared `with written`, a `within`
    /// block's (`f` `None`).
    pub(super) fn bounded(&mut self, func: Option<&'p str>, written: &'p BoundExpr) -> Bounded<'p> {
        self.acts = self.acts.wrapping_add(1);
        Bounded {
            extent: match func {
                Some(f) => Extent::Fn(f, written),
                None => Extent::Within(written),
            },
            bound: self.prep.bound(self.idx, func, written),
            act: self.acts,
        }
    }

    /// The bound of a call of `f`, a fresh extent when `f` is declared `with` one.
    pub(super) fn fn_bound(&mut self, f: &'p FnDecl) -> Option<Bounded<'p>> {
        let written = f.limit.as_ref()?;
        Some(self.bounded(Some(&f.name), written))
    }

    /// The bound of a call of closure `c` supplied `caps`, a fresh extent when it carries an
    /// envelope or is a `dyn` box's.
    pub(super) fn closure_bound(&mut self, c: &Closure<'p>, caps: &[Id]) -> Option<Bounded<'p>> {
        let e = c.envelope.as_ref()?;
        self.acts = self.acts.wrapping_add(1);
        Some(Bounded {
            extent: if e.boxed {
                Extent::Dyn
            } else {
                Extent::Callback {
                    written: e.written.clone(),
                    supplied: caps.to_vec(),
                }
            },
            bound: e.bound.clone(),
            act: self.acts,
        })
    }

    /// The bound of clause `cl` of instance `i`, a fresh extent for a canonical capability's
    /// (R-Canon clause 7) or a `terminal` one (R-Conform clause 6).
    pub(super) fn clause_bound(&mut self, i: Id, cl: &'p Clause) -> Option<Bounded<'p>> {
        let InstKind::User { decl, .. } = &self.insts[i].kind else {
            return None;
        };
        let decl: &'p HandlerDecl = decl;
        let (extent, bound) = if self.insts[i].canon {
            let canon = Extent::Canon {
                handler: &decl.name,
                op: &cl.op,
            };
            (canon, self.prep.canon_bound(self.idx, decl))
        } else if cl.kind == Kind::Terminal {
            (
                Extent::Terminal { op: &cl.op },
                self.prep.terminal_bound(cl),
            )
        } else {
            return None;
        };
        self.acts = self.acts.wrapping_add(1);
        Some(Bounded {
            extent,
            bound,
            act: self.acts,
        })
    }

    /// `vals` bound to `params`: each closure handed for a parameter typed `env B` carries it.
    pub(super) fn envelope_args(&self, params: &'p [Param], vals: &mut [Value<'p>]) {
        for (p, v) in params.iter().zip(vals) {
            if let Some(e) = envelope_of(&p.ty)
                && matches!(v, Value::Closure(_))
            {
                *v = self
                    .prep
                    .envelope(self.idx, e, std::mem::replace(v, Value::Unit));
            }
        }
    }

    /// The arguments of a perform of `effect`'s `op`: each closure handed for a parameter its
    /// declaration types `env B` carries it, whatever the clause writes.
    pub(super) fn envelope_op_args(&self, effect: &str, op: &str, args: &mut [Value<'p>]) {
        if !args.iter().any(|a| matches!(a, Value::Closure(_))) {
            return;
        }
        if let Some(decl) = self.idx.op(effect, op) {
            self.envelope_args(&decl.params, args);
        }
    }

    /// The bounded extents on the stack, which an instance made now is inside.
    pub(super) fn bounded_acts(&self) -> Vec<u32> {
        if self.k.bounded() == 0 {
            return Vec::new();
        }
        (self.k.watched().iter())
            .filter_map(|&j| self.k[j].bound().map(|b| b.act))
            .collect()
    }

    /// Op `op` performed on instance `i`: the effect declaring it among those the instance's
    /// effect includes, which a capability parameter the instance may serve has (W-Cap clause
    /// 7: a `Park` handler served as a `Kick` capability does `Kick` there), and a root's
    /// clause row besides.
    pub(super) fn row_op(&self, i: Id, op: &str) -> R<()> {
        if self.k.bounded() == 0 {
            return Ok(());
        }
        let effect = self.insts[i].effect;
        let atom = crate::bound::Effects::declaring(self.idx, effect, op).unwrap_or(effect);
        self.row_charge(i, Charge::Op { effect: atom, op }, op)
    }

    /// A built-in `op` using instance `i`: its effect, and a root's clause row besides.
    pub(super) fn row_inst(&self, i: Id, op: impl fmt::Display) -> R<()> {
        if self.k.bounded() == 0 {
            return Ok(());
        }
        self.row_charge(i, Charge::Effect(self.insts[i].effect), op)
    }

    /// Use `op` of instance `i` charged `charge`, and a root's ground row besides (what
    /// R-BoundSupply reads of a root capability), or the row a foreign effect's model stands
    /// for (`Inst::stands_for`).
    fn row_charge(&self, i: Id, charge: Charge<'_>, op: impl fmt::Display) -> R<()> {
        let inst = &self.insts[i];
        let (names, ground) = match inst.kind {
            InstKind::Root(r) => (&[][..], r.ground()),
            _ => (&inst.stands_for.0[..], inst.stands_for.1),
        };
        let atoms = std::iter::once(charge)
            .chain(ground.iter().map(Charge::Ground))
            .chain(names.iter().map(|&a| Charge::Effect(a)));
        self.row_check(Some(i), false, atoms, || match inst.kind {
            InstKind::Root(_) => format!("`{op}` on the root `{}`", inst.effect),
            _ => format!("`{op}` on `{}`", self.inst_name(i)),
        })
    }

    /// Root handler `r`'s capability used by built-in `op` where the run resolves no instance
    /// (`sys_run`: only the root implements `Sys`, W-Root clause 1).
    pub(super) fn row_root(&self, r: RootEffect, op: impl fmt::Display) -> R<()> {
        if self.k.bounded() == 0 {
            return Ok(());
        }
        let row = prelude::root(r.name(), &[]).map_or(Ground::NONE, |h| h.ground());
        let atoms = std::iter::once(Charge::Effect(r.name())).chain(row.iter().map(Charge::Ground));
        self.row_check(None, true, atoms, || format!("`{op}` on the root `{r}`"))
    }

    /// A built-in that charges `ground` with no capability (R-GroundCharge): the routes no
    /// clause runs (`prelude::PAR_GROUND`).
    pub(super) fn row_ground(&self, ground: Ground, op: impl fmt::Display) -> R<()> {
        if self.k.bounded() == 0 || ground.is_empty() {
            return Ok(());
        }
        let atoms = ground.iter().map(Charge::Ground);
        self.row_check(None, false, atoms, || format!("`{op}`"))
    }

    /// Whether the running code is an extern's foreign code, which its declared row vouches for
    /// (R-NoAmbient clause 1): what the extern's simulated body runs, its own calls, the glue it
    /// destroys with, the clauses of a handler it installs and the closures any of these made
    /// and call. A closure made elsewhere (a callback the extern is handed) runs as the code
    /// that made it, charged (R-Residual clause 2).
    pub(super) fn in_foreign(&self) -> bool {
        if self.k.foreign() == 0 {
            return false;
        }
        let vouched = self.k.iter().rev().find_map(|f| match f {
            K::Call { vouched: true, .. } => Some(true),
            K::Call {
                name: "<closure>", ..
            } => Some(false),
            _ => None,
        });
        vouched == Some(true)
    }

    /// A call of extern `x`: its declared row (its effects and ground atoms), or `foreign`,
    /// unless foreign code makes it.
    pub(super) fn row_extern(&self, x: &ExternDecl) -> R<()> {
        if self.k.bounded() == 0 || self.in_foreign() {
            return Ok(());
        }
        let what = || format!("a call of extern `{}`", x.name);
        match &x.row {
            Some(row) => self.row_check(None, false, row.iter().map(|a| row_atom(a)), what),
            None => {
                let foreign = Charge::Ground(GroundAtom::Foreign);
                self.row_check(None, false, std::iter::once(foreign), what)
            }
        }
    }

    /// Edge `edge` taken toward instance `i`: a suspension capturing a continuation to its
    /// `with` (`S`), an abort or raise unwinding to it (`A`). Each bounded extent it leaves,
    /// as the charges of an op on `i` are held, takes the edge.
    pub(super) fn row_edge(&self, i: Id, edge: EdgeKind, what: impl Fn() -> String) -> R<()> {
        if self.k.bounded() == 0 {
            return Ok(());
        }
        self.row_check(Some(i), false, std::iter::once(Charge::Edge(edge)), what)
    }

    /// Holds `atoms`, done by an op on `inst`, on the root's own capability (`root`) or with no
    /// instance, to each bounded extent on the stack the rules charge with them: not one the
    /// instance was made inside (its handler is
    /// the extent's own, R-Residual clause 1), nor one below a continuation resumed from a
    /// `with` outside it (code charged where it is written),
    /// nor, for an edge, a callback's call that supplied the instance for one of the closure's
    /// capability parameters (`Extent::Callback`). An extent holding its own code only
    /// (`Extent::own`) takes no use of an instance made outside it and nothing a clause of one
    /// runs. Whether the extent's bound admits an atom is `bound::Bound::admits`, the checker's.
    fn row_check<'x>(
        &self,
        inst: Option<Id>,
        root: bool,
        atoms: impl Iterator<Item = Charge<'x>> + Clone,
        what: impl Fn() -> String,
    ) -> R<()> {
        let within: &[u32] = inst.map_or(&[], |i| &self.insts[i].within);
        let edge = matches!(atoms.clone().next(), Some(Charge::Edge(_)));
        let mut resumed: Vec<Id> = Vec::new();
        for &j in self.k.watched().iter().rev() {
            let b = match &self.k[j] {
                K::ResumeRet { inst, .. } => {
                    resumed.push(*inst);
                    continue;
                }
                f => match f.bound() {
                    Some(b) => b,
                    None => continue,
                },
            };
            let inside = |i: Id| self.insts[i].within.contains(&b.act);
            if within.contains(&b.act) || !resumed.iter().all(|&r| inside(r)) {
                continue;
            }
            if let (true, Some(i), Extent::Callback { supplied, .. }) = (edge, inst, &b.extent)
                && supplied.contains(&i)
            {
                continue;
            }
            if b.extent.own()
                && (inst.is_some()
                    || root
                    || (self.k.iter().skip(j + 1))
                        .any(|f| matches!(f, K::Clause { inst, .. } if !inside(*inst))))
            {
                continue;
            }
            if let Some(a) = atoms.clone().find(|&a| !b.bound.admits(a, self.idx)) {
                let does = match a {
                    Charge::Edge(e) => format!("takes edge `{e}`"),
                    a => format!("does `{a}`"),
                };
                return viol(
                    Monitor::EffectRow,
                    format!(
                        "{} runs within `{}`, but {} inside it {does}",
                        b.name(),
                        b.written(),
                        what()
                    ),
                );
            }
        }
        Ok(())
    }
}

/// The charge a written row atom stands for: a ground atom by its name, else an effect.
fn row_atom(a: &str) -> Charge<'_> {
    crate::syntax::GroundAtom::from_name(a).map_or(Charge::Effect(a), Charge::Ground)
}
