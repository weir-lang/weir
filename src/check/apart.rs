//! Whether two values handed on that both reach region `r` can meet there (R-Spawn clause 27's
//! payload test): by the types of the allocations the writer holds handles to and those the other
//! reads. A write goes through a handle or an `&mut` the writer reaches, so what those point at is
//! what it writes; nothing about the write itself is recorded.

use super::calls::may_be;
use super::*;

/// The allocations of one region a value reaches, by type.
#[derive(Default)]
struct Cells {
    /// Payloads of its handles: each a whole allocation.
    payloads: Vec<Ty>,
    /// What its borrows point at: a place in an allocation. A slice's or raw pointer's is a
    /// slice, which only an array in place or a raw block holds (R-Provenance clause 1).
    places: Vec<Ty>,
    /// The elements of those slices, whose own parts a borrow may point at.
    elems: Vec<Ty>,
    /// Some part of it does not show what it reaches there.
    unknown: bool,
}

/// A value handed on, for `Checker::apart_in`.
pub(super) struct Reached<'a> {
    pub(super) ty: &'a Ty,
    pub(super) origins: BTreeSet<usize>,
    /// The instances, by uid, whose state it reaches too: those a closure's body enters, an
    /// owner's backings.
    pub(super) enters: BTreeSet<usize>,
    /// The nodes nothing is reached through (`Flow::reach_but`).
    pub(super) past: BTreeSet<usize>,
}

impl Reached<'_> {
    /// The instance of node `h`.
    pub(super) fn instance(h: usize) -> Self {
        Reached {
            ty: &Ty::Unit,
            origins: BTreeSet::from([h]),
            enters: BTreeSet::new(),
            past: BTreeSet::new(),
        }
    }
}

impl Checker<'_> {
    /// Whether what `w` writes in region `r` lies in allocations `g` reads nothing of, by their
    /// types. A handle's payload is one allocation, so two handles meet only at one type; a
    /// borrow or a raw pointer points at a place inside one (clause 24).
    pub(super) fn apart_in(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        r: &Storage,
        (w, g): (&Reached<'_>, &Reached<'_>),
    ) -> bool {
        let Storage::Region(r) = r else {
            return false;
        };
        let w = self.cells(ctx, flow, r, w);
        if w.unknown || w.payloads.is_empty() && w.places.is_empty() {
            return false;
        }
        let g = self.cells(ctx, flow, r, g);
        if g.unknown || g.payloads.is_empty() && g.places.is_empty() {
            return false;
        }
        let holds = |v: &Ty, u: &[Ty]| self.holds_place(v, u, &mut FxSet::default());
        let same = |a: &Ty, b: &Ty| {
            let declared =
                |n: &str| self.idx.struct_decl(n).is_some() || self.idx.enum_decl(n).is_some();
            may_be(a, b, &declared)
        };
        let meet = (w.payloads.iter()).any(|a| g.payloads.iter().any(|b| same(a, b)))
            || w.payloads.iter().any(|a| holds(a, &g.places))
            || g.payloads.iter().any(|b| holds(b, &w.places))
            || w.places.iter().chain(&w.elems).any(|a| holds(a, &g.places))
            || g.places.iter().chain(&g.elems).any(|b| holds(b, &w.places));
        !meet
    }

    /// The allocations of region `r` that `v` reaches: by its own type, those of what its origins
    /// reach, and the state of each instance among them, with what those instances run.
    fn cells(&self, ctx: &Ctx, flow: &Flow, r: &str, v: &Reached<'_>) -> Cells {
        let mut out = Cells::default();
        self.cells_of(v.ty, r, &mut out);
        let all = (false, &v.past);
        self.origin_types(ctx, flow, (v.ty, &v.origins), all, &mut |t, valued| {
            out.unknown |= !valued && self.names_region(t, r);
            self.cells_of(t, r, &mut out);
        });
        let reach = flow.reach_but(&v.origins, &v.past);
        let caps: BTreeMap<usize, &CapInfo> = ctx.scope_caps().map(|(_, c)| (c.uid, c)).collect();
        let mut work: Vec<usize> = v.enters.iter().copied().collect();
        work.extend(
            (caps.values())
                .filter(|c| c.node.is_some_and(|n| reach.contains(&n)))
                .map(|c| c.uid),
        );
        let mut seen = BTreeSet::new();
        while let Some(u) = work.pop() {
            if !seen.insert(u) {
                continue;
            }
            let Some(c) = caps.get(&u) else {
                out.unknown = true;
                continue;
            };
            c.fields.iter().for_each(|t| self.cells_of(t, r, &mut out));
            work.extend(c.runs());
        }
        out
    }

    /// Whether a value of type `t` reaches region `r`'s storage by its type.
    fn names_region(&self, t: &Ty, r: &str) -> bool {
        let mut named = BTreeSet::new();
        self.storage_regions(t, &mut named);
        named.contains(&Storage::Region(r.to_string()))
    }

    /// `cells` of one type a value reaches: unknown where the type reaches `r` other than
    /// through what the walk reads.
    fn cells_of(&self, t: &Ty, r: &str, out: &mut Cells) {
        let mut found = false;
        self.cells_walk(t, r, &mut FxSet::default(), (&mut found, out));
        out.unknown |= !found && self.names_region(t, r);
    }

    fn cells_walk(
        &self,
        t: &Ty,
        r: &str,
        seen: &mut FxSet<Ty>,
        (found, out): (&mut bool, &mut Cells),
    ) {
        match t {
            Ty::RRef(q, u) | Ty::Gen(q, u) | Ty::Rc(_, q, u) => {
                if q == r {
                    *found = true;
                    out.payloads.push((**u).clone());
                }
                self.cells_walk(u, r, seen, (found, out));
            }
            Ty::Boxed(q, u) => {
                if q == r {
                    *found = true;
                    out.places.push((**u).clone());
                }
                self.cells_walk(u, r, seen, (found, out));
            }
            Ty::Ptr(q, u) => {
                if q == r {
                    *found = true;
                    out.places.push(Ty::Slice(u.clone()));
                    out.elems.push((**u).clone());
                }
                self.cells_walk(u, r, seen, (found, out));
            }
            Ty::Borrow(_, u, _) => {
                if let Ty::Slice(e) = &**u {
                    out.elems.push((**e).clone());
                }
                out.places.push((**u).clone());
                self.cells_walk(u, r, seen, (found, out));
            }
            Ty::Slice(u) | Ty::Array(_, u) | Ty::Mutex(u) | Ty::Atomic(u) => {
                self.cells_walk(u, r, seen, (found, out))
            }
            Ty::Named(n, home, args) => {
                if !seen.insert(self.walk_key(t)) {
                    return;
                }
                match self.idx.fields_homed(n, home.as_deref(), args) {
                    Some(fields) => (fields.iter())
                        .for_each(|f| self.cells_walk(f, r, seen, (&mut *found, &mut *out))),
                    None => out.unknown = true,
                }
            }
            // Its values are reached by the handles and borrows into it, but those its own
            // glue destroys.
            Ty::Owner(_, q, held) => {
                if q.as_deref() == Some(r) {
                    *found = true;
                    out.places.extend(held.iter().cloned());
                }
                (held.iter()).for_each(|u| self.cells_walk(u, r, seen, (&mut *found, &mut *out)));
            }
            Ty::Cont(..) | Ty::Queue(..) => out.unknown = true,
            // What a callback or a box captures is among its origins; a type parameter's values reach
            // storage of their own (`Storage::Param`), and an executor's table holds frames its
            // clauses see nothing of.
            scalar_ty!() | Ty::Fn(_) | Ty::Dyn(..) | Ty::Param(_) | Ty::Slots(..) | Ty::Mem(_) => {}
        }
    }

    /// Per parameter of `op`, whether a clause of `c`'s handler that runs or destroys what it is
    /// handed there sees all its state written: every storage the handler's fields name, in its
    /// own regions and type parameters, is one the clause's call of the callback, or its drop of
    /// the value, is said to write (R-Unseen clause 2), and no field hides a borrow. Two regions
    /// that are one at the `with` are two here.
    pub(super) fn state_seen(&self, c: &CapInfo, op: &str, n: usize) -> Vec<bool> {
        let none = vec![false; n];
        let Some(h) = c.handler.as_ref().and_then(|h| self.idx.handler(h)) else {
            return none;
        };
        if !h.caps.is_empty() || h.fields.iter().any(|f| self.concrete_borrow(&f.ty)) {
            return none;
        }
        let args = h.effect_args.iter().map(|(t, _)| t.clone()).collect();
        let args = self.effect_args(&h.effect, args);
        let Some(decl) = self.op_subst(&h.effect, &args, op) else {
            return none;
        };
        let own: TParams<'_> = (&h.tparams[..]).into();
        let mut named = BTreeSet::new();
        for f in &h.fields {
            self.idx.position_storage(&f.ty, own, &mut named);
        }
        let written = |t: &Ty| match t {
            Ty::Fn(cb) => self.declared_puts(&cb.params, own),
            t => self.declared_puts(std::slice::from_ref(t), own),
        };
        (decl.params.iter())
            .map(|p| named.is_subset(&written(&p.ty)))
            .collect()
    }
}
