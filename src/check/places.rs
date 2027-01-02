//! Places and regions: place types, derefs, region identities and owners.

use std::borrow::Cow;
use std::ops::ControlFlow;

use super::*;

/// What W-Type says about handler state used whole.
pub(super) const STATE_WHOLE: &str = "`self` is used only through its fields";

/// What W-Move says about moving a non-`copy` value out of a `Gen` node (R-GenCheck clause 6).
pub(super) const NODE_MOVE: &str = "a `Gen` node's non-`copy` contents stay in it: read a `copy` field in place, or take the node with `gen_free`";

/// Where a type is written, which decides the reserved regions it may name (W-Name clause 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Site {
    /// A struct's field or an enum's payload: `home` and `heap`.
    Field,
    /// An effect's op signature or a type parameter's default: `_` and `heap`.
    Effect,
    /// Code and its unit's signature: `_`, `caller`, `heap`, `ct` and the binders in scope,
    /// and `home` in a homed type's drop glue (`glue`), whose `self` lives in it.
    Code { glue: bool },
}

impl Site {
    /// The site of a type written in the code `ctx` checks.
    pub(super) fn code(ctx: &Ctx) -> Site {
        let glue = ctx.self_ty.as_ref().is_some_and(mentions_home);
        Site::Code { glue }
    }
}

/// A storage boundary a place passes (`Checker::visit_cells`): a region's storage, a `Gen` node
/// or a `Ref` target, whose binder holds what is stored there; an `Rc` cell, which no binder
/// holds; a borrow's referent.
#[derive(Clone, Copy)]
pub(super) enum StorageCell<'t> {
    Node(&'t str),
    /// A `Ref` target in a region, and the type of the value there.
    Target(&'t str, &'t Ty),
    Rc,
    Referent(Mutability),
}

impl<'t> StorageCell<'t> {
    /// The region whose binder holds what is stored in this storage.
    pub(super) fn region(self) -> Option<&'t str> {
        match self {
            StorageCell::Node(r) | StorageCell::Target(r, _) => Some(r),
            StorageCell::Rc | StorageCell::Referent(_) => None,
        }
    }
}

/// A `Gen` node, which nothing borrows into or moves out of (R-GenCheck clause 6).
pub(super) fn is_node(c: StorageCell<'_>) -> bool {
    matches!(c, StorageCell::Node(_))
}

/// A `Ref` target or `Rc` cell, which every copy of the handle reaches (W-Type clause 20).
pub(super) fn is_handle_target(c: StorageCell<'_>) -> bool {
    matches!(c, StorageCell::Target(..) | StorageCell::Rc)
}

/// What a refusal of a borrow of tracked region `r`'s own storage that glue can see says next:
/// why, and the forms that check (R-RegionRef clause 3).
pub(super) fn peer_read_tail(r: &str) -> String {
    format!(
        "releasing `{r}` destroys its values one by one, so that glue may read a value already destroyed; hold a `Ref` to the value instead and read through it in code, not in glue, or borrow a value that lives outside `{r}`"
    )
}

/// Where a store past a handle lands (`Checker::store_cell`): region storage, with the binder
/// this code holds of the region, else the region's name (an error's, so it alone allocates),
/// and the type of the value it lands in where that is a `Ref` target; or an `Rc` cell.
#[derive(Clone)]
pub(super) enum Landing {
    Region(Result<usize, String>, Option<Ty>),
    Rc,
}

/// How a store reaches region storage (`Checker::region_store`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RegionStore<'a> {
    /// It makes the node or target (`alloc_ref`, `gen_new`): the handle it returns carries the
    /// value's origins, and no other copy of a handle reaches it yet.
    Fresh,
    /// It replaces what other copies of the handle reach (`gen_set`, an assignment, a locked
    /// callback's store into its payload), inside a value of the type given where known.
    Overwrite(Option<&'a Ty>),
}

/// A place typed off the types alone, with no diagnostics and no flow (`Checker::pure_place`).
pub(super) struct PurePlace<'c> {
    pub(super) ty: Cow<'c, Ty>,
    /// What the last pointer the path dereferences points to, when the storage is read-only
    /// there, and why: behind an `&T` or an `Arc` (or a `Box` or `&mut` behind one), or behind
    /// an `&mut` dereferenced on a shared-reached path (`Frozen::Handle`).
    pub(super) shared: Option<(Cow<'c, Ty>, Frozen)>,
    /// The path is shared-reached (W-Type clause 15): it dereferenced an `&T`, an `Arc`, an
    /// `Rc`, a `Ref` or a `Gen`, or starts at a `shared` receiver's state in a clause. Other
    /// copies reach the storage, so an `&mut` dereferenced from here on is a shared borrow.
    crossed: bool,
    /// Who holds the storage, when this code owns it outright: a local or `self`, then owned
    /// fields through structs or one `Box` each.
    owned: Option<Holder>,
}

#[derive(Clone, Copy)]
enum Holder {
    Local(usize),
    /// `self`: drop glue's value (foreign continuations) or a clause's handler state (its own).
    SelfOf(Owner),
}

/// What freezes storage (W-Type clause 15): a shared borrow, an `Arc`, whose payload every
/// handle shares (decision 775), or an `&mut` reached on a shared-reached path, which other
/// copies of the path reach too.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Frozen {
    Borrow,
    Arc,
    Handle,
}

impl<'c> PurePlace<'c> {
    /// Whose continuations the place holds (R-ContCapture, owners): foreign unless it is
    /// owned storage.
    pub(super) fn owner(&self, flow: &Flow) -> Owner {
        match self.owned {
            Some(Holder::Local(id)) => flow.owner(id),
            Some(Holder::SelfOf(o)) => o,
            None => Owner::Foreign,
        }
    }

    /// One dereference: the referent, read-only behind an `&T` or an `Arc[r] T`, or behind a
    /// `Box` or an `&mut` reached through one: a shared borrow freezes everything it reaches;
    /// writable in place behind an `Rc`, a `Ref` or a `Gen`, a handle's own payload, but
    /// read-only behind any `&mut` dereferenced past one of those (W-Type clause 15). `owned` is
    /// kept for the caller to decide.
    fn deref(self) -> Option<Self> {
        let PurePlace {
            ty,
            shared,
            crossed,
            owned,
        } = self;
        let (ty, shared, crossed) = match ty {
            Cow::Borrowed(Ty::Borrow(Mutability::Shared, u, _)) => (
                Cow::Borrowed(&**u),
                Some((Cow::Borrowed(&**u), Frozen::Borrow)),
                true,
            ),
            Cow::Borrowed(Ty::Rc(Count::Atomic, _, u)) => (
                Cow::Borrowed(&**u),
                Some((Cow::Borrowed(&**u), Frozen::Arc)),
                true,
            ),
            Cow::Borrowed(Ty::Borrow(Mutability::Mut, u, _)) if crossed && shared.is_none() => (
                Cow::Borrowed(&**u),
                Some((Cow::Borrowed(&**u), Frozen::Handle)),
                true,
            ),
            Cow::Borrowed(Ty::Borrow(Mutability::Mut, u, _) | Ty::Boxed(_, u)) => {
                (Cow::Borrowed(&**u), shared, crossed)
            }
            Cow::Borrowed(Ty::RRef(_, u) | Ty::Rc(Count::Plain, _, u) | Ty::Gen(_, u)) => {
                (Cow::Borrowed(&**u), None, true)
            }
            Cow::Owned(Ty::Borrow(Mutability::Shared, u, _)) => (
                Cow::Owned((*u).clone()),
                Some((Cow::Owned(*u), Frozen::Borrow)),
                true,
            ),
            Cow::Owned(Ty::Rc(Count::Atomic, _, u)) => (
                Cow::Owned((*u).clone()),
                Some((Cow::Owned(*u), Frozen::Arc)),
                true,
            ),
            Cow::Owned(Ty::Borrow(Mutability::Mut, u, _)) if crossed && shared.is_none() => (
                Cow::Owned((*u).clone()),
                Some((Cow::Owned(*u), Frozen::Handle)),
                true,
            ),
            Cow::Owned(Ty::Borrow(Mutability::Mut, u, _) | Ty::Boxed(_, u)) => {
                (Cow::Owned(*u), shared, crossed)
            }
            Cow::Owned(Ty::RRef(_, u) | Ty::Rc(Count::Plain, _, u) | Ty::Gen(_, u)) => {
                (Cow::Owned(*u), None, true)
            }
            _ => return None,
        };
        Some(PurePlace {
            ty,
            shared,
            crossed,
            owned,
        })
    }
}

/// Whether a value of type `t` reaches storage it does not hold: a borrow, `Ref`, `Gen` or
/// `Rc` (a `Box`'s contents are its holder's).
fn points_away(t: &Ty) -> bool {
    matches!(t, Ty::Borrow(..) | Ty::RRef(..) | Ty::Gen(..) | Ty::Rc(..))
}

impl<'p> Checker<'p> {
    /// Whether a value of `t` may be storage of a type parameter's instance: `t` names a type
    /// parameter and is not `copy`, so an instance may make it a value in any region.
    pub(super) fn opaque_storage(&self, t: &Ty) -> bool {
        let mut tps = Vec::new();
        super::tywalk::ty_params(t, &mut tps);
        !tps.is_empty() && !self.is_copy(t)
    }

    /// `place`'s declared type, read off the types alone: `None` where it is unknown or not a
    /// place. No diagnostics; `place_walk` is the checking walk.
    pub(super) fn pure_place<'c>(&self, ctx: &'c Ctx, place: &Expr) -> Option<PurePlace<'c>> {
        // A local, `self` or clause field: the root of a path. A `shared` receiver's state is
        // reached by every clause entered beside this one: shared-reached (W-Type clause 15).
        let shared_self =
            (ctx.clause.as_ref()).is_some_and(|c| !c.finally && c.recv == Recv::Shared);
        let root = |ty: Cow<'c, Ty>, h: Holder, crossed: bool| PurePlace {
            owned: (!points_away(&ty)).then_some(h),
            ty,
            shared: None,
            crossed,
        };
        match &place.kind {
            ExprKind::Var(x) if x == "self" => match (&ctx.self_ty, &ctx.clause) {
                (Some(t), _) => Some(root(
                    Cow::Borrowed(t),
                    Holder::SelfOf(Owner::Foreign),
                    false,
                )),
                (None, Some(_)) => Some(root(
                    Cow::Owned(Ty::Error),
                    Holder::SelfOf(Owner::Own),
                    shared_self,
                )),
                (None, None) => None,
            },
            ExprKind::Var(x) => match ctx.lookup(x)? {
                &Binding::Local(id) => Some(root(
                    Cow::Borrowed(ctx.locals[id].ty()),
                    Holder::Local(id),
                    false,
                )),
                _ => None,
            },
            // Only ever borrowed `&` (W-Const clause 7): read-only, held by no one.
            ExprKind::Const(_, Some(v)) => Some(PurePlace {
                ty: Cow::Owned(v.ty.clone()),
                shared: Some((Cow::Owned(v.ty.clone()), Frozen::Borrow)),
                crossed: true,
                owned: None,
            }),
            ExprKind::Field(b, f)
                if matches!(&b.kind, ExprKind::Var(x) if x == "self") && ctx.self_ty.is_none() =>
            {
                let p = ctx.clause.as_ref()?.fields.iter().find(|p| p.name == *f)?;
                Some(root(
                    Cow::Borrowed(&p.ty),
                    Holder::SelfOf(Owner::Own),
                    shared_self,
                ))
            }
            ExprKind::Field(b, f) => {
                let mut p = self.pure_place(ctx, b)?;
                // A slice's length is part of its fat borrow, not of storage (decision 429).
                if f == "len" && matches!(strip_pointers(&p.ty), Ty::Slice(..)) {
                    return Some(PurePlace {
                        ty: Cow::Owned(USIZE),
                        shared: None,
                        crossed: false,
                        owned: None,
                    });
                }
                let mut derefs = 0;
                while !matches!(*p.ty, Ty::Named(..)) {
                    p = p.deref()?;
                    derefs += 1;
                }
                let Ty::Named(n, home, args) = &*p.ty else {
                    return None;
                };
                let ty = self.idx.field_ty_at(n, home.as_deref(), args, f)?;
                Some(PurePlace {
                    owned: p.owned.filter(|_| derefs <= 1 && !points_away(&ty)),
                    ty: Cow::Owned(ty),
                    shared: p.shared,
                    crossed: p.crossed,
                })
            }
            // A field loop's field `x.[f]`, of type `f`, through the borrows and boxes to the
            // reflected value (`reflect_field_ty`): `&mut y.[f]` with `y: &T` writes what the
            // `&` freezes (W-Type clause 15). It is held by no owner here: a value of type `f`
            // owns no continuation (`owns_cont`), so whose it is decides nothing (R-ContCapture).
            ExprKind::ReflectField(b, f) => {
                let mut p = self.pure_place(ctx, b)?;
                while matches!(*p.ty, Ty::Borrow(..) | Ty::Boxed(..)) {
                    p = p.deref()?;
                }
                Some(PurePlace {
                    owned: None,
                    ty: Cow::Owned(Ty::Param(f.clone())),
                    shared: p.shared,
                    crossed: p.crossed,
                })
            }
            // A `Box`'s contents are its holder's; any other pointer already dropped the owner
            // (`points_away`).
            ExprKind::Deref(b, _) => self.pure_place(ctx, b)?.deref(),
            _ => None,
        }
    }

    /// Whose continuations `place` holds: foreign unless it is owned storage.
    pub(super) fn place_owner(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Owner {
        self.pure_place(ctx, place)
            .map_or(Owner::Foreign, |p| p.owner(flow))
    }

    /// The storage boundaries `place` passes, step by step from the leaf (`step` counts the
    /// steps), each step's pointers outermost first: what a `Gen` or `Ref` dereference reaches is
    /// its region's, an `Rc`'s its cell, a borrow's its referent; a `Box` is its holder's. The
    /// one answer to where a place lies (R-Store clauses 1–3, R-GenCheck clause 6).
    pub(super) fn visit_cells(
        &self,
        ctx: &Ctx,
        place: &Expr,
        mut f: impl FnMut(usize, StorageCell<'_>) -> ControlFlow<()>,
    ) {
        let mut p = place;
        for step in 0.. {
            let (b, auto) = match &p.kind {
                ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => (&**b, true),
                ExprKind::Deref(b, _) => (&**b, false),
                _ => return,
            };
            if let Some(pp) = self.pure_place(ctx, b) {
                let mut t = &*pp.ty;
                loop {
                    let (cell, inner) = match t {
                        Ty::Gen(r, _) => (Some(StorageCell::Node(r.as_str())), None),
                        Ty::RRef(r, i) => (Some(StorageCell::Target(r.as_str(), i)), Some(&**i)),
                        Ty::Rc(_, _, i) => (Some(StorageCell::Rc), Some(&**i)),
                        Ty::Borrow(m, i, _) => (Some(StorageCell::Referent(*m)), Some(&**i)),
                        Ty::Boxed(_, i) => (None, Some(&**i)),
                        _ => (None, None),
                    };
                    if let Some(c) = cell
                        && f(step, c).is_break()
                    {
                        return;
                    }
                    match inner {
                        Some(i) if auto => t = i,
                        _ => break,
                    }
                }
            }
            p = b;
        }
    }

    /// Whether `place` lies past a borrow or handle held in what its root borrows (`**e` of an
    /// element `e` holding an `&mut`): in other storage than the root points to.
    pub(super) fn past_held_pointer(&self, ctx: &Ctx, place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
                let held = !matches!(b.kind, ExprKind::Var(_))
                    && (self.pure_place(ctx, b)).is_none_or(|p| points_away(&p.ty));
                held || self.past_held_pointer(ctx, b)
            }
            _ => false,
        }
    }

    /// Whether `place` passes a storage boundary `is` holds of: a `Gen` node (R-GenCheck clause
    /// 6), a `Ref` target or `Rc` cell, which every copy of the handle reaches (W-Type clause 20).
    pub(super) fn passes(
        &self,
        ctx: &Ctx,
        place: &Expr,
        is: impl Fn(StorageCell<'_>) -> bool,
    ) -> bool {
        let mut hit = false;
        self.visit_cells(ctx, place, |_, c| {
            hit = is(c);
            if hit {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        hit
    }

    /// Whether a shared borrow of `place` is one of a `Gen` node: it lies in the node, or behind
    /// an `&mut` or an `Rc` the node holds, whose target whoever takes the node's value may write
    /// or release. Past an `&` or a `Ref` it lies in storage the node's end leaves as it is.
    fn borrows_node(&self, ctx: &Ctx, place: &Expr) -> bool {
        let mut outside = None;
        let mut node = false;
        self.visit_cells(ctx, place, |step, c| match c {
            // A step's pointers come outermost first, so one in the node's own step leads to it.
            StorageCell::Node(_) => {
                node = outside.is_none_or(|s| s == step);
                ControlFlow::Break(())
            }
            StorageCell::Referent(Mutability::Mut) | StorageCell::Rc => ControlFlow::Continue(()),
            StorageCell::Referent(Mutability::Shared) | StorageCell::Target(..) => {
                outside.get_or_insert(step);
                ControlFlow::Continue(())
            }
        });
        node
    }

    /// Where a store into `place` lands when that is past a handle: the innermost pointer its
    /// innermost dereferencing step passes, unless that is a borrow's referent, local storage
    /// (R-Store clauses 1–3).
    pub(super) fn store_cell(&self, ctx: &Ctx, place: &Expr) -> Option<Landing> {
        let mut found: Option<(usize, Option<Landing>)> = None;
        self.visit_cells(ctx, place, |step, c| {
            if found.as_ref().is_some_and(|(s, _)| *s != step) {
                return ControlFlow::Break(());
            }
            let landing = match c {
                StorageCell::Node(r) => Some(Landing::Region(
                    ctx.region_binder(r).ok_or_else(|| r.to_string()),
                    None,
                )),
                StorageCell::Target(r, t) => Some(Landing::Region(
                    ctx.region_binder(r).ok_or_else(|| r.to_string()),
                    Some(t.clone()),
                )),
                StorageCell::Rc => Some(Landing::Rc),
                StorageCell::Referent(_) => None,
            };
            found = Some((step, landing));
            ControlFlow::Continue(())
        });
        found.and_then(|(_, l)| l)
    }

    /// R-Store clause 3, the one judgement of a store into region storage: `binder` is the
    /// region's binder here, else the region's name. The binder depends on what the stored
    /// value borrows where its release may read it and, where the store overwrites storage other
    /// copies of the handle reach, wherever it borrows; an unbound region refuses that.
    pub(super) fn region_store(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        binder: Result<usize, &str>,
        (t, origins): (&Ty, &BTreeSet<usize>),
        store: RegionStore<'_>,
        span: Span,
    ) {
        let over = matches!(store, RegionStore::Overwrite(_));
        let held = self.release_reads(t) || over && self.carries_borrow(t);
        if origins.is_empty() || !held {
            return;
        }
        let home = binder.ok().and_then(|id| ctx.received_home(id));
        match home.map_or(binder, Err) {
            Ok(id) => {
                // `alloc_ref`'s own judgement says so of a value it makes (clause 3). The value
                // stored into is the one whose glue may see the borrow: one that reads it from
                // elsewhere holds a borrow of this region's storage too, judged where it is made.
                if let RegionStore::Overwrite(into) = store
                    && let Some(r) = self.own_storage(ctx, flow, id, (t, origins))
                    && let Some(glue) =
                        into.map_or(Some(String::from("drop glue")), |h| self.glue_seeing(h))
                {
                    let tail = peer_read_tail(&r);
                    let msg = format!(
                        "`{HERE}` stores into a value in tracked region `{r}` a borrow of `{r}`'s own storage, which {glue} can see: {tail}"
                    );
                    self.err(Rule::RegionRef, span, msg);
                }
                self.gain_origins(ctx, flow, (id, &[]), origins, span)
            }
            Err(r) => {
                let msg = format!(
                    "a value that borrows is stored in region `{r}`, whose owner is not bound here, so its origin cannot be confined"
                );
                self.err(Rule::Store, span, msg);
            }
        }
    }

    /// R-RegionRef clause 3: the tracked region `binder` binds, when a value of type `t` holding
    /// `origins` borrows its storage, which they reach only through a handle's node (a borrow
    /// names no region). Its release destroys its values one by one, so glue may read no peer
    /// through such a borrow, whichever value is older, as through a handle (decision 12630).
    pub(super) fn own_storage(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        binder: usize,
        (t, origins): (&Ty, &BTreeSet<usize>),
    ) -> Option<String> {
        let mut reached = BTreeSet::new();
        self.origin_regions(ctx, flow, (t, origins), false, &mut reached);
        let own = (reached.iter().filter_map(Storage::region))
            .find(|r| ctx.region_binder(r) == Some(binder))?;
        let tracked = |c: RegionClass| c == RegionClass::Tracked;
        (self.idx.home_owner(ctx.locals[binder].ty()))
            .is_some_and(|(c, _)| tracked(c))
            .then(|| own.to_string())
    }

    /// R-Store clause 2: an `&mut` of a `Ref` target or `Rc` cell that can hold a borrow
    /// (`&mut r.f`, `match &mut r.f`) would let a store through it put one there.
    pub(super) fn handle_target_lend(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        let holds = (self.pure_place(ctx, place)).is_some_and(|p| self.carries_borrow(&p.ty));
        if holds && self.passes(ctx, place, is_handle_target) {
            let msg = "this `&mut` reaches storage of a `Ref` or `Rc` that can hold a borrow: a borrow stored through it would be outside local storage, where its origin cannot be confined";
            self.err(Rule::Store, span, msg);
        }
    }

    /// W-Type clauses 19, 20 and 21 at `&mut p` and `match &mut p`: `p` shared-reached with a
    /// type that reaches an `&mut` lends that `&mut`, a shared borrow there, as if unique
    /// (clause 19, `w2(&mut self.m)` in a `shared` clause); otherwise, unless a built-in writes
    /// `p` and returns (`handed`, `Ctx::builtin_operands`), `p` in storage a `Ref` or `Rc`
    /// reaches would be borrowed exclusively while every copy of the handle reaches it (clause
    /// 20); and any `&mut p` of a shared-reached `p` that owns storage would write an owner in
    /// place (clause 21, `owner_write`; a handle target's non-built-in `&mut` is clause 20's).
    pub(super) fn mut_lend(&mut self, ctx: &Ctx, place: &Expr, span: Span, handed: bool) {
        if let Some(t) = self.crossed_mut(ctx, place) {
            let msg = format!(
                "this `&mut` lends `{t}` on a shared-reached path (past an `&`, a handle, or a `shared` receiver's state), where the `&mut` it holds is a shared borrow: reborrow what it points to as `&*`, or make the receiver exclusive"
            );
            self.err(Rule::Type, span, msg);
        } else if !handed && self.passes(ctx, place, is_handle_target) {
            self.handle_mut_lend(ctx, place, span);
        } else {
            self.owner_write(ctx, place, span);
        }
    }

    /// W-Type clause 20 for a built-in's `&mut p` operand whose result may hold an `&mut`
    /// into `p` (`array_mut`): judged as any `&mut p`, but for what `mut_lend` already said.
    pub(super) fn handed_mut_lend(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        if self.crossed_mut(ctx, place).is_none() {
            self.handle_mut_lend(ctx, place, span);
        }
    }

    fn handle_mut_lend(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        if self.passes(ctx, place, is_handle_target) {
            let msg = "this `&mut` points into storage a `Ref` or `Rc` reaches, which every copy of the handle reaches: write it in place by assignment or a built-in, or hand the handle instead";
            self.err(Rule::Type, span, msg);
        }
    }

    /// W-Type clause 21: what shared-reached storage owns is immutable through it. `&mut p` (a
    /// built-in's write operand or a callee's argument), `p` shared-reached (a handle's target,
    /// a `shared` receiver's state, past an `&`), writes `p` in place, so `p`'s type may own no
    /// storage (`Owns::STORAGE`, the region storage R-Escape and W-ExplicitDrop count: a box, an
    /// `Rc` cell, a block, what glue frees, an abstract type not `copy`): a borrow another alias
    /// took into what it owns would outlive the owner the write moves out. Assigning over such
    /// a place is W-ExplicitDrop's (clause 1).
    fn owner_write(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        let Some(p) = self.pure_place(ctx, place) else {
            return;
        };
        let handle = self.passes(ctx, place, is_handle_target);
        let owns = self.idx.owns(&p.ty, self.scope.tparams.tps());
        if !(p.crossed || handle) || !owns.any(Owns::STORAGE) {
            return;
        }
        let t = p.ty.into_owned();
        let msg = if handle {
            format!(
                "this writes `{t}` in place in storage a `Ref` or `Rc` reaches, and `{t}` owns storage a borrow through another copy of the handle may point into: put the owner in a `Mutex` and change it in `with_lock`, keep the value inline and write its fields in place, or hold the new value as a `Ref` in the arena"
            )
        } else {
            format!(
                "this writes `{t}` in place in shared-reached storage (a `shared` receiver's state, or past an `&`), and `{t}` owns storage a borrow through another clause or alias may point into: make the receiver exclusive, put the owner in a `Mutex` and change it in `with_lock`, or keep the value inline and write its fields in place"
            )
        };
        self.err(Rule::Type, span, msg);
    }

    /// The type of shared-reached place `place` when it reaches an `&mut`, and is not itself
    /// read-only (a write of that is `shared_write`'s).
    fn crossed_mut(&self, ctx: &Ctx, place: &Expr) -> Option<Ty> {
        let p = self.pure_place(ctx, place)?;
        (p.crossed && p.shared.is_none() && self.exclusive_mut(&p.ty)).then(|| p.ty.into_owned())
    }

    /// W-Type: nothing borrows into a `Gen` node, which `gen_free` or a whole-node store may end
    /// under the borrow; its fields are read and written in place (R-GenCheck clause 6). A shared
    /// borrow past an `&` a node holds (`&*(*[pa] g).r`) lies outside it (`borrows_node`); an
    /// `&mut` a node holds is shared there (W-Type clause 15), so none is reborrowed through it.
    pub(super) fn no_node_borrow(&mut self, ctx: &Ctx, m: Mutability, place: &Expr, span: Span) {
        let node = match m {
            Mutability::Shared => self.borrows_node(ctx, place),
            Mutability::Mut => self.passes(ctx, place, is_node),
        };
        if node {
            let msg = "nothing borrows into a `Gen` node, which `gen_free` may end under the borrow: read or write its fields in place";
            self.err(Rule::Type, span, msg);
        }
    }

    /// R-SharedState clause 8: in a clause of a `shared` handler a `mut` field is a cell, which
    /// every clause of the instance may write in place, so no borrow is taken of storage in it
    /// (`cell_field`): it is read by copy and written by assignment or by a built-in that writes
    /// an operand and lends nothing (`replace`). A borrow-free built-in's operand is judged by
    /// `check_builtin` after it, by its result.
    pub(super) fn cell_borrow(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        let Some(cl) = &ctx.clause else { return };
        if cl.recv != Recv::Shared || cl.finally || ctx.self_ty.is_some() {
            return;
        }
        if let Some(f) = self.cell_field(ctx, place) {
            let msg = format!(
                "this borrows `self.{f}`, a `mut` field of a `shared` receiver's state, which every clause of the instance may write in place: read it by copy and write it by assignment or `replace`, or declare it without `mut` or the receiver exclusive"
            );
            self.err(Rule::SharedState, span, msg);
        }
    }

    /// The `mut` state field whose storage `place` lies in, reached from `self` through fields
    /// and `Box` dereferences only: past a borrow or a handle it is other storage.
    fn cell_field<'c>(&self, ctx: &'c Ctx, place: &Expr) -> Option<&'c str> {
        match &place.kind {
            ExprKind::Field(b, f) if matches!(&b.kind, ExprKind::Var(x) if x == "self") => {
                let p = ctx.clause.as_ref()?.fields.iter().find(|p| p.name == *f)?;
                p.mutable.then_some(p.name.as_str())
            }
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => {
                let p = self.pure_place(ctx, b)?;
                let mut t = &*p.ty;
                while let Ty::Boxed(_, i) = t {
                    t = i;
                }
                (!points_away(t)).then(|| self.cell_field(ctx, b))?
            }
            ExprKind::Deref(b, _) => {
                let boxed = matches!(&*self.pure_place(ctx, b)?.ty, Ty::Boxed(..));
                boxed.then(|| self.cell_field(ctx, b))?
            }
            _ => None,
        }
    }

    /// Auto-deref to a struct: the struct name, its home region and its type arguments.
    pub(super) fn deref_struct<'t>(
        &self,
        ty: &'t Ty,
        eff: &mut Eff,
    ) -> Option<(&'t str, Option<&'t str>, &'t [Ty])> {
        match ty {
            Ty::Named(n, h, a) if self.idx.struct_decl(n).is_some() => Some((n, h.as_deref(), a)),
            Ty::Borrow(_, t, _) | Ty::Boxed(_, t) => self.deref_struct(t, eff),
            Ty::RRef(r, t) | Ty::Rc(_, r, t) => {
                eff.gets.insert(r.clone());
                self.deref_struct(t, eff)
            }
            _ => None,
        }
    }

    pub(super) fn deref_ty(&mut self, t: &Ty, eff: &mut Eff, span: Span) -> Ty {
        match t {
            Ty::Borrow(_, t, _) | Ty::Boxed(_, t) => (**t).clone(),
            Ty::RRef(r, t) | Ty::Rc(_, r, t) => {
                eff.gets.insert(r.clone());
                (**t).clone()
            }
            // Already rejected where it was produced.
            Ty::Never | Ty::Error => t.clone(),
            other => {
                let msg = format!("`{other}` cannot be dereferenced");
                self.err(Rule::Type, span, msg);
                Ty::Error
            }
        }
    }

    /// W-Type clause 15: a write (assignment, `&mut` borrow, `match &mut`, `push`/`pop`) to
    /// read-only storage: what the place's path reaches through an `&T` (`*p`, or the
    /// auto-deref of `p.f`) or an `Arc`, with only `&mut`s and `Box`es after it, as in Rust (a
    /// shared borrow freezes what it reaches, `&mut`s included; an `Arc`'s payload is shared by
    /// every handle, decision 775); or what an `&mut` dereferenced on a shared-reached path
    /// points to, which other copies of the path reach. A handle's own payload is written in
    /// place through any copy (decision 124).
    pub(super) fn shared_write(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        if let ExprKind::Field(b, f) = &place.kind
            && f == "len"
            && let Some(p) = self.pure_place(ctx, b)
            && let Ty::Slice(..) = strip_pointers(&p.ty)
        {
            self.err(Rule::Type, span, "a slice's length is read-only");
            return;
        }
        if let Some(PurePlace {
            shared: Some((t, by)),
            ..
        }) = self.pure_place(ctx, place)
        {
            let msg = match by {
                Frozen::Borrow => {
                    let t = Ty::Borrow(Mutability::Shared, Box::new(t.into_owned()), None);
                    format!("this writes through `{t}`, a shared borrow; writing needs `&mut`")
                }
                Frozen::Arc => format!(
                    "this writes an `Arc`'s payload `{t}`, which every handle shares on any thread: it is read-only, written only through a `Mutex` or `Atomic` in it"
                ),
                Frozen::Handle => {
                    let t = Ty::Borrow(Mutability::Mut, Box::new(t.into_owned()), None);
                    format!(
                        "this writes through `{t}` reached on a shared-reached path (past an `&`, a handle, or a `shared` receiver's state), where other copies reach it: there it is a shared borrow; write through an `&mut` held outside the handle, keep the value in the payload and write it in place, or make the receiver exclusive"
                    )
                }
            };
            self.err(Rule::Type, span, msg);
        }
    }

    /// W-Type clause 15: a copy value whose type reaches an `&mut`, read out of shared-reached
    /// storage `place` (by a field or dereference read), would be a writer of what the path
    /// shares; reborrow it (`&**r`) instead.
    pub(super) fn frozen_copy(&mut self, ctx: &Ctx, place: &Expr, t: &Ty, span: Span) {
        let at = self.pure_place(ctx, place);
        self.copy_out(at, t, span);
    }

    /// `frozen_copy` for `array_get(a, i)`, which copies element type `t` out of the array `a`
    /// borrows (`&place`, or a borrow held at place `a`).
    pub(super) fn frozen_elem_copy(&mut self, ctx: &Ctx, a: &Expr, t: &Ty, span: Span) {
        match &a.kind {
            ExprKind::Borrow(_, place) => self.frozen_copy(ctx, place, t, span),
            _ => {
                let at = self.pure_place(ctx, a).and_then(PurePlace::deref);
                self.copy_out(at, t, span);
            }
        }
    }

    /// `frozen_copy` for `gen_get(g)`, which copies node type `t` out of a `Gen` node: storage
    /// every copy of the handle reaches.
    pub(super) fn node_copy(&mut self, t: &Ty, span: Span) {
        let node = PurePlace {
            ty: Cow::Borrowed(t),
            shared: None,
            crossed: true,
            owned: None,
        };
        self.copy_out(Some(node), t, span);
    }

    /// The copy-out judgement of W-Type clause 15: a copy of `t` read out of shared-reached
    /// storage `at` is a writer when `t` reaches an `&mut` on no shared-reached path of its own
    /// (`exclusive_mut`); a raw pointer, handle, cell or `&` read out writes nothing the place
    /// does not.
    fn copy_out(&mut self, at: Option<PurePlace>, t: &Ty, span: Span) {
        let Some(p) = at.filter(|p| p.shared.is_some() || p.crossed) else {
            return;
        };
        if !self.is_copy(t) || !self.exclusive_mut(t) {
            return;
        }
        let msg = match p.shared {
            Some((_, Frozen::Borrow | Frozen::Arc)) => format!(
                "this copies `{t}` out of storage behind a shared borrow, which freezes it: the copy could write what the `&` reaches; reborrow it as `&*`"
            ),
            _ => format!(
                "this copies `{t}` out of shared-reached storage (past a handle, or a `shared` receiver's state), which other copies reach: the copy could write what its `&mut` reaches beside them; reborrow it as `&*`, or keep the value in the payload and write it in place"
            ),
        };
        self.err(Rule::Type, span, msg);
    }

    /// What a value of `ty` keeps of the nodes `origins` it may reach (R-Escape clause 1): all
    /// of them where it can hold a borrow; where it holds none, the binders of the regions whose
    /// storage it may hold *unnamed* (R-Escape clause 5), all of them where it has a part whose
    /// type does not describe what it holds (a continuation's frame, a value of an abstract
    /// type that may own storage); else none: every other part owning region storage (a box,
    /// an `Rc` cell, a block, a `Buf`, a homed struct) names its region in the type, which
    /// confines it to the region's scope. An owner holds a borrow, and so keeps everything.
    pub(super) fn keep_origins(&self, ctx: &Ctx, ty: &Ty, origins: &mut BTreeSet<usize>) {
        if origins.is_empty() || self.carries_borrow(ty) {
            return;
        }
        let hidden = Owns::MAY_DROP | Owns::MAY_BOX | Owns::CONT;
        if !self.idx.owns(ty, self.scope.tparams.tps()).any(hidden) {
            origins.clear();
            return;
        }
        origins.retain(|&id| ctx.is_region_binder(id));
    }

    /// What a value of type `elem` read out of a node or `Ref` target of region `r` reaches
    /// besides the handle it is read through (R-Escape clause 1): the handle's type names `r`,
    /// so it reaches the region's binder, which every overwriting store there made depend on
    /// what it stored, every copy of the handle reaching that storage (R-Store clause 3);
    /// nothing for a value that can hold no borrow. The one answer of every read out of region
    /// storage: `gen_get`, `gen_set`'s old value, `gen_free` and `read_origins`.
    pub(super) fn stored_in(&self, ctx: &Ctx, flow: &Flow, r: &str, elem: &Ty) -> BTreeSet<usize> {
        let mut gained = BTreeSet::new();
        if self.carries_borrow(elem) {
            ctx.region_gains(flow, r, &mut gained);
        }
        flow.reach(&gained)
    }

    /// Local `id`, just bound to a value, owns the home of the value's own owner (R-Home
    /// clause 15): whatever binds it, a `let`, an arm or a task's list, the region's owner is
    /// now this local.
    pub(super) fn bind_home(&self, ctx: &mut Ctx, id: usize) {
        if let Ty::Named(_, Some(h), _) = ctx.locals[id].ty()
            && self.idx.home_owner(ctx.locals[id].ty()).is_some()
        {
            let h = RegionId::named(h);
            ctx.set_region(id, Some(h));
        }
    }

    pub(super) fn region_class(&self, ctx: &Ctx, r: &str) -> Option<RegionClass> {
        let id = ctx.region_binder(r)?;
        self.idx.home_owner(ctx.locals[id].ty()).map(|(c, _)| c)
    }

    /// A new region binder's identity: its name, or a fresh `name#n` when a binder of this code
    /// unit used that name before (in scope or not) or it names a region no binder owns.
    pub(super) fn fresh_region(&mut self, ctx: &Ctx, name: &str) -> RegionId {
        if ctx.region_binder(name).is_some() {
            self.fresh_region_id(name)
        } else {
            self.fresh_region_unscoped(name)
        }
    }

    /// `fresh_region` where no binder is in scope: a code unit's region parameters.
    pub(super) fn fresh_region_unscoped(&mut self, name: &str) -> RegionId {
        if self.region_names.contains_key(name) || RESERVED_REGIONS.contains(&name) {
            self.fresh_region_id(name)
        } else {
            self.region_names.insert(name.to_string(), 1);
            RegionId::named(name)
        }
    }

    /// `name#n`, distinct from every other identity this check makes. `n` counts per check, not
    /// globally, so rechecking a unit makes the same identities and finds its drop glue
    /// instances again (else each recheck makes a new instance, without end).
    pub(super) fn fresh_region_id(&mut self, name: &str) -> RegionId {
        let n = self.region_names.entry(name.to_string()).or_default();
        *n += 1;
        RegionId::fresh(name, *n)
    }

    /// The identity the written region name `r` denotes here: its innermost binder. The code's
    /// own binders (owners and values whose type borrows one, which name its brand,
    /// region-owning capabilities, closure binders), innermost first, enclose the unit's region
    /// parameters. Bindings that name no region do not shadow one.
    pub(super) fn region_id(&self, ctx: Option<&Ctx>, r: &str) -> Option<String> {
        let local = ctx.and_then(|ctx| {
            ctx.find_named(r, |b| match b {
                Binding::Region(id) => Some(id.clone()),
                Binding::Cap(c) if c.owns_region => c.sig.region.clone(),
                Binding::Local(id) => {
                    let l = &ctx.locals[*id];
                    (l.region.as_ref().map(|x| x.name()))
                        .or_else(|| l.ty().owner_brand())
                        .map(str::to_string)
                }
                Binding::Cap(_) => None,
            })
        });
        local.or_else(|| self.scope.rparam_ids.get(r).cloned())
    }

    /// Resolves each region a written type names by owner to the identity it denotes here, all
    /// at once; reserved spellings keep their meaning even when a binder is spelled the same.
    pub(super) fn resolve_regions(&self, ctx: &Ctx, ty: &Ty) -> Ty {
        self.resolve_regions_in(Some(ctx), ty)
    }

    /// The identity the unit's ambient region `_` (and `caller`) has in its body.
    pub(super) fn ambient_id(&self) -> String {
        if let Some(r) = self.scope.root {
            return r.to_string();
        }
        (self.scope.rparam_ids.get(AMBIENT).cloned()).unwrap_or_else(|| AMBIENT.to_string())
    }

    /// `resolve_regions`, where `None` is a declaration's header: only the unit's binders.
    pub(super) fn resolve_regions_in(&self, ctx: Option<&Ctx>, ty: &Ty) -> Ty {
        ty.map_regions(&|r| self.resolve_region_in(ctx, r))
    }

    /// The identity written region name `r` denotes here (`resolve_regions_in`).
    pub(super) fn resolve_region_in(&self, ctx: Option<&Ctx>, r: &str) -> String {
        if r == CALLER || r == AMBIENT {
            return self.ambient_id();
        }
        if RESERVED_REGIONS.contains(&r) {
            return r.to_string();
        }
        self.region_id(ctx, r).unwrap_or_else(|| r.to_string())
    }

    /// Whether the written region name `r` has a binder at `site` (W-Name clause 2): a
    /// reserved region the site admits, else (in code) a binder `region_id` finds, or a region
    /// parameter of the unit whose header is checked before its binders are made.
    pub(super) fn region_bound(&self, ctx: Option<&Ctx>, site: Site, r: &str) -> bool {
        let code = matches!(site, Site::Code { .. });
        match r {
            prelude::HEAP => true,
            AMBIENT => site != Site::Field,
            CALLER | prelude::CT => code,
            HOME => matches!(site, Site::Field | Site::Code { glue: true }),
            _ => {
                code && (self.region_id(ctx, r).is_some()
                    || (self.scope.tparams.iter())
                        .any(|tp| tp.bound.sort == ParamSort::Region && tp.name == r))
            }
        }
    }

    /// `ty`, written at `site`, with each region it names resolved there; W-Name at each one
    /// nothing binds there, and `None`.
    pub(super) fn resolve_written(
        &mut self,
        ctx: Option<&Ctx>,
        site: Site,
        ty: &Ty,
        span: Span,
    ) -> Option<Ty> {
        let mut rs = Vec::new();
        ty.regions(&mut rs);
        // A `Mutex` payload holding its home's owner is homed in the mutex's own region,
        // written `home` (R-Home clause 15).
        let mut mutex_homes = match site {
            Site::Code { .. } => self.mutex_homes(ty),
            Site::Field | Site::Effect => 0,
        };
        let mut foreign_pointers = ty.foreign_pointers();
        let mut ok = true;
        for r in rs {
            if r == HOME && mutex_homes > 0 {
                mutex_homes -= 1;
                continue;
            }
            if r == FOREIGN_REGION && foreign_pointers > 0 {
                foreign_pointers -= 1;
                continue;
            }
            if !self.region_bound(ctx, site, &r) {
                let msg = match site {
                    _ if r == FOREIGN_REGION => format!(
                        "`{r}` is not a region in scope: it names memory no Weir region owns, which only a `Ptr[foreign] T` addresses"
                    ),
                    // A boxed closure field (`Box<dyn Fn(Buf<T>) -> Buf<T>>`): an owned
                    // parameter or the result takes `_`, which a field cannot name (a borrowed
                    // parameter's is the type's own binder); say what to write.
                    Site::Field if closure_names(ty, &r) => format!(
                        "`{r}` is not a region in scope: a struct's fields and an enum's payloads name only `home` or `heap`, and so does the signature of a closure a field holds, where an owned parameter or the result with no `in` names `_` (a borrowed one, `&[T]`, takes a slice from anywhere): write `in heap` there (`f: Box<dyn Fn(Buf<T> in heap) -> Int>`)"
                    ),
                    Site::Field => format!(
                        "`{r}` is not a region in scope: a struct's fields and an enum's payloads name only `home` or `heap`"
                    ),
                    Site::Effect => format!(
                        "`{r}` is not a region in scope: an effect's signatures and type parameter defaults name only `_` or `heap`"
                    ),
                    Site::Code { .. } => format!("`{r}` is not a region in scope"),
                };
                self.err(Rule::Name, span, msg);
                ok = false;
            }
        }
        ok.then(|| self.resolve_regions_in(ctx, ty))
    }

    /// `resolve_written` in the code `ctx` checks, a region nothing binds left as written.
    pub(super) fn written_regions(&mut self, ctx: &Ctx, ty: &Ty, span: Span) -> Ty {
        let site = Site::code(ctx);
        (self.resolve_written(Some(ctx), site, ty, span))
            .unwrap_or_else(|| self.resolve_regions(ctx, ty))
    }

    /// W-Name at each region a capability parameter list names that is not a region binder a
    /// call instantiates (the unit's region parameters, a closure's `for<…>` `binders`) or a
    /// reserved region: the region it serves, where `home` is the home of the value its
    /// `drops` use destroys (R-DropRow clause 15), and those its effect arguments name.
    pub(super) fn cap_regions_named(&mut self, binders: &[String], caps: &[CapParam]) {
        let site = Site::Code { glue: true };
        for cp in caps {
            let mut rs = Vec::new();
            if self.idx.carries_region(&cp.effect) {
                rs.extend(cp.region.iter().cloned());
            }
            cp.effect_args.iter().for_each(|(t, _)| t.regions(&mut rs));
            for r in rs {
                if !binders.contains(&r) && !self.region_bound(None, site, &r) {
                    self.err(
                        Rule::Name,
                        cp.span,
                        format!("`{r}` is not a region in scope"),
                    );
                }
            }
        }
    }

    /// How many times `t` writes `home` inside a `Mutex` payload holding its home's owner,
    /// where it names the mutex's own region (R-Home clause 15).
    pub(super) fn mutex_homes(&self, t: &Ty) -> usize {
        match t {
            Ty::Mutex(p)
                if matches!(&**p, Ty::Named(_, Some(h), _) if h == HOME)
                    && self.idx.home_owner(p).is_some() =>
            {
                let mut rs = Vec::new();
                p.regions(&mut rs);
                rs.iter().filter(|r| *r == HOME).count()
            }
            _ => t.args().map(|(_, a)| self.mutex_homes(a)).sum(),
        }
    }

    /// R-Owner, live region use: the region `name` owns, or `None` (reported) once `name` no
    /// longer owns it.
    pub(super) fn live_owner(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        name: &str,
        span: Span,
    ) -> Option<String> {
        let r = ctx.owner_region(name)?;
        // The region may live on in a binder it moved to; operations through `name` need
        // `name` itself to own it. Its evidence lasts while its owner is owned, not merely while
        // the binding is in scope; `destroy` or a move ends it.
        let named_owns = match ctx.lookup(name) {
            Some(Binding::Local(id)) => flow.get(*id),
            _ => true,
        };
        let live = (ctx.region_binder(&r)).is_some_and(|id| flow.get(id));
        if !named_owns || !live {
            let msg = format!("`{name}` no longer owns its region: it was destroyed or moved");
            self.err(Rule::Owner, span, msg);
            return None;
        }
        Some(r)
    }

    /// The storage a borrow of `place` points into, and a write to it lands in: its root local,
    /// and what the root borrows when the place may reach through a borrow it holds; for a
    /// path of `self`, the handler's state and what its fields borrow (R-ShapeStable).
    pub(super) fn place_storage(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> BTreeSet<usize> {
        if self_rooted(place) {
            return ctx.self_state.into_iter().chain(ctx.self_deps).collect();
        }
        let Some(root) = ctx.place_root_local(place) else {
            return BTreeSet::new();
        };
        let ty = ctx.locals[root].ty();
        if matches!(place.kind, ExprKind::Var(_)) {
            return BTreeSet::from([root]);
        }
        let mut out = if ctx.through_root_borrow(place, root) {
            BTreeSet::new()
        } else {
            BTreeSet::from([root])
        };
        if self.carries_borrow(ty) {
            out.extend(flow.reach(flow.origins(root)));
        }
        out
    }

    /// R-ShapeStable: whether `place` is reached through a non-unique path: a `Ref[r]` anywhere
    /// on it, `self` in a clause of a `shared` handler, or a borrow taken through one (its
    /// storage reaches the `Shared` node).
    pub(super) fn non_unique_place(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        place: &Expr,
        from_self: bool,
        eff: &Eff,
    ) -> bool {
        !eff.gets.is_empty()
            || from_self
                && (ctx.clause.as_ref()).is_some_and(|cl| !cl.finally && cl.recv == Recv::Shared)
            || ctx
                .nodes
                .shared
                .is_some_and(|s| self.place_storage(ctx, flow, place).contains(&s))
    }

    /// Whether storage node `s` may hold a shape a borrow points into: a local or field whose
    /// type holds one, a parameter's referent whose pointee holds one or may borrow into one
    /// (one node stands for everything behind the parameter), what `self`'s fields borrow (of
    /// any type), handler state, a perform site's frame.
    pub(super) fn variant_storage(&self, ctx: &Ctx, s: usize) -> bool {
        let l = &ctx.locals[s];
        match l.kind {
            LocalKind::Var(_) | LocalKind::SelfField { .. } => self.idx.holds_variant(l.ty()),
            LocalKind::Referent if ctx.self_deps == Some(s) => true,
            LocalKind::Referent => {
                let behind = match l.ty() {
                    Ty::Borrow(_, p, _) => &**p,
                    p => p,
                };
                self.idx.holds_variant(behind) || self.idx.repoints_to_place(behind, true)
            }
            LocalKind::SelfState | LocalKind::State | LocalKind::Frame => true,
            _ => false,
        }
    }

    /// What a borrow into a shape held by `storage` depends on (R-ShapeStable clause 3): the
    /// variant node of each storage node that may hold one, and the code unit's `Shared` node
    /// when the borrow is taken through a non-unique path (clause 1). Every route that makes
    /// such a borrow (a payload binder, a variant view, a call result, a re-pointed capture)
    /// says which storage and whether the path is unique; this says what that depends on.
    pub(super) fn shape_of(
        &mut self,
        ctx: &mut Ctx,
        storage: impl IntoIterator<Item = usize>,
        shared: bool,
    ) -> BTreeSet<usize> {
        let held: Vec<usize> = (storage.into_iter())
            .filter(|&s| self.variant_storage(ctx, s))
            .collect();
        let mut out: BTreeSet<usize> = held.into_iter().map(|s| ctx.variant_node(s)).collect();
        if shared {
            out.insert(ctx.shared_node());
        }
        out
    }

    /// Every storage node that may hold an enum gets its variant node and that node's
    /// generation, and the code unit its `Shared` node, so that code checked before the payload
    /// borrows it may end (a loop body before its back edge, an `on_abort` block before its
    /// guarded expression) names the nodes those borrows will depend on.
    pub(super) fn shape_nodes(&mut self, ctx: &mut Ctx) {
        for s in 0..ctx.locals.len() {
            if self.variant_storage(ctx, s) {
                let v = ctx.variant_node(s);
                ctx.generation(v);
            }
        }
        ctx.shared_node();
    }

    /// A write that may change a variant of the storage in `targets`: the payload borrows into
    /// it now depend on the dead generation of its variant node (R-Escape clause 8).
    pub(super) fn retire_variants(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targets: &BTreeSet<usize>,
    ) {
        self.retire_variants_by(ctx, flow, targets, &[], (None, (&[], &BTreeSet::new())));
    }

    /// `retire_variants` for a write made through the `&mut` borrows `writers` (R-ShapeStable
    /// clause 5): it lands inside what they point to, so every shape enclosing that keeps its
    /// variant for them, and they keep their dependence on it, as do the elements a call lent
    /// them (`Element`): the write changes a variant inside those elements, not which elements
    /// the storage holds. An assignment of a place of type `written`, or a callee's write
    /// through an `&mut` of one (`callee_shapes`), changes the shapes inside that place and no
    /// other (clauses 11 and 14): a holder whose type
    /// can borrow into none of them (a borrow of an element or a payload of other storage, of
    /// the written place whole, of a part outside its shapes) keeps its variant nodes, as do
    /// the elements a call lent, by their element type; where no type is named, what is written
    /// lies in each target, of the type of that. `at`, where the write lands, if known: a
    /// holder of a borrow of another field of that storage keeps them too (`borrowed_spots`).
    pub(super) fn retire_variants_by(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targets: &BTreeSet<usize>,
        writers: &[usize],
        (written, (at, past)): (Option<&Ty>, (&[loanstate::Spot], &BTreeSet<usize>)),
    ) {
        ctx.note_shape_write(targets);
        let hit: Vec<usize> = (targets.iter())
            .filter(|&&t| !self.frozen_stand_in(ctx, t))
            .filter_map(|t| ctx.nodes.variants.get(t).copied())
            .collect();
        if hit.is_empty() {
            return;
        }
        let mut keep = writers.to_vec();
        // What `x` borrows by: the loans it reaches, and whether it reaches a node depending on
        // itself (R-Escape clause 4), whose store put its own node where the loans it stored were.
        let loans_of = |x: usize| -> (BTreeSet<usize>, bool) {
            let reached = flow.reach(flow.origins(x));
            let own = |n: &usize| flow.origins(*n).contains(n);
            let selfish = own(&x) || reached.iter().any(own);
            let held = (reached.into_iter()).filter(|l| ctx.nodes.loans.contains_key(l));
            // The loan of a range is held by what the call lent it to, not by the range.
            let of = (ctx.nodes.loans.iter())
                .filter(|(_, l)| ctx.is_element(x) && l.base.contains(&x))
                .map(|(&l, _)| l);
            let loans = held.chain(of).collect();
            (loans, selfish)
        };
        for &w in writers {
            let lent = flow.reach(flow.origins(w));
            keep.extend(
                lent.into_iter()
                    .filter(|&n| ctx.locals[n].kind == LocalKind::Element),
            );
            // A holder every loan of which the writer holds too, one exclusive, is what the
            // writer's `&mut` was made from or was made beside it (`(&e.key, &mut e.val)` out of
            // one call): R-Loan clause 14 kept it out of what the `&mut` points to, where this
            // write lands, so it borrows into no shape the write changes (decision 15300). Not
            // one reaching a node that depends on itself: a store through it may have borrowed
            // into `*w` under that node instead of a loan (`s.p = get(&s.w, …)`).
            let (own, _) = loans_of(w);
            let excl = |l: &usize| ctx.nodes.loans[l].excl;
            // A holder's loans, a subset of the writer's with one exclusive, need one among
            // the writer's: without it no holder is kept, and none is walked.
            if !own.iter().any(excl) {
                continue;
            }
            for h in 0..ctx.locals.len() {
                // A local with no origins reaches no loan.
                if flow.origins(h).is_empty() {
                    continue;
                }
                let (held, selfish) = loans_of(h);
                if h != w
                    && !selfish
                    && !held.is_empty()
                    && held.is_subset(&own)
                    && held.iter().any(excl)
                {
                    keep.push(h);
                }
            }
        }
        // Per variant, the holders this write would retire with every type parameter closed as
        // well: their loss is no missing bound's (decision 12610).
        let mut anyway: Vec<(usize, usize)> = Vec::new();
        if let Some(written) = written {
            // This code's closed type parameters (clause 12): what it borrows of one is a
            // place of that type, never a part inside a value of it.
            let closed = (self.idx).closed_params(&self.scope.tparams, self.scope.caps, |_| false);
            let all = (self.idx).closed_params(&self.scope.tparams, self.scope.caps, |_| true);
            // Parameters only another's `canon` bound opens: a holder only they make this write
            // retire gets a note naming the bound at its loss (`NodeFacts::lent_ties`).
            let lenders = (self.idx).lent_params(&self.scope.tparams, self.scope.caps, |_| false);
            let unlent: Vec<&str> = (closed.iter().copied())
                .chain(lenders.iter().map(|&(n, _)| n))
                .collect();
            let mut notes: Vec<(usize, Span, String)> = Vec::new();
            // A holder an earlier write retired holds the variant's dead generation: that loss
            // too is no bound's where this write would have made it whatever the bounds say.
            let dead: Vec<(usize, Option<usize>)> = (hit.iter())
                .map(|&v| (v, ctx.nodes.gens.get(&v).copied()))
                .collect();
            for (h, l) in ctx.locals.iter().enumerate() {
                if keep.contains(&h) {
                    continue;
                }
                let origins = flow.origins(h);
                let held: Vec<usize> = (dead.iter())
                    .filter(|(v, g)| origins.contains(v) || g.is_some_and(|g| origins.contains(&g)))
                    .map(|&(v, _)| v)
                    .collect();
                if held.is_empty() {
                    continue;
                }
                let live = hit.iter().any(|v| origins.contains(v));
                let (ty, keeps) = match l.kind {
                    LocalKind::Var(_) | LocalKind::SelfField { .. } | LocalKind::Pending => {
                        (l.ty().clone(), true)
                    }
                    LocalKind::Element => (
                        Ty::Borrow(Mutability::Shared, Box::new(l.ty().clone()), None),
                        true,
                    ),
                    _ => (l.ty().clone(), false),
                };
                // A holder no type keeps (a referent) loses the variant to any write; whether it
                // holds it whatever the bounds say is its type's: one holding a borrow only
                // inside a parameter's values (`Option<T>` holding `mk(n)`) holds it no more
                // once that parameter says `owned`.
                let lost = match (keeps, &ty) {
                    (true, _) => self.idx.may_borrow_into_shape(&ty, written, &all),
                    (false, Ty::Borrow(_, pointee, _)) => {
                        self.borrow_only_in_param(pointee).is_none()
                    }
                    (false, t) => self.borrow_only_in_param(t).is_none(),
                };
                if live && keeps && !self.idx.may_borrow_into_shape(&ty, written, &closed) {
                    keep.push(h);
                } else {
                    if live
                        && keeps
                        && !self.idx.may_borrow_into_shape(&ty, written, &unlent)
                        && let Some(&(tp, l)) = (lenders.iter())
                            .find(|(tp, _)| mentions(written, tp) || mentions(&ty, tp))
                    {
                        let note = format!(
                            "`{}`'s `canon` bound has `{}` lend its argument `{}`, which names \
                             `{tp}`, so a borrow may lie inside a `{tp}` this write moves \
                             (R-ShapeStable clause 12); use it before the write",
                            l.param, l.op, l.arg
                        );
                        notes.extend(held.iter().map(|&v| (v, l.span, note.clone())));
                    }
                    if lost {
                        anyway.extend(held.iter().map(|&v| (v, h)));
                    }
                }
            }
            for (v, span, note) in notes {
                ctx.nodes.lent_ties.entry(v).or_insert((span, note));
            }
        }
        let mut apart: Vec<(usize, usize)> = Vec::new();
        if written.is_none() {
            let closed = (self.idx).closed_params(&self.scope.tparams, self.scope.caps, |_| false);
            for &t in targets {
                let (Some(&v), Some(s)) = (ctx.nodes.variants.get(&t), ctx.stood_ty(t)) else {
                    continue;
                };
                let holders = (0..ctx.locals.len()).filter(|&h| {
                    let l = &ctx.locals[h];
                    matches!(
                        l.kind,
                        LocalKind::Var(_) | LocalKind::SelfField { .. } | LocalKind::Pending
                    ) && flow.origins(h).contains(&v)
                        && !self.idx.may_borrow_into_shape(l.ty(), s, &closed)
                });
                apart.extend(holders.map(|h| (v, h)));
            }
        }
        if !at.is_empty() || !past.is_empty() {
            let at = self.shape_spots(ctx, at);
            for &t in targets {
                let Some(&v) = ctx.nodes.variants.get(&t) else {
                    continue;
                };
                let holders = (0..ctx.locals.len())
                    .filter(|h| flow.origins(*h).contains(&v) && !keep.contains(h))
                    .filter(|&h| {
                        // Nothing else that `h` borrows lies where an `&mut` it holds lends.
                        let own = flow.reach(flow.origins(h));
                        let by: BTreeSet<usize> = past.intersection(&own).copied().collect();
                        let lands = ctx.lent_spots(past);
                        (ctx.borrowed_spots(flow, (h, t), &by)).is_some_and(|held| {
                            let held = self.shape_spots(ctx, &held);
                            let others = ctx.lent_spots(past.difference(&by));
                            let others = self.shape_spots(ctx, &others);
                            let there = |s: &loanstate::Spot| s.base.contains(&t);
                            let apart = |at: &[loanstate::Spot]| {
                                !at.iter().any(there) || loanstate::spots_apart(&held, at, Some(t))
                            };
                            held.iter().any(there)
                                && at.iter().chain(&lands).any(there)
                                && apart(&at)
                                && apart(&others)
                        })
                    });
                apart.extend(holders.map(|h| (v, h)));
            }
        }
        // A range of elements depends on the shape of the storage it lies in; one behind that
        // storage's `&mut`s changes no element (R-Disjoint clause 2).
        for &t in targets {
            if let Some(&v) = ctx.nodes.variants.get(&t) {
                let behind = (ctx.nodes.elements.keys().copied())
                    .filter(|&e| ctx.element_storage(e).all(|s| s != t));
                apart.extend(behind.map(|e| (v, e)));
            }
        }
        for v in hit {
            let n = keep.len();
            keep.extend(apart.iter().filter(|&&(w, _)| w == v).map(|&(_, h)| h));
            self.renew_node_but(ctx, flow, v, &keep);
            keep.truncate(n);
            let g = ctx.generation(v);
            let lost = anyway.iter().filter(|&&(w, _)| w == v);
            (ctx.nodes.retired_anyway).extend(lost.map(|&(_, h)| (g, h)));
        }
    }

    /// The places holding the shapes of `spots`, each of one node: a write to any field of a
    /// raw-holding struct may move its elements (R-ShapeStable clause 3), so a path ends above
    /// one, and where the types no longer say what it steps into.
    fn shape_spots(&self, ctx: &Ctx, spots: &[loanstate::Spot]) -> Vec<loanstate::Spot> {
        let cut = |x: usize, path: &[Step]| {
            let mut t = ctx.stood_ty(x).cloned();
            let whole = path.iter().position(|s| {
                match s {
                    Step::Deref => return false,
                    Step::Field(f) => {
                        let Some(Ty::Named(n, home, args)) = t.as_ref().map(strip_pointers) else {
                            return true;
                        };
                        if self.idx.raw_holding(n) {
                            return true;
                        }
                        t = self.idx.field_ty_at(n, home.as_deref(), args, f);
                    }
                    Step::Payload(v, k) => {
                        t = match t.as_ref().map(strip_pointers) {
                            Some(Ty::Named(n, _, args)) => self.idx.enum_decl(n).and_then(|e| {
                                let v = e.variants.iter().find(|x| x.name == **v)?;
                                let (ty, _) = v.fields.get(*k)?;
                                Some(ty.subst_ty(&subst_for(&e.tparams, args)))
                            }),
                            _ => None,
                        }
                    }
                    _ => return true,
                }
                false
            });
            path[..whole.unwrap_or(path.len())].to_vec()
        };
        (spots.iter())
            .flat_map(|s| s.base.iter().map(move |&x| (x, &s.path)))
            .map(|(x, path)| loanstate::Spot {
                base: BTreeSet::from([x]),
                path: cut(x, path),
            })
            .collect()
    }

    /// The `&mut` borrow local through which argument `a` writes, when what it points to holds
    /// no borrow (R-ShapeStable clause 9): `w` itself, or the root of a place reborrowed through
    /// it (`&mut *w`, `&mut (*w).f`).
    pub(super) fn own_writer(&self, ctx: &Ctx, a: &Expr) -> Option<usize> {
        match &a.kind {
            ExprKind::Var(_) => self.borrow_free_writer(ctx, ctx.var_local(a)?),
            ExprKind::Borrow(Mutability::Mut, place) => self.place_writer(ctx, place),
            _ => None,
        }
    }

    /// The `&mut` borrow local a write to `place` goes through (`*w`, `(*w).f…`), when what it
    /// points to holds no borrow, so the write stays inside its referent (R-ShapeStable
    /// clause 9).
    pub(super) fn place_writer(&self, ctx: &Ctx, place: &Expr) -> Option<usize> {
        let root = ctx.place_root_local(place)?;
        ctx.through_root_borrow(place, root).then_some(())?;
        self.borrow_free_writer(ctx, root)
    }

    fn borrow_free_writer(&self, ctx: &Ctx, w: usize) -> Option<usize> {
        match ctx.locals[w].ty() {
            Ty::Borrow(Mutability::Mut, t, _) if !self.carries_borrow(t) => Some(w),
            _ => None,
        }
    }

    /// R-ShapeStable: a value of type `ty` leaving this code unit (`what`) may not borrow into an
    /// enum payload (a variant node, which nothing outside would retire) nor through a
    /// non-unique path (the code given it would take it for unique).
    pub(super) fn shape_exit(
        &mut self,
        ctx: &Ctx,
        (ty, leaving): (&Ty, Leaving),
        reached: &BTreeSet<usize>,
        what: &str,
        span: Span,
    ) {
        if !self.carries_borrow(ty) {
            return;
        }
        let Some(&x) = (reached.iter()).find(|&&x| ctx.shape_node(x)) else {
            return;
        };
        if ctx.locals[x].kind == LocalKind::Shared {
            let msg = |r: &str| {
                format!(
                    "{what} borrows into an enum through a non-unique path (a `{r}`, or `shared` handler state): code given it could borrow into a payload that another alias replaces"
                )
            };
            self.err_surface(Rule::ShapeStable, span, msg("Ref[r]"), Some(msg("Ref<T>")));
            return;
        }
        let msg = format!(
            "{what} borrows into an enum payload of `{}`: no write outside this code would end it when the variant changes",
            ctx.locals[x].name
        );
        let held = match (leaving, ty) {
            (Leaving::Referent, Ty::Borrow(_, pointee, _)) => &**pointee,
            (Leaving::Referent | Leaving::Value, t) => t,
        };
        // A borrow only inside a type parameter's values is gone once that says `owned`.
        let owned = self.borrow_only_in_param(held);
        self.err_owned(
            (Rule::ShapeStable, span),
            msg,
            (Vec::new(), Blame::new()),
            owned,
        );
    }

    /// Node `id`'s storage starts a new generation: what borrows it borrows the dead earlier
    /// value. In an `on_abort` block the guard's log keeps it for its abort paths (`unwind`).
    pub(super) fn renew_node(&mut self, ctx: &mut Ctx, flow: &mut Flow, id: usize) {
        self.renew_node_but(ctx, flow, id, &[]);
    }

    /// `renew_node`, except for the holders in `keep`.
    pub(super) fn renew_node_but(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        id: usize,
        keep: &[usize],
    ) {
        let g = ctx.generation(id);
        flow.rename_but(&ctx.locals, id, g, keep);
    }

    /// The type of the place `path` below storage of type `ty`, through struct fields, boxes and
    /// payloads, a trailing unknown step being somewhere below the steps before it; `None` past
    /// any other.
    pub(super) fn ty_at_path(&self, ty: &Ty, path: &[Step]) -> Option<Ty> {
        let mut t = ty.clone();
        for s in path {
            match (s, &t) {
                (Step::Any, _) => break,
                (Step::Field(f), Ty::Named(n, home, args)) => {
                    t = self.idx.field_ty_at(n, home.as_deref(), args, f)?;
                }
                (Step::Deref, Ty::Boxed(_, u)) => t = (**u).clone(),
                (Step::Payload(v, i), Ty::Named(n, _, args)) => {
                    let e = self.idx.enum_decl(n)?;
                    let v = e.variants.iter().find(|x| *x.name == **v)?;
                    let (u, _) = v.fields.get(*i)?;
                    t = u.subst_ty(&subst_for(&e.tparams, args));
                }
                _ => return None,
            }
        }
        Some(t)
    }

    /// Whether an `&mut` of type `borrow` may point into what lies at `path` in storage of type
    /// `ty`: past a step no loan knows, into what the steps after it name in any of its parts
    /// (`?.n` of a struct `H { m: &mut Int, n: Int }` is no `H`).
    pub(super) fn may_write_at(&self, borrow: &Ty, ty: &Ty, path: &[Step]) -> bool {
        let Some(known) = self.ty_at_path(ty, path) else {
            return true;
        };
        if !self.idx.may_write_into(borrow, &known) {
            return false;
        }
        let last = path.iter().rposition(|s| *s == Step::Any);
        let Some(past) = last.map(|i| &path[i + 1..]).filter(|p| !p.is_empty()) else {
            return true;
        };
        let Some(parts) = self.idx.parts_seen(&known) else {
            return true;
        };
        let mut named = (parts.iter())
            .filter_map(|t| self.ty_at_path(t, past))
            .peekable();
        named.peek().is_none() || named.any(|t| self.idx.may_write_into(borrow, &t))
    }

    /// The borrows a value of `ty` holds directly, its borrow positions one level down: every
    /// `&` or `&mut` among its parts, and every part that borrows without being one, as
    /// `Index::carries_borrow` counts it: a region owner or a `Slots` table (of the
    /// capability instances behind them), a `fn` value and a `dyn` box marked `&` (what its
    /// captures borrow; an unmarked box holds no borrow, R-Dyn clause 3); through by-value
    /// fields and payloads (`seen` cuts a by-value recursion, which
    /// goes through a box or is W-Type's), boxes, arrays, slices, a `Mutex`'s payload and what
    /// a handle or raw pointer holds, never past a borrow or into a capture. A value read out
    /// of received storage depends on that position's stand-in, so a body that runs an owner's
    /// backing it was handed marks the parameter that brought it
    /// (`enters_backings`; hole 7279). A type parameter's value (its glue is the caller's,
    /// `destroys`), an answer and a continuation's frame are opaque. Appended to `out` in walk
    /// order; a type naming a declaration has its list kept per index (`Index::positions`).
    pub(super) fn borrow_positions(&self, ty: &Ty, out: &mut Vec<Ty>) {
        self.idx.positions(ty, out, |ty, out| {
            self.positions_walk(ty, &mut FxSet::default(), out)
        });
    }
    /// `borrow_positions`, walked: it reads the type, the declarations and whether the program
    /// is finite (`Index::finite`) alone.
    fn positions_walk(&self, ty: &Ty, seen: &mut FxSet<Ty>, out: &mut Vec<Ty>) {
        match ty {
            Ty::Dyn(_, _, DynHolds::Owned, _) => {}
            Ty::Borrow(..)
            | Ty::Owner(..)
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Fn(_)
            | Ty::Dyn(..) => out.push(ty.clone()),
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.positions_walk(t, seen, out),
            Ty::Named(n, home, args) => {
                if !seen.insert(self.idx.once(ty)) {
                    return;
                }
                for f in (self.idx.fields_homed(n, home.as_deref(), args)).unwrap_or_default() {
                    self.positions_walk(&f, seen, out);
                }
            }
            plain_ty!()
            | Ty::NewQueue
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Answer(_)
            | Ty::Param(_) => {}
        }
    }

    /// The type parameter of `ty` whose bound does not say `owned`, where `ty` holds no borrow
    /// position of its own: a value of `ty` holds a borrow only inside a value of it. `None`
    /// where two such parameters appear: `owned` on either alone leaves the other's borrows.
    pub(super) fn borrow_only_in_param(&self, ty: &Ty) -> Option<(String, Span)> {
        let mut positions = Vec::new();
        self.borrow_positions(ty, &mut positions);
        if !positions.is_empty() {
            return None;
        }
        let mut params = Vec::new();
        tywalk::ty_params(ty, &mut params);
        let mut unowned = (params.iter())
            .filter_map(|p| tp_lookup(self.scope.tparams.tps(), p))
            .filter(|tp| !tp.bound.owned);
        let tp = unowned.next()?;
        unowned
            .all(|o| o.name == tp.name)
            .then(|| (tp.name.clone(), tp.span))
    }
}

/// Whether a `fn` or `dyn` type inside `ty` (a boxed closure field's) names region `r` in its
/// parameters or result: where `&[T]` in a closure's signature names `_` (W-Name's message).
fn closure_names(ty: &Ty, r: &str) -> bool {
    match ty {
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
            let mut rs = Vec::new();
            (f.params.iter().chain([&f.ret])).for_each(|p| p.regions(&mut rs));
            rs.iter().any(|x| x == r)
        }
        t => t.children().any(|c| closure_names(c, r)),
    }
}

impl Ctx {
    /// The region `self`'s owner field binds where `finally` or drop glue decomposes `self`
    /// (`own_self_fields`): the struct's `home`, or a handler instance's `_`.
    pub(super) fn self_home(&self) -> Option<&RegionId> {
        let fields = self.self_fields.as_ref()?;
        fields
            .iter()
            .find_map(|(_, id)| self.locals[id].region.as_ref())
    }

    /// The region of node `id` where it stands for a home a value inside a received one owns: a
    /// store there would reach the caller's other holders of it (an `Arc`'s clones) unseen.
    pub(super) fn received_home(&self, id: usize) -> Option<&str> {
        let l = &self.locals[id];
        (l.region.as_ref())
            .filter(|_| l.kind == LocalKind::Home)
            .map(RegionId::name)
    }

    /// Whether node `id` binds a region (`region_binder`): it names one and is no borrow of
    /// an owner (an instance node's type only marks what it writes),
    /// nor a closure's copy of one that had handed it on.
    pub(super) fn is_region_binder(&self, id: usize) -> bool {
        let l = &self.locals[id];
        l.region.is_some()
            && !l.handed_on
            && (l.kind == LocalKind::Instance || !matches!(l.ty(), Ty::Borrow(..)))
    }

    /// The variant nodes of the storage `origins` reach through their borrows (R-ShapeStable
    /// clauses 6–7): a value leaving its code unit may reach them where it may borrow from a
    /// parameter whose argument holds those origins, since each caller ties it to its own.
    pub(super) fn reach_shapes(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        (flow.reach(origins).iter())
            .filter_map(|s| self.nodes.variants.get(s).copied())
            .collect()
    }

    /// `own` and what it reaches through the borrows it holds (R-ShapeStable clause 7), never
    /// a clause's frame, which every borrow parameter's referent depends on.
    pub(super) fn storage_reach(&self, flow: &Flow, own: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut out = flow.reach(own);
        out.retain(|s| own.contains(s) || self.locals[*s].kind != LocalKind::Frame);
        out
    }
}

impl Ctx {
    /// The binder of the region whose identity is `r`: an owner local (or a local holding its
    /// home's owner, R-Home clause 15), or the instance node of the user allocator or
    /// pool-holding handler that introduced it. Identities are unique per code unit and a move
    /// hands one only to a later local, so the last local with it is its binder, or was: a
    /// binder whose scope has ended is still found, unowned, and the region has ended. A
    /// parameter borrowing an owner names its region but binds nothing: the region is its
    /// caller's.
    pub(super) fn region_binder(&self, r: &str) -> Option<usize> {
        self.last_region_local(r, |id| self.is_region_binder(id))
    }

    /// Adds to `out` what region `r` came to depend on: the origins of every local that bound
    /// it. A store adds to the binder of its own path, and past a join another path's may be the
    /// last. The node of a received home (`received_home`) gains nothing.
    pub(super) fn region_gains(&self, flow: &Flow, r: &str, out: &mut BTreeSet<usize>) {
        self.last_region_local(r, |id| {
            let l = &self.locals[id];
            let borrows = l.kind != LocalKind::Instance && matches!(l.ty(), Ty::Borrow(..));
            if !borrows && l.kind != LocalKind::Home {
                out.extend(flow.origins(id).iter().copied());
            }
            false
        });
    }

    /// The nodes that hold region `r`'s storage here (R-Held clause 5, "the regions they
    /// name"): its binder, else what a borrow of its owner this code received points to (`a:
    /// &Arena`, the caller's owner, which `inside(a)` names); none for a region this code binds
    /// nowhere (a region parameter, `_`, `heap`).
    pub(super) fn region_nodes(&self, flow: &Flow, r: &str) -> BTreeSet<usize> {
        if let Some(b) = self.region_binder(r) {
            return BTreeSet::from([b]);
        }
        let lent = |id: usize| matches!(self.locals[id].ty(), Ty::Borrow(..));
        (self.last_region_local(r, lent)).map_or_else(BTreeSet::new, |id| flow.origins(id).clone())
    }

    /// The region identity the owner value `name` denotes here (a value, not a written region:
    /// written regions resolve through `region_id`): a local that is or borrows an owner. An
    /// owned struct's local binds its home (R-Home clause 15) but is no owner: its owner field
    /// is, so `with c { … }` of it is W-Name, as of any other non-owner.
    pub(super) fn owner_region(&self, name: &str) -> Option<String> {
        match self.lookup(name)? {
            Binding::Local(id) if binds_region(self.locals[*id].ty()) => self.locals[*id]
                .region
                .as_ref()
                .map(|r| r.name().to_string()),
            Binding::Local(_) | Binding::Cap(_) | Binding::Region(_) => None,
        }
    }

    /// The `Shared` node of this code unit.
    pub(super) fn shared_node(&mut self) -> usize {
        if let Some(s) = self.nodes.shared {
            return s;
        }
        let s = self.locals.len();
        let l = LocalInfo::node("", LocalKind::Shared, OUTER);
        self.locals.push(l);
        self.nodes.shared = Some(s);
        s
    }

    /// The node standing for the current variant of storage `s`, which a payload borrow into
    /// it depends on.
    pub(super) fn variant_node(&mut self, s: usize) -> usize {
        if let Some(&v) = self.nodes.variants.get(&s) {
            return v;
        }
        let v = self.locals.len();
        let l = &self.locals[s];
        let vl = LocalInfo::node(l.label(), LocalKind::Variant, l.level);
        self.locals.push(vl);
        self.nodes.variants.insert(s, v);
        v
    }
}

/// What leaves a code unit at an R-ShapeStable check (`Checker::shape_exit`): a value of its
/// type, or what is stored through a parameter of that type, into its referent.
#[derive(Clone, Copy)]
pub(super) enum Leaving {
    Value,
    Referent,
}
