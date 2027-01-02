//! Destruction: drop rows, drop glue instances, `self` fields and `on_abort` guards.

use std::sync::Arc;

use super::droprow::*;
use super::droprow::{Blame, Supply};
use super::*;
use calls::call_eff;

/// The glue of what a value in region `h` holds: its `home`, where it names the holder's, is `h`.
fn rehome_glue(glue: &mut [Glue<'_>], h: &str) {
    let at = |r: &str| {
        if r == HOME {
            h.to_string()
        } else {
            r.to_string()
        }
    };
    for g in glue {
        if g.home.as_deref() == Some(HOME) {
            g.home = Some(h.into());
        }
        g.args = g.args.iter().map(|t| t.map_regions(&at)).collect();
    }
}

/// `t`, a part of a value whose home is `home`, in that home: what its fields name `home` is
/// the value's own region.
fn at_home<'t>(t: Cow<'t, Ty>, home: Option<&str>) -> Cow<'t, Ty> {
    match home {
        Some(h) if h != HOME => Cow::Owned(t.subst_region(HOME, h)),
        _ => t,
    }
}

/// R-TypeBound clause 11's diagnostic: destroying `arg` at a type parameter runs glue `g`,
/// which may do `act` (`Acts::beyond` the pool's view), though nothing `by` supplies may.
pub(super) fn unseen_msg(arg: &Ty, g: &str, act: Acts, by: &str) -> String {
    format!(
        "destroying `{arg}` runs the drop glue of `{g}`, which may {}, and no capability {by} supplies may: code destroying a value of a type parameter sees of its glue only what those capabilities do",
        act.describe()
    )
}

impl<'p> Checker<'p> {
    /// R-DropRow, type level. Stored callbacks add their capture sets at the value level.
    pub(super) fn drop_row(&mut self, ty: &Ty) -> DropRow<'p> {
        self.walked_drop_row(ty)
    }

    /// `drop_row_in` at the root `ty`, kept in the view (`View::keep_drop_row`) when its walk
    /// allows; a kept row's use makes the reads its walk would make again: each glue's regions,
    /// now cached. A type with no arguments other than a named one costs no walk and is not
    /// kept.
    fn walked_drop_row(&mut self, ty: &Ty) -> DropRow<'p> {
        let keep = matches!(ty, Ty::Named(..)) || ty.args().next().is_some();
        if keep && let Some(dr) = self.view.drop_row(ty) {
            return dr;
        }
        let outer = self.drop_walk.replace(Vec::new());
        let dr = self.drop_row_in(ty, self.idx.walk().top());
        if let Some(glue) = std::mem::replace(&mut self.drop_walk, outer)
            && keep
        {
            self.view.keep_drop_row(ty.clone(), dr.clone(), glue);
        }
        dr
    }

    /// What the glue destroying a value of `ty` may run by the divergence call graph
    /// (`Index::glue_of`): its divergence and ambient atoms, charged where it runs, as a call's
    /// callee's are (R-NoAmbient).
    pub(super) fn glue_reach(&mut self, ty: &Ty) -> Reach {
        let glue = self.idx.glue_of(ty);
        (glue.0.iter()).fold(Reach::default(), |r, n| {
            r.join(self.unit_reach(self.idx.drop_unit(n)))
        })
    }

    /// Instantiating `tparams` with `args` for code that destroys values of `destroys` (its
    /// summary's) destroys the arguments here: what their glue may run is charged here
    /// (`glue_reach`), and the type parameters of this code in them are destroyed in turn
    /// (R-TypeBound clause 9).
    pub(super) fn destroyed_instances(
        &mut self,
        ctx: &mut Ctx,
        (tparams, args): (&[TypeParam], &[Ty]),
        destroys: &BTreeSet<String>,
    ) -> Reach {
        let mut reach = Reach::default();
        for (tp, t) in TypeParam::types(tparams).zip(args) {
            if destroys.contains(&tp.name) {
                // What destroying a `t` here would destroy (`check_release`): its drop row's
                // type parameters and those its glue reaches behind raw storage, so a callee
                // destroying an `&T` or a `forget` iterator over `T`s destroys no `T`
                // (R-TypeBound clause 9).
                let dr = self.drop_row(t);
                let glued = self.idx.glue_of(&self.reflect.owners(t));
                ctx.destroyed_tparams
                    .extend(dr.params.iter().chain(&glued.1).cloned());
                reach = reach.join(self.glue_reach(t));
            }
        }
        reach
    }

    /// The type parameters whose values destroying one of type `t` destroys, as
    /// `destroyed_instances` reads them.
    pub(super) fn destroyed_within(&mut self, t: &Ty) -> BTreeSet<String> {
        let dr = self.drop_row(t);
        let glued = self.idx.glue_of(&self.reflect.owners(t));
        dr.params.iter().chain(&glued.1).cloned().collect()
    }

    fn drop_row_in(&mut self, ty: &Ty, seen: Seen<'_>) -> DropRow<'p> {
        let mut out = DropRow::default();
        match ty {
            // A field binder is part of its owner (W-FieldLoop clause 2): destroying one is
            // within what destroying the whole does, the owner's type parameter destroyed. The
            // owner is read outside every binder, so one shadowing the type parameter it ranges
            // over (`for f in fields<f>()`) is not its own owner.
            Ty::Param(n) if self.reflect.field_owner(n).is_some() => {
                self.drop_walk = None;
                let of = self.reflect.owners(ty);
                let binders = std::mem::take(&mut self.reflect);
                out.join(self.drop_row_in(&of, seen));
                self.reflect = binders;
            }
            Ty::Param(n) => {
                self.drop_walk = None;
                out.params.insert(n.clone());
                let Some(tp) = tp_lookup(self.scope.tparams.tps(), n) else {
                    return out;
                };
                for (cap_name, _) in tp.bound.drops.iter().flatten() {
                    let Some(cp) = self.scope.caps.iter().find(|c| c.name == *cap_name) else {
                        continue;
                    };
                    if self.idx.role(&cp.effect).frees() {
                        let r = cp.region.as_deref().unwrap_or(AMBIENT);
                        let r = (self.scope.rparam_ids.get(r).cloned())
                            .unwrap_or_else(|| r.to_string());
                        out.frees.insert(r);
                    } else {
                        let args = self.cap_param_args(cp, &[]);
                        out.atoms.insert(EffAtom::instance(&cp.effect, &args));
                    }
                }
            }
            Ty::Named(n, home, args) => {
                let key = self.idx.seen_key(n, home.as_deref(), args);
                return seen.visit(Query::DropRow, ty, key, out, || {
                    let mut out = DropRow::default();
                    let mut own = None;
                    // What a homed value holds is in its home: substituted before the walk
                    // enters it, so each type it enters names the regions it is in, and its
                    // row is the type's wherever the walk meets it (`Seen::visit`).
                    let home_of = home.as_deref();
                    if let Some(s) = self.idx.struct_decl(n) {
                        let inst = Instance::new(&s.tparams, args);
                        if let Some(d) = &s.drop {
                            out.atoms.extend((d.caps.iter()).map(|c| {
                                EffAtom::instance(&c.effect, &self.cap_param_args(c, inst.sub()))
                            }));
                            let (gets, puts) = self.drop_body_regions(s, d);
                            // A glue still being checked gave none of its regions yet.
                            if self.view.glue_made(&s.name) {
                                self.drop_walk.iter_mut().for_each(|r| r.push(s));
                            } else {
                                self.drop_walk = None;
                            }
                            out.gets.extend(gets);
                            // The glue is checked once, generic in the struct's parameters: what
                            // it writes behind one is what this type's argument reaches.
                            for p in puts {
                                match p {
                                    Storage::Param(t) => {
                                        out.puts.extend(self.param_storage(inst.sub(), &t));
                                    }
                                    Storage::Region(_) | Storage::Allocator(_) => {
                                        out.puts.insert(p);
                                    }
                                }
                            }
                            own = Some(Glue {
                                s,
                                home: home.clone(),
                                args: args.clone(),
                            });
                        }
                        for f in &s.fields {
                            out.join(self.drop_row_in(&at_home(inst.field(&f.ty), home_of), seen));
                        }
                        // Its glue may destroy values of its type arguments that it holds in
                        // raw storage no field names (`Buf<T>`'s elements, `glue_of`): the
                        // region storage their glue writes through their handles is written
                        // where this value is destroyed (R-Spawn clause 13).
                        if s.drop.is_some() {
                            for a in args.iter().filter(|a| !matches!(a, Ty::Param(_))) {
                                out.puts.extend(self.drop_row_in(a, seen).puts);
                            }
                        }
                    } else if let Some(e) = self.idx.enum_decl(n) {
                        let inst = Instance::new(&e.tparams, args);
                        for (ty, _) in e.variants.iter().flat_map(|v| &v.fields) {
                            out.join(self.drop_row_in(&at_home(inst.field(ty), home_of), seen));
                        }
                    }
                    // The glue's `home` atoms, and the `home` of the glue of what the value
                    // holds, are this value's home region.
                    if let Some(h) = home {
                        let rehome = |set: &mut BTreeSet<String>| {
                            if set.remove(HOME) {
                                set.insert(h.to_string());
                            }
                        };
                        rehome(&mut out.gets);
                        rehome(&mut out.frees);
                        if out.puts.iter().any(|s| s.region() == Some(HOME)) {
                            let rehomed = |s: Storage| match s.region() {
                                Some(HOME) => s.map_region(|_| h.to_string()),
                                _ => s,
                            };
                            out.puts = std::mem::take(&mut out.puts)
                                .into_iter()
                                .map(rehomed)
                                .collect();
                        }
                        rehome_glue(&mut out.glue, h);
                    }
                    if let Some(g) = own {
                        out.glue.insert(0, g);
                    }
                    out
                });
            }
            // `droprow(Rc[r] T) = {free⟨r⟩} ∪ droprow(T)`: any destroy may be the last (decision 399).
            Ty::Boxed(r, t) | Ty::Rc(_, r, t) => {
                out.frees.insert(r.clone());
                out.join(self.drop_row_in(t, seen));
            }
            // A `dyn` box frees its environment, and the boxes it captured, in its region (R-Dyn);
            // its type names none of its captures, so what they borrow counts as seen.
            Ty::Dyn(r, ..) => {
                out.frees.insert(r.clone());
                out.unseen = true;
            }
            // The `with`'s body type, which a clause cannot see (R-Clause clause 9).
            Ty::Answer(_) => out.unseen = true,
            // `droprow(Array[n] T) = droprow(T)`: the glue runs once per element (R-Array).
            Ty::Mutex(t) | Ty::Array(_, t) => out.join(self.drop_row_in(t, seen)),
            // Releasing a tracked owner runs the glue of what it lists; storage in its own
            // region (`home` there) goes with the region.
            Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) => {
                for t in ts {
                    let mut r = self.drop_row_in(t, seen);
                    r.gets.remove(HOME);
                    r.puts.retain(|s| s.region() != Some(HOME));
                    r.frees.remove(HOME);
                    out.join(r);
                }
            }
            plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_) => {}
        }
        out
    }

    /// Ghost atoms a struct's own drop glue performs, typed with the declared kinds of its
    /// capabilities, and the regions whose storage it writes. A muted ghost check: diagnostics
    /// and instances come from the real drop glue instance at each `destroy`, never from here.
    pub(super) fn drop_body_regions(&mut self, s: &'p StructDecl, d: &'p DropDecl) -> GlueRegions {
        // The memo holds ghost calls' `get` atoms, which grow with the instances checked: a
        // reader is checked again when they do (`Driver::publish`). Every use is a read.
        if let Some(g) = self.view.glue(&s.name) {
            return g.unwrap_or_default();
        }
        self.note_quiet(view::QuietRead::GlueStart(&s.name));
        self.view.glue_start(&s.name);
        let kept = super::facts::kept_tparams(&self.idx, &d.caps, &s.tparams);
        let glue_scope = UnitScope::glue_scope(s, d, &kept);
        let saved = std::mem::replace(&mut self.scope, glue_scope);
        let caps = (d.caps.iter())
            .map(|c| {
                let mut sig = self.effect_sig(&c.effect, self.cap_param_args(c, &[]));
                if self.idx.carries_region(&c.effect) {
                    let r = c.region.as_deref().unwrap_or(AMBIENT);
                    sig.region = Some(r.into());
                }
                (c.name.clone(), sig)
            })
            .collect();
        let (mut ctx, mut flow) = self.new_ctx(caps);
        ctx.self_ty = Some(self.glue_self_ty(s));
        // The ghost check's destructions are others, at other sites (`glue_checks`).
        let checked = std::mem::take(&mut self.glue_checked);
        self.mute += 1;
        let eff = self.check_block(&mut ctx, &mut flow, &d.body).eff;
        self.mute -= 1;
        self.glue_checked = checked;
        self.scope = saved;
        let out = (eff.gets, ctx.region_writes);
        self.view.glue_end(&s.name, out.clone());
        out
    }

    pub(super) fn check_destroy(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: Option<&[CapArg]>,
        var: &str,
        span: Span,
    ) -> ExprInfo {
        let Some((id, ty)) = self.owned_local(ctx, flow, var, span) else {
            return ExprInfo::of(Ty::Unit);
        };
        // No borrow the value holds is used unless the release's glue sees it.
        let sees = {
            let dr = self.drop_row(&ty);
            self.release_sees_borrows(&dr)
        };
        self.release_deps(ctx, flow, id, sees, span);
        // R-Escape clause 4: a value holding a loan of its own storage (`s.b = &s.a`) is moved
        // into its glue, which would read the place it was moved out of (decision 12631). In a
        // surface program this `destroy` is the scope end, `break`, `return`, assignment or
        // abort that ends the value: `HERE` quotes it.
        if sees
            && flow.reach(flow.origins(id)).contains(&id)
            && let Some(glue) = self.glue_seeing(&ty)
        {
            let msg = format!(
                "`{HERE}` ends `{var}` and runs {glue} on its value, moved out of `{var}`, but `{var}` may hold a borrow of its own storage, directly or through what it borrows, which that glue could read where `{var}` was: borrow a value declared outside `{var}`, which outlives it, or hold a handle (`Ref`, `Rc`) and read through it in code, not in glue"
            );
            self.err(Rule::Escape, span, msg);
        }
        let origins = flow.origins(id).clone();
        self.consume_local(ctx, flow, id);
        self.destroy_here(
            ctx,
            flow,
            caps,
            (&ty, origins),
            (var, "this use of its owner"),
            span,
        )
    }

    /// R-Loan clause 1 [from Rust's drop check, RFC 1238, RFC 1327]: whether releasing a value
    /// whose drop row is `dr` uses the borrows it holds, which only code that can see them
    /// does: the glue its type names that can (`glue_sees_borrows`), and glue whose type is
    /// unseen (a type parameter's, a `dyn` box's environment, the answer type's: R-Unseen).
    /// Releasing storage alone (a box, an `Rc`, a `Mutex`, an array, a `forget` struct, of a
    /// type with no such glue) reads no borrow.
    pub(super) fn release_sees_borrows(&self, dr: &DropRow<'_>) -> bool {
        self.glue_sees_borrows(dr) || dr.unseen || !dr.params.is_empty()
    }

    /// Whether the glue drop row `dr` names can see a borrow the value holds, and so write
    /// through its `&mut`s: a `drop` body of a struct holding one (in a field, at any depth).
    /// A type parameter's glue is charged where the code is instantiated (R-NoAmbient), what it
    /// writes there.
    pub(super) fn glue_sees_borrows(&self, dr: &DropRow<'_>) -> bool {
        dr.glue.iter().any(|g| self.glue_holds_borrow(g))
    }

    /// Whether the struct glue `g` runs on holds a borrow, which its `drop` body can see.
    fn glue_holds_borrow(&self, g: &Glue<'_>) -> bool {
        let ty = Ty::Named(g.s.name.as_str().into(), g.home.clone(), g.args.clone());
        self.carries_borrow(&ty)
    }

    /// The glue releasing a value of type `t` runs that can see a borrow it holds (R-Loan
    /// clause 1's drop check, `release_sees_borrows`), as a message names it; none when none
    /// can, as for a type with no glue or none holding a borrow.
    pub(super) fn glue_seeing(&mut self, t: &Ty) -> Option<String> {
        let dr = self.drop_row(t);
        if !self.release_sees_borrows(&dr) {
            return None;
        }
        let named: Vec<String> = (dr.glue.iter())
            .filter(|g| self.glue_holds_borrow(g))
            .map(|g| format!("`{}`", g.s.name))
            .collect();
        Some(match named.is_empty() {
            true => "drop glue this code cannot see (a type parameter's or a `dyn` box's)".into(),
            false => format!("the drop glue of {}", named.join(", ")),
        })
    }

    /// The one destruction of a value of type `ty` holding `origins` at the current point (`var`
    /// names it): `destroy x`, and an op's own operand where it aborts (R-Edge clause 11).
    /// Releasing an owner it is or holds gives its storage back through its backings there
    /// (R-Owner clause 5; `how` names the use), then its glue runs (`check_destroy_value`). A
    /// value of a type parameter's type may be one where the code is instantiated: what it
    /// reaches is marked (`Marks::backed`), so a handler's facts say its clauses or `finally`
    /// enter the backing of the field it came from; a callee's `destroys` already says so of its
    /// type parameters (decision 715).
    pub(super) fn destroy_here(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: Option<&[CapArg]>,
        (ty, origins): (&Ty, BTreeSet<usize>),
        (var, how): (&str, &str),
        span: Span,
    ) -> ExprInfo {
        let released = match self.idx.carry(ty).released() {
            true => {
                let here = (self.at.map(Point::At), span);
                self.enter_backings(ctx, flow, &origins, here, (Role::Free, Some(ty)), how)
            }
            false => Eff::default(),
        };
        let mut info = self.check_destroy_value(ctx, flow, caps, ty, origins, var, span);
        info.eff.join(released);
        info
    }

    /// Destroys a value of type `ty` whose origins are `origins` (named `var` in messages):
    /// `destroy[caps] x`, and `destroy_raw[caps](p)` on a slot's value.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_destroy_value(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: Option<&[CapArg]>,
        ty: &Ty,
        origins: BTreeSet<usize>,
        var: &str,
        span: Span,
    ) -> ExprInfo {
        self.check_release(ctx, flow, caps, (ty, origins), (var, None), span)
    }

    /// `check_destroy_value`, its messages naming the destruction `what` where it is given
    /// (`unbox` releasing a block whose payload it moved out).
    pub(super) fn check_release(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: Option<&[CapArg]>,
        (ty, origins): (&Ty, BTreeSet<usize>),
        (var, what): (&str, Option<&str>),
        span: Span,
    ) -> ExprInfo {
        // The `with`'s body type is unknown to a clause: its glue may perform anything unless
        // the answer bound makes it quiet. Not an early return, so a linear `R` reports both.
        if let Ty::Answer(k) = ty
            && !k.quiet
        {
            self.err_blamed(
                Rule::DropRow,
                span,
                format!("destroying `{var}: R` runs the drop glue of the `with`'s body type, which may perform anything"),
                Vec::new(),
                vec![answer_cause(ty, IfaceStep::AnswerQuiet)],
            );
        }
        if self.is_linear(ty) {
            self.err_blamed(
                Rule::Linear,
                span,
                format!("linear `{ty}` has no destructor; consume it with one of its consuming functions"),
                Vec::new(),
                vec![answer_cause(ty, IfaceStep::AnswerDestruct)],
            );
            return ExprInfo::of(Ty::Unit);
        }
        let tracked = matches!(ty, Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..));
        let what = match what {
            Some(w) => w.to_string(),
            None if tracked => format!("releasing `{var}`"),
            None => format!("destroying `{var}: {ty}`"),
        };
        // A tracked region's release runs the glue of every value stored with `alloc_ref`: its
        // type lists them.
        let mut dr = DropRow::default();
        if let Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) = ty {
            for t in ts {
                dr.join(self.drop_row(t));
            }
            // Storage in the released region goes with the region (R-Owner).
            dr.frees.remove(HOME);
            // The stored values' `home` is the released region.
            if let Some(r) = ctx.owner_region(var) {
                rehome_glue(&mut dr.glue, &r);
            }
        } else {
            dr = self.drop_row(ty);
        }
        // The glue writes region storage through the handles the value holds, and, where it
        // can see them, through the `&mut`s it holds, or the values a released owner
        // holds, what they point to: beside what runs beside it (R-Spawn), and ending the loans
        // of what it writes (R-Loan clause 15).
        let written = self.glue_writes(ctx, flow, (&dr, ty, &origins), span);
        // A `drop` is handed the value: it may release an owner the value holds while it uses
        // what the value holds beside it (R-Spawn clause 26).
        if !dr.glue.is_empty() {
            let held = match ty {
                Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) => &ts[..],
                _ => std::slice::from_ref(ty),
            };
            for t in held {
                let value = (std::slice::from_ref(t), std::slice::from_ref(&origins));
                let who = |_: usize| format!("`{var}`");
                self.owners_handed(ctx, flow, (value.0, value.1, &who), (&[], &[], false), span);
            }
        }
        if self.glue_sees_borrows(&dr) {
            let cause = || format!("{what}, whose drop glue writes it");
            let none = BTreeSet::new();
            let own = (&origins, &written, &none);
            self.writer_ends_loans(ctx, flow, own, cause, span);
        }
        let supplied = match caps.map(|c| self.resolve_caps(ctx, flow, c)) {
            Some(None) => return ExprInfo::of(Ty::Unit),
            got => got.flatten(),
        };
        // Every capability the destruction needs is looked up in `caps` first, then in scope
        // (R-DropRow clause 9): the order a `drops` bound's capabilities are found in.
        let written = (caps.unwrap_or(&[]).iter().zip(supplied.iter().flatten())).map(|(a, c)| {
            match &a.kind {
                CapArgKind::Name(n) | CapArgKind::Region(n, _) => (n.as_str(), c),
            }
        });
        self.note_destroyed(ctx, &dr, None);
        // So is each one the glue reaches behind a type argument's raw storage (`Buf<T>`'s
        // elements), which the drop row does not list (`glue_of`).
        let glue = self.idx.glue_of(&self.reflect.owners(ty));
        ctx.destroyed_tparams.extend(glue.1.iter().cloned());
        let scope = ctx.caps();
        let order: Vec<(&str, &CapInfo)> = written.chain(scope).collect();
        let n_written = caps.map_or(0, <[CapArg]>::len);
        let mut param_used = Vec::new();
        let mut bound = Vec::new();
        for pname in &dr.params {
            let Some(tp) = tp_lookup(self.scope.tparams.tps(), pname).cloned() else {
                continue;
            };
            if let Some(ds) = &tp.bound.drops {
                for (cname, _) in ds {
                    let named = |(n, _): &&(&str, &CapInfo)| *n == cname.as_str();
                    let c = match order[..n_written].iter().find(named) {
                        Some((_, c)) => Some(*c),
                        None => ctx.drops_bound_cap(cname),
                    };
                    match c {
                        Some(c) => {
                            bound.push((pname.clone(), cname.clone(), c.uid));
                            param_used.push(c.clone());
                        }
                        None => self.err(
                            Rule::DropRow,
                            span,
                            format!(
                                "{what} destroys `{pname}`, whose `drops` bound includes `{cname}`, which is not supplied"
                            ),
                        ),
                    }
                }
            }
        }
        // The call checked destroying the argument against the `drops` capabilities themselves
        // (R-TypeBound clause 7), but its glue and box reclaim take, per instance up to regions,
        // the first in `caps`, then in scope (`glue_cap`, `supply_frees`): none the bound does
        // not name may come before one it names (R-DropRow clause 14).
        let mut shadowed = Vec::new();
        for (pname, cname, uid) in &bound {
            let Some(at) = order.iter().position(|(_, c)| c.uid == *uid) else {
                continue;
            };
            let c = &order[at].1.sig;
            let first = order[..at].iter().position(|(_, b)| {
                !bound.iter().any(|(_, _, u)| *u == b.uid)
                    && self.idx.shares_effect(&b.sig.effect, &c.effect)
                    && (b.sig.effect != c.effect || Ty::same_up_to_regions(&b.sig.args, &c.args))
            });
            if let Some(i) = first {
                let bname = order[i].0;
                let place = if i < n_written {
                    "comes first in the `destroy`'s capabilities"
                } else {
                    "is innermost in scope"
                };
                shadowed.push(format!(
                    "{what} destroys `{pname}`, whose `drops` bound includes `{cname}`, but `{bname}` would serve that destruction in its place: it {place} and the bound does not name it"
                ));
            }
        }
        for msg in shadowed {
            self.err(Rule::DropRow, span, msg);
        }
        for c in &param_used {
            // An `Alloc` in a `drops` bound gives the destruction only its `free`
            // (`drops_supply`, `Alloc : Free`), whose edges are the ones charged here, so a
            // fallible allocator still serves an abort-safe `buf_push`.
            let free_view;
            let c = if c.sig.role.allocator() {
                free_view = self.view_as(c, Role::Free.effect());
                &free_view
            } else {
                c
            };
            if c.sig.edges(false).a {
                let why = c.kinds_cause(None, ONLY_A, false);
                self.err_blamed(
                    Rule::DropRow,
                    span,
                    format!(
                        "{what} supplies `{}` to `drops`, whose bound admits an A edge; drop glue cannot unwind",
                        c.sig.key()
                    ),
                    Vec::new(),
                    vec![why],
                );
            }
        }
        // A region a `drops` bound's `Free` serves is that capability's to free.
        dr.frees.retain(|r| {
            !param_used
                .iter()
                .any(|c| c.sig.role.frees() && c.sig.region.as_deref() == Some(r.as_str()))
        });
        let site = Supply::Site(supplied.as_deref().unwrap_or(&[]));
        let blame = Blame {
            rule: Rule::DropRow,
            at: span,
            what: &what,
            by: None,
        };
        let frees = self.supply_frees(Some(ctx), &dr.frees, site, blame);
        let mut eff = call_eff(&frees, None, Reach::default(), None);
        let reach = self.glue_reach(ty);
        let glue = self.supply_glue(Some(ctx), &dr.glue, site, blame);
        // The glue at a type parameter is unseen: this point does what its pool may (R-Unseen).
        let mut here = Eff::default();
        Unseen::Glue(&param_used).run(&mut here);
        let used = || (glue.runs.iter().flat_map(|(_, got)| got)).chain(&param_used);
        // The glue performs through these capabilities, and a box's reclaim through its
        // `Free`s: their instances must still be alive, and their clauses write here what they
        // write at a perform (`enter_op`; R-Spawn clause 13).
        for c in used() {
            self.cap_use(ctx, flow, c, &c.sig.key(), span);
        }
        for c in used().chain(&frees) {
            if c.level != OPAQUE
                && let Some(h) = c.node
            {
                self.run_writes(ctx, flow, h, Some((&[], None)), span);
            }
        }
        let resolved = used().chain(&frees).map(|c| c.uid);
        self.stale_use(ctx, flow, resolved.collect::<Vec<_>>(), span, &what);
        // Each glue pauses as its summary says; one at a type parameter, by all its pool may do.
        for (sum, got) in &glue.runs {
            here.join(call_eff(got, Some(sum), Reach::default(), ctx.shield));
        }
        here.join(call_eff(&param_used, None, reach, ctx.shield));
        here.clear_aborts();
        let pauses = here.takes.iter().filter(|t| t.susp);
        self.record_way(pauses, span, &eff::Taking::Drop(ty));
        let given = [origins.clone()];
        let at = (span, what.as_str());
        self.glue_point(ctx, flow, glue, (&mut here, &eff), (ty, &origins), at);
        // The glue holds the value it destroys wherever it may move the task (R-Migrate clause
        // 2: pending cleanup; decision 3723).
        // A counted handle's last release has let go of the handle before its payload's glue
        // runs, so what is held there is the payload.
        let mark = ctx.pending.len();
        if here.migrates() || here.schedules() {
            let held_ty = match ty {
                Ty::Rc(_, _, t) => (**t).clone(),
                _ => ty.clone(),
            };
            let held = ExprInfo::of(held_ty).with_origins(origins);
            // Unquoted: the name goes inside a quote with its type (`<the destroyed t>: T`).
            ctx.hold(flow, &held, || format!("the destroyed {var}"), span);
        }
        let met = edges::Borrower::untyped(flow, &given);
        self.point_check(ctx, flow, (&here, &met), span, &what);
        ctx.release(flow, mark);
        eff.join(here);
        ExprInfo::new(Ty::Unit, eff)
    }

    /// What glue a point runs, and sees, does there (`glue`, from its summaries), as a callee's
    /// summary does at a call: it reaches a scheduling point (R-Loan clause 7) and holds receiver
    /// loans there, holds loans on the capabilities supplied to it, and moves the task (R-Migrate
    /// clause 5), joined into `here`. What the point enters, `here` and `beside` (a box's
    /// reclaim), is checked against what is live and pending, the destroyed value of type `ty`
    /// (`given`) handed to the glue (R-Loan) as its `self`, and in `finally` runs the own
    /// capability's clauses there (`entry_check`). A `destroy` is such a point (`what`).
    pub(super) fn glue_point(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        glue: GlueUse,
        (here, beside): (&mut Eff, &Eff),
        (ty, given): (&Ty, &BTreeSet<usize>),
        (span, what): (Span, &str),
    ) {
        if !glue.sched.is_empty() {
            here.schedule(glue.sched);
        }
        here.join(glue.held);
        here.kept.union(glue.kept);
        let mut entry = here.clone();
        entry.join(beside.clone());
        let given = std::slice::from_ref(given);
        for (_, got, _) in &glue.loans {
            self.clauses_store(ctx, flow, (std::slice::from_ref(ty), given), got, span);
        }
        self.glue_beside(ctx, flow, &glue.runs, (ty, given), span);
        // What the value borrows, held by its glue across a migration, must be portable, as a
        // callee's argument is (R-Migrate clause 6).
        for (sum, got) in &glue.runs {
            let Some(moves) = sum.holds_params.get(&0).map(|why| supplied(why, got)) else {
                continue;
            };
            if moves.is_empty() {
                continue;
            }
            if let Some(d) = self.value_moves(ctx, flow, &given[0], &moves) {
                let msg = format!(
                    "{what} may move the task to another thread while its glue holds what `{ty}` borrows, {}",
                    ctx.non_portable_storage(d)
                );
                let why = self.portable_cause(ctx, d);
                self.err_blamed(Rule::Migrate, span, msg, Vec::new(), vec![moves, why]);
            }
        }
        let loans = self.entry_check(ctx, flow, &entry, given, false, (span, what));
        here.loans.join(loans);
        // What only the supplied capabilities tell: loans the glue holds on its capability
        // parameters (R-Loan), as at a call.
        let loans = self.glue_loans(ctx, flow, &glue.loans, (ty, given), span);
        here.loans.join(loans);
        // Glue that may migrate moves the task, with this frame and the value it is
        // destroying, to another thread (R-Migrate).
        if !glue.migrates.is_empty() {
            here.migrate(glue.migrates);
        }
    }

    /// The loans glue holds on its capability parameters (`GlueUse::loans`), met with what was
    /// supplied for them (R-Loan), and where the backing of an owner `self` holds runs
    /// (`LoanSite::Backing`), against what the destroyed value of type `ty` brings (`given`): at
    /// a destruction (`glue_point`), or at a call or `with` whose callee or handler destroys its
    /// type argument (`pool_glue_met`).
    fn glue_loans(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        glue: &[(Loans, Vec<CapInfo>, String)],
        (ty, given): (&Ty, &[BTreeSet<usize>]),
        span: Span,
    ) -> Loans {
        let me = [Param {
            name: crate::syntax::SELF_PARAM.to_string(),
            ty: ty.clone(),
            held: false,
            keep: false,
            group: None,
            mutable: false,
            out: false,
            span,
            ty_span: span,
        }];
        let pts = [ty.clone()];
        let mut out = Loans::default();
        for (gl, got, name) in glue {
            let given = (&got[..], &me[..], &[][..], &[][..], (&pts[..], given));
            out.join(self.summary_loans(ctx, flow, gl, given, (name, &[]), span));
        }
        out
    }

    /// What the glue of the type arguments a callee or handler destroys with the pool it gives
    /// them does over that pool (`Ctx::pool_glue`, `check_targ_drops`), met at the call or
    /// `with` instantiating them as a destruction meets its own glue's: its loans (`glue_loans`,
    /// the destroyed value out of view), reported at the type argument and joined into `eff`.
    pub(super) fn pool_glue_met(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        pool: Vec<(Ty, GlueUse, Span)>,
        eff: &mut Eff,
    ) {
        for (ty, glue, at) in pool {
            let given = [BTreeSet::new()];
            let loans = self.glue_loans(ctx, flow, &glue.loans, (&ty, &given), at);
            eff.loans.join(loans);
            self.glue_beside(ctx, flow, &glue.runs, (&ty, &given), at);
            eff.kept.union(glue.kept);
        }
    }

    /// What the glue `runs` of a value of type `ty` holding `origins` enters beside a task
    /// (`entered_beside`), against the region storage that value's glue writes.
    fn glue_beside(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        runs: &[(std::sync::Arc<InstSummary>, Vec<CapInfo>)],
        (ty, origins): (&Ty, &[BTreeSet<usize>]),
        span: Span,
    ) {
        for (sum, got) in runs.iter().filter(|(s, _)| !s.beside_tasks.is_empty()) {
            let puts = self.drop_row(ty).puts;
            let ran = Ran {
                who: HERE,
                got,
                tys: std::slice::from_ref(ty),
                origins,
                code: CodeArgs::default(),
            };
            let beside = beside_at(&sum.beside_tasks, |_| puts.clone());
            self.entered_beside((ctx, flow), ran, beside, span);
        }
    }

    /// The regions of `frees` that no region owner in `ctx` holds: a destruction frees their
    /// storage through a `Free` capability, not through an owner's release (R-Owner). In drop
    /// glue `home` is one: a destroy in the glue's body frees through the glue's own
    /// capabilities, as the run time does, not the outer destroy site's.
    pub(super) fn unowned<'r>(
        &self,
        ctx: Option<&Ctx>,
        frees: &'r BTreeSet<String>,
    ) -> Vec<&'r String> {
        (frees.iter())
            .filter(|r| !ctx.is_some_and(|ctx| self.region_owned(ctx, r)))
            .collect()
    }

    /// Whether an owner in scope holds region `r` (`unowned`).
    pub(super) fn region_owned(&self, ctx: &Ctx, r: &str) -> bool {
        self.region_class(ctx, r).is_some()
            || (self.region_id(Some(ctx), r))
                .is_some_and(|id| self.region_class(ctx, &id).is_some())
    }

    /// Storage reclaim, `free⟨r⟩` for each region of `frees` no owner holds (`unowned`): the
    /// first capability of `supply` that frees and serves `r` (R-DropRow clause 15), which it
    /// returns; at a site, after the written ones, the innermost in scope.
    pub(super) fn supply_frees(
        &mut self,
        ctx: Option<&Ctx>,
        frees: &BTreeSet<String>,
        supply: Supply<'_>,
        blame: Blame<'_>,
    ) -> Vec<CapInfo> {
        let mut out = Vec::new();
        for r in self.unowned(ctx, frees) {
            let serves = |c: &&CapInfo| c.sig.role.frees() && c.sig.region.as_deref() == Some(r);
            let found = match supply {
                Supply::Site(first) => {
                    (first.iter().find(serves)).or_else(|| ctx.and_then(|ctx| ctx.free_cap(r)))
                }
                Supply::Pool(pool) => pool.iter().find(serves),
            };
            match found {
                Some(c) => {
                    self.supplied.insert(c.uid);
                    out.push(self.view_as(c, Role::Free.effect()))
                }
                None => {
                    let (msg, surface) = blame.free_missing(r);
                    self.err_surface(blame.rule, blame.at, msg, surface);
                }
            }
        }
        out
    }

    /// The drop glue a destruction runs, each struct's `drop` given its capabilities from
    /// `supply` (`glue_cap`) and checked as an instance with them (`glue_instance`).
    pub(super) fn supply_glue(
        &mut self,
        ctx: Option<&Ctx>,
        glue: &[Glue<'p>],
        supply: Supply<'_>,
        blame: Blame<'_>,
    ) -> GlueUse {
        self.glue_checks(|c| {
            let mut out = GlueUse::default();
            for g in glue {
                let Some(d) = &g.s.drop else { continue };
                let mut got = Vec::new();
                for p in &d.caps {
                    match c.glue_cap(ctx, supply, g, p) {
                        Ok(GlueCap::Cap(cap)) => {
                            c.supplied.insert(cap.uid);
                            got.push(c.view_as(cap, &p.effect))
                        }
                        Ok(GlueCap::Owner(r)) => {
                            got.push(c.owner_cap(Role::Free, r, BTreeSet::new()))
                        }
                        Err(NoCap::Missing(eff)) => {
                            let (msg, surface) = blame.glue_missing(&g.s.name, &eff);
                            c.err_surface(blame.rule, blame.at, msg, surface);
                        }
                        Err(NoCap::Ambiguous(o, eff)) => {
                            let msg = format!(
                                "{} runs the drop glue of `{}`, which needs `{eff}` and may be handed `{}` from {}: the run time cannot tell their regions apart",
                                blame.what,
                                g.s.name,
                                o.sig.key(),
                                blame.by.unwrap_or("its pool"),
                            );
                            c.err(blame.rule, blame.at, msg);
                        }
                    }
                }
                if got.len() == d.caps.len() {
                    c.glue_regions(g, d, &got, blame.at);
                    let (sum, nested) = c.glue_instance(ctx, g, d, &got, blame.at);
                    // Where no code around the destruction meets its loans (`glue_loans`).
                    if ctx.is_none() {
                        let who = format!("the drop glue of `{}`", g.s.name);
                        let at = (who.as_str(), &[][..]);
                        c.caps_loans(None, &sum.loans.caps, (&got, None), at, blame.at);
                    }
                    if let Some(ctx) = ctx {
                        let by = format!("the drop glue of `{}`", g.s.name);
                        let supplied = |i: usize| got.get(i).cloned();
                        let none = |_: &str| (None, Vec::new());
                        let at = (by.as_str(), blame.at);
                        let mut met = Eff::default();
                        c.meet_kept(ctx, &sum.kept, supplied, none, at, &mut met);
                        out.kept.union(met.kept);
                    }
                    out.add(g.s, sum, got);
                    out.absorb(nested);
                }
            }
            out
        })
    }

    /// R-Home at a glue instance, as at a call (`fix_call_slots`): the capabilities `got` for
    /// glue `g`'s parameters that name no region all serve the glue's `_`, so the first fixes
    /// it and one serving another region is reported (the glue would make storage in one region
    /// and free it in another). The regions they name are the value's, by which `glue_cap`
    /// found them.
    fn glue_regions(&mut self, g: &Glue<'_>, d: &DropDecl, got: &[CapInfo], at: Span) {
        let mut inst = super::calls::RegionInst::default();
        let ambient = |a: &str| format!("the glue's region `_` to `{a}`");
        let words = (g.s.name.as_str(), &ambient as &dyn Fn(&str) -> String);
        let slots = (&mut inst, super::calls::CallSlots::Signature);
        let admits = |slot: &str| slot == AMBIENT;
        let none = (std::iter::empty(), &[][..]);
        self.fix_call_slots(slots, (&d.caps, got), none, (&admits, words), at);
    }

    /// The region the capability for parameter `p` of glue `g` serves: the region `p` names
    /// (`home` the value's) if its effect carries one and it names one.
    pub(super) fn glue_serves(&self, g: &Glue<'_>, p: &CapParam) -> Option<String> {
        if !self.idx.carries_region(&p.effect) {
            return None;
        }
        match p.region.as_deref() {
            None | Some(AMBIENT) => None,
            Some(r) => Some(g.region(r)),
        }
    }

    /// The capability glue `g` takes for its parameter `p` from `supply` (R-DropRow clause 15):
    /// among those serving the region `p` names (`glue_serves`), the first whose instance
    /// (`home` the value's) is `p`'s up to regions, as the run time finds it, and only if it is
    /// `p`'s exactly; a pool's code may take any, so each such one must be (`NoCap::Ambiguous`).
    /// Where none serves it, a `Free` of a region an owner holds is that owner's `free`.
    pub(super) fn glue_cap<'c>(
        &self,
        ctx: Option<&'c Ctx>,
        supply: Supply<'c>,
        g: &Glue<'_>,
        p: &CapParam,
    ) -> Result<GlueCap<'c>, NoCap<'c>> {
        let (args, serves) = self.glue_want(g, p);
        let ok = |c: &&CapInfo| serving(serves.as_deref(), c);
        let found = match supply {
            Supply::Site(first) => {
                let lexical = (ctx.into_iter().flat_map(|ctx| ctx.caps())).map(|(_, c)| c);
                let caps = first.iter().chain(lexical).filter(ok);
                flow::cap_of_instance(&self.idx, caps, &p.effect, &args)
            }
            Supply::Pool(pool) => {
                let other = (pool.iter().filter(ok))
                    .find(|c| c.sig.instance_of(&self.idx, &p.effect, &args) && c.sig.args != args);
                if let Some(o) = other {
                    return Err(NoCap::Ambiguous(o, fmt_effect(&p.effect, &args)));
                }
                flow::cap_of_instance(&self.idx, pool.iter().filter(ok), &p.effect, &args)
            }
        };
        if let Some(c) = found {
            return Ok(GlueCap::Cap(c));
        }
        match serves {
            Some(r)
                if self.idx.role(&p.effect) == Role::Free
                    && ctx.is_some_and(|ctx| self.region_class(ctx, &r).is_some()) =>
            {
                Ok(GlueCap::Owner(r))
            }
            Some(r) => Err(NoCap::Missing(format!(
                "{}[{r}]",
                fmt_effect(&p.effect, &args)
            ))),
            None => Err(NoCap::Missing(fmt_effect(&p.effect, &args))),
        }
    }

    /// The instance glue `g` takes for its parameter `p` (`home` the value's), and the region
    /// its capability serves (`glue_serves`), which `serving` admits a capability for.
    fn glue_want(&self, g: &Glue<'_>, p: &CapParam) -> (Vec<Ty>, Option<String>) {
        let sub = subst_for(&g.s.tparams, &g.args);
        let args = (p.effect_args.iter())
            .map(|(t, _)| t.map_regions(&|r| g.region(r)).subst_ty(&sub))
            .collect();
        (self.effect_args(&p.effect, args), self.glue_serves(g, p))
    }

    /// One struct's `drop` given its capabilities: each must satisfy the glue's bound, which
    /// admits no A edge (destructors cannot unwind; R-DropRow, R-Bound), and each type argument
    /// whose values the glue destroys must be destroyable by `got` alone, with which it does
    /// (R-DropRow clause 16). Returns the glue's summary (`migrates`, `sched`, `loans`,
    /// `cap_reenters`), which the destroy site instantiates with `got`, and what the glue of
    /// those arguments does over `got` (`GlueUse::absorb`).
    pub(super) fn glue_instance(
        &mut self,
        ctx: Option<&Ctx>,
        g: &Glue<'p>,
        drop: &'p DropDecl,
        got: &[CapInfo],
        span: Span,
    ) -> (Arc<InstSummary>, GlueUse) {
        let s = g.s;
        let body = self.glue_summary(s, drop, span);
        let what = format!("the drop glue of `{}`", s.name);
        self.supply_check(
            None,
            (&what, &drop.caps, true, None),
            (&[], (&[], &[]), &BTreeSet::new()),
            got,
            &body,
            span,
        );
        // What its raw storage holds was checked when written (R-TypeBound clause 10); the glue
        // destroys the values its fields hold by value with `got`. One destruction
        // (`glue_checks`) checks each glue instance's arguments once: they reach the same
        // instance again when an argument holds a value whose glue destroys it (`G<L>` through
        // `X<L>` and `G<G<L>>` to `D<G<L>>`, which destroys a `G<L>`), where checking them again
        // would repeat this check's diagnostics and never end, and through every path to it in
        // a nest (`P<P<…>>`), where it would take 2^depth checks.
        let key = (
            s.name.as_str(),
            g.home.as_ref().map(|h| h.to_string()),
            g.args.clone(),
            got.iter().map(|c| c.uid).collect(),
        );
        let mut nested = GlueUse::default();
        if self.glue_checked.insert(key) {
            let mut held = Vec::new();
            s.fields
                .iter()
                .for_each(|f| by_value_params(&f.ty, &mut held));
            for (tp, arg) in TypeParam::types(&s.tparams).zip(&g.args) {
                if body.destroys.contains(&tp.name) && held.contains(&tp.name) {
                    let by = format!("{what}, which destroys its `{}` with them,", tp.name);
                    let at = (Rule::DropRow, span, by.as_str());
                    let (dr, glue) = self.destroyable_unseen(ctx, arg, got, at);
                    if let Some(ctx) = ctx {
                        self.note_pool(ctx, &dr, got);
                    }
                    nested.absorb(glue);
                }
            }
        }
        (body, nested)
    }

    /// `f`, the glue checks of one destruction (`glue_instance`), at one site under one
    /// context: the glue instances it checks are forgotten when the outermost ends.
    pub(super) fn glue_checks<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let outermost = self.glue_checked.is_empty();
        let r = f(self);
        if outermost {
            self.glue_checked.clear();
        }
        r
    }

    /// The type of `self` in `s`'s drop glue: `s` over its own type parameters, in `home`.
    pub(super) fn glue_self_ty(&self, s: &StructDecl) -> Ty {
        let args = (s.tparams.iter())
            .map(|tp| Ty::Param(tp.name.clone()))
            .collect();
        self.idx.struct_ty_args(&s.name, HOME, args)
    }

    /// `finally` and drop glue own `self`: each non-copy field becomes a `SelfField`
    /// pseudo-local, so moves are path-sensitive like any local's (W-Move, R-Linear, R-Edge).
    /// In drop glue (`glue`) the fields' own glue runs after the body. The field holding the
    /// region owner of `self`'s home (`home`: its name and that region) binds the region while
    /// `self` is decomposed, its type branded with it, so a move out of it hands the region on
    /// (R-Home clause 15); another owner field names no binder. A field that may hold a borrow
    /// holds what `*self` stands for (`receive_self`), as a parameter holds its referent.
    pub(super) fn own_self_fields(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        fields: &[Param],
        glue: bool,
        home: Option<(&str, &str)>,
    ) {
        let mut owned = BTreeMap::new();
        for p in fields.iter().filter(|p| !self.is_copy(&p.ty)) {
            let id = ctx.locals.len();
            let uses = field_position(fields, &p.name).and_then(|i| self.live.self_field(i));
            let kind = LocalKind::SelfField { uses, glue };
            let mut l = LocalInfo::new(&p.name, kind, p.ty.clone(), ctx.level, p.span);
            let r = home.filter(|(f, _)| *f == p.name).map(|(_, r)| r);
            l.region = r.map(RegionId::named);
            if let Ty::Owner(c, _, ts) = &p.ty {
                l.set_ty(Ty::Owner(*c, r.map(str::to_string), ts.clone()));
            }
            ctx.locals.push(l);
            flow.set(id, true);
            if let Some(d) = ctx.self_deps
                && self.carries_borrow(ctx.locals[id].ty())
            {
                flow.add_origins(&ctx.locals, id, [d]);
            }
            owned.insert(p.name.clone(), id);
        }
        let copied = (fields.iter().enumerate())
            .filter(|(_, p)| self.is_copy(&p.ty))
            .map(|(i, p)| (i, p.clone()))
            .collect();
        ctx.self_fields = Some(SelfFields::new(owned, copied));
    }

    /// Fields of `self` still owed where `finally` or drop glue ends normally: in drop glue
    /// the linear ones, in `finally` every one that needs destruction.
    pub(super) fn unconsumed_fields(&self, ctx: &Ctx, flow: &Flow) -> Vec<(String, Ty)> {
        if flow.dead {
            return Vec::new();
        }
        (ctx.self_fields.iter().flat_map(SelfFields::iter))
            .filter(|&(_, id)| flow.get(id) && self.owes(&ctx.locals[id]))
            .map(|(f, id)| (f.to_string(), ctx.locals[id].ty().clone()))
            .collect()
    }

    /// Moving field `f` out of `self`. Only `finally` and drop glue own `self`, whose fields are
    /// nodes moved like locals; a clause cannot move state out, because the state outlives it.
    pub(super) fn take_self_field(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        f: &str,
        ty: &Ty,
        span: Span,
    ) {
        match ctx.self_fields.as_ref().map(|m| m.get(f)) {
            // A second move is reported by `place_ty` as a use of a moved field.
            Some(Some(id)) => {
                let held = flow.get(id);
                self.move_out(ctx, flow, id, held, span);
            }
            Some(None) => {}
            // `self` without owned fields is a clause's view of handler state.
            None => {
                if ctx.beside.par.is_some() {
                    let msg = format!(
                        "`self.{f}` is shared by the branches of `par`, which may not move it"
                    );
                    self.err(Rule::Par, span, msg);
                }
                let (rule, msg) = if self.is_linear(ty) {
                    let msg = format!(
                        "linear `self.{f}: {ty}` cannot move out of handler state in a clause; the state outlives the clause"
                    );
                    (Rule::Linear, msg)
                } else {
                    let msg = format!(
                        "`self.{f}: {ty}` cannot move out of handler state in a clause; borrow it"
                    );
                    (Rule::Move, msg)
                };
                self.err(rule, span, msg);
            }
        }
    }

    /// Drop glue's end (R-Escape clause 7): the fields of `self` still owned there are destroyed
    /// in declaration order, each a use of what it depends on where it runs (clause 9), and the
    /// owner field's releases `home`, so a later field whose destruction runs anything uses
    /// what depends on it. Reported at `at`, the glue's body, else at the field's declaration.
    pub(super) fn destroy_left_fields(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        s: &StructDecl,
        at: Option<Span>,
    ) {
        let Some(fields) = &ctx.self_fields else {
            return;
        };
        let mut flow = flow.clone();
        for f in &s.fields {
            let Some(id) = fields.get(&f.name).filter(|&id| flow.get(id)) else {
                continue;
            };
            let dr = self.drop_row(&f.ty);
            if !dr.frees.is_empty() || !dr.glue.is_empty() || self.opaque_storage(&f.ty) {
                let who = format!(
                    "`{}: {}`, destroyed after `{}`'s glue body in declaration order,",
                    f.name, f.ty, s.name
                );
                let origins = flow.origins(id).clone();
                self.value_deps(ctx, &flow, (&f.ty, &origins), &who, at.unwrap_or(f.span));
            }
            flow.set(id, false);
        }
    }

    /// `destroy_left_fields` for a struct with no glue body: every field is left.
    pub(super) fn destroy_fields(&mut self, s: &StructDecl) {
        let Some(home) = self
            .idx
            .home_owner_fields(s)
            .first()
            .map(|f| f.name.clone())
        else {
            return;
        };
        let (mut ctx, mut flow) = self.new_ctx(Vec::new());
        self.own_self_fields(&mut ctx, &mut flow, &s.fields, true, Some((&home, HOME)));
        self.destroy_left_fields(&ctx, &flow, s, None);
    }

    /// `x on_abort { guard }`: `x`'s value, at the type its position expects (`exp`), with
    /// `guard` run at each abort point of `x` that crosses it.
    pub(super) fn check_on_abort(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (x, exp): (&Expr, Option<&Ty>),
        guard: &Guard,
        span: Span,
    ) -> ExprInfo {
        // The guard runs at each abort point of `x` that crosses it, and is checked there, on
        // the state that abort reaches it in (`unwind`). Checked here, on the state before
        // `x`, it gives what does not depend on where it runs: its row, what it names and what
        // it consumes; its diagnostics count only if no abort point runs it, after `x`'s, and
        // so do its loan reports (`restore_diags`; the loan reports made before it stay).
        self.shape_nodes(ctx);
        let mark = self.diags.len();
        // Inside a trial the write-site check's failures are counted apart, held back as its
        // diagnostics are.
        let trial = self.trial;
        if trial.is_some() {
            self.trial = Some(0);
        }
        let mut fl = flow.clone();
        let mut cleanup = self.check_guard(ctx, &mut fl, guard, x.id);
        let consumed: BTreeSet<usize> = (0..flow.owned.len())
            .filter(|&id| flow.get(id) && !fl.get(id))
            .collect();
        let written: Vec<Diag> = self.diags.drain(mark..).collect();
        for d in &written {
            self.seen.remove(&(d.rule, d.span, d.msg.clone()));
        }
        let held: Vec<_> = (self.loan_reports.extract_if(|_, r| r.diag >= mark)).collect();
        let written_failures = std::mem::replace(&mut self.trial, trial).unwrap_or(0);
        // The locals a guard uses are those it takes from here (`free_names`). In `finally` and
        // drop glue a `self.f…` path names field `f`'s pseudo-local, and `self` whole names
        // every field; entering the own capability's clauses uses the fields they read
        // (`reentry_deps`). The guard uses them as it uses the locals it names.
        let (names, selfs, assigned) = match guard {
            Guard::Block(b) => (free_names([], b), self_named(b), assigned_first(b)),
            Guard::Canonical(v, _) => (HashSet::from([v.as_str()]), None, HashSet::new()),
        };
        let fields: Vec<usize> = match (selfs, &ctx.self_fields) {
            (Some((named, whole)), Some(owned)) => (owned.iter())
                .filter(|(f, _)| whole || named.contains(*f))
                .map(|(_, id)| id)
                .collect(),
            _ => Vec::new(),
        };
        let local = |n: &&str| match ctx.lookup(n) {
            Some(Binding::Local(id)) => Some(*id),
            _ => None,
        };
        // A copy local the guard only assigns before reading it is no use of its old value.
        let repointed: BTreeSet<usize> = (assigned.iter())
            .filter_map(local)
            .filter(|&id| !consumed.contains(&id) && self.local_is_copy(&ctx.locals[id]))
            .collect();
        let mut touched: BTreeSet<usize> = (names.iter())
            .filter_map(local)
            .filter(|id| !repointed.contains(id))
            .chain(fields)
            .chain(consumed.iter().copied())
            .collect();
        touched.extend(ctx.reentry_deps(&cleanup.enters));
        ctx.guards.push(GuardFrame {
            guard: Rc::new(guard.clone()),
            expr: x.id,
            consumed: consumed.clone(),
            touched,
            caps: cleanup.caps.iter().copied().collect(),
            site: Rc::new(ctx.lex_mark()),
            ran: false,
        });
        let mut info = self.check_expr_expected(ctx, flow, x, exp);
        let frame = ctx.guards.pop().expect("guard frame");
        if !frame.ran {
            self.restore_diags(written, mark, held);
            if let Some(n) = &mut self.trial {
                *n += written_failures;
            }
        }
        for id in consumed {
            if !flow.get(id) && !flow.dead {
                self.err(
                    Rule::GuardMoved,
                    span,
                    format!("a value consumed by this guard is moved by the guarded expression (type `{}`)", ctx.locals[id].ty()),
                );
            }
        }
        cleanup.clear_aborts();
        // A `cancel` unwinding `x` runs the guard, which may suspend on what it names, and on
        // what a callback it calls does.
        cleanup.cleanup_on.union(cleanup.susp_on.clone());
        cleanup.cleanup_calls.union(cleanup.calls.clone());
        info.eff.join(cleanup);
        info
    }

    /// Guard `g` of the guarded expression `x` on `fl`, the state it runs in: its block, or the
    /// call of its value's canonical consumer (R-OnAbort clause 5). Its type and its abort edges
    /// are R-OnAbort's. Returns its effect.
    fn check_guard(&mut self, ctx: &mut Ctx, fl: &mut Flow, g: &Guard, x: ExprId) -> Eff {
        let eff = match g {
            Guard::Block(b) => {
                let outer_guard = ctx.guard_scope.replace(ctx.scopes.len());
                let ExprInfo {
                    ty: bt, eff: be, ..
                } = self.check_block(ctx, fl, b);
                ctx.guard_scope = outer_guard;
                if !matches!(bt, Ty::Unit | Ty::Never | Ty::Error) {
                    self.err(
                        Rule::OnAbort,
                        b.span,
                        format!("an `on_abort` block returns `()`, not `{bt}`"),
                    );
                }
                if !be.aborts.is_empty() {
                    let note = Note {
                        span: b.span,
                        msg: "in this `on_abort` block".into(),
                        surface: None,
                    };
                    let at = be.abort_site();
                    let site = at.map_or(b.span, |(s, _)| s);
                    let why = be.aborts_why(|_| true);
                    self.err_blamed(
                        Rule::OnAbort,
                        site,
                        ctx.guard_abort_msg(b, at.map(|(_, id)| id), &why),
                        vec![note],
                        vec![why],
                    );
                }
                be
            }
            // After a reported error the guard still consumes `v`, as a call consumes its
            // argument: the guarded expression is checked as written.
            Guard::Canonical(v, vspan) => match self.owned_value(ctx, fl, v, *vspan) {
                Some((id, ty)) => {
                    let eff = self.canonical_call(ctx, fl, &ty, (x, v, *vspan));
                    self.consume_local(ctx, fl, id);
                    eff.unwrap_or_default()
                }
                None => Eff::default(),
            },
        };
        ctx.restrict_callbacks(&eff.calls, NO_ABORT);
        eff
    }

    /// R-Held clause 9: a task begins at a point its cancellation aborts before the body runs.
    /// The guards of its literal `lit`'s `move(…)` list run there, in list order, on the state
    /// the body starts in; every moved capture (`moved`: the body's local and its entry) still
    /// owed after them is R-Edge's, and one holding an owner is released there. Returns their
    /// effect.
    pub(super) fn task_start(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        moved: &[(usize, &Moved)],
        lit: ExprId,
    ) -> Eff {
        let mut fl = flow.clone();
        let mut eff = Eff::default();
        for (_, m) in moved {
            if let Some(g) = &m.guard {
                eff.join(self.check_guard(ctx, &mut fl, g, lit));
            }
        }
        for &(id, m) in moved {
            let l = &ctx.locals[id];
            if fl.get(id) && !fl.dead && self.owes(l) {
                let msg = format!(
                    "`{}: {}` moves into a task that may be cancelled before it starts: consume it in a guard, `move({} on_abort {{ … }})`",
                    m.name,
                    l.ty(),
                    m.name
                );
                self.err(Rule::Edge, m.span, msg);
            }
        }
        // What the guards leave is dropped there (R-Owner clause 10), last entry first.
        for &(id, m) in moved.iter().rev() {
            if !fl.dead && self.released_owner(ctx, &fl, id) {
                let (ty, origins) = (ctx.locals[id].ty().clone(), fl.origins(id).clone());
                let (held, at) = ((&ty, &origins), (Some(Point::At(lit)), m.span));
                eff.join(self.release_value(ctx, &mut fl, held, Released::Local(id), at));
                fl.set(id, false);
            }
        }
        // A guard's abort was reported by `check_guard`.
        eff.clear_aborts();
        eff
    }

    /// Runs guard `ctx.guards[gi]` on `state`, at an abort point inside its guarded
    /// expression, at `span`: checked as code at its own site, in the context there (its
    /// scopes, levels and the code after it), on the ownership, origins, loans, facts and
    /// tasks the abort reaches it with, and with what the abort carries held, as
    /// pending values are (R-Edge clause 2): a migration point in it moves them too (R-Migrate).
    pub(super) fn run_guard(
        &mut self,
        ctx: &mut Ctx,
        state: &mut Flow,
        gi: usize,
        (span, carried): (Span, &InFlight),
    ) {
        ctx.guards[gi].ran = true;
        let guard = Rc::clone(&ctx.guards[gi].guard);
        let expr = ctx.guards[gi].expr;
        let site = Rc::clone(&ctx.guards[gi].site);
        let inner = ctx.enter_lex(&site);
        let mark = self.hold_carried(ctx, state, carried);
        let eff = self.check_guard(ctx, state, &guard, expr);
        ctx.release(state, mark);
        ctx.leave_lex(inner);
        let at = match &*guard {
            Guard::Block(b) => b.span,
            Guard::Canonical(_, at) => *at,
        };
        self.carried_unknown(ctx, carried, || eff.strict_why(), ("this guard", at), span);
    }

    /// Holds what an abort carries (`carried`) as pending values while code on its path runs,
    /// on `flow`; returns the mark `release` takes.
    pub(super) fn hold_carried(&self, ctx: &mut Ctx, flow: &mut Flow, carried: &InFlight) -> usize {
        let mark = ctx.pending.len();
        for (ty, origins, at) in &carried.values {
            let info = ExprInfo::of(ty.clone()).with_origins(origins.clone());
            ctx.hold(flow, &info, || "the value the abort carries".into(), *at);
        }
        mark
    }

    /// R-Migrate where code on an abort's path (`who`, at `at`) may move the task (`moves`,
    /// empty where it does not) while the abort, taken at `span`, carries a value this code cannot see
    /// (`InFlight::unknown`, `InFlight::callbacks`): one an abort through a capability of this
    /// unit, or out of a callback parameter's closure, carries is the supplier's to judge
    /// (`defer_abort_hold`, `defer_callback_abort`), any other may not be portable. Event, the
    /// migration; state, that abort.
    pub(super) fn carried_unknown(
        &mut self,
        ctx: &Ctx,
        carried: &InFlight,
        moves: impl FnOnce() -> Fact,
        (who, at): (&str, Span),
        span: Span,
    ) {
        if carried.unknown.is_empty() && carried.callbacks.is_empty() {
            return;
        }
        let moves = moves();
        if moves.is_empty() {
            return;
        }
        let unknown: Fact = (carried.unknown.iter())
            .filter(|c| match c {
                Cause::Cap(uid, Narrowing::Kind(..)) => !self.defer_abort_hold(ctx, *uid, &moves),
                Cause::Cap(..) | Cause::Moves(..) | Cause::Iface(_) | Cause::Fixed => true,
            })
            .cloned()
            .collect();
        let callbacks = (carried.callbacks.iter())
            .filter(|g| !self.defer_callback_abort(g, &moves))
            .count();
        if unknown.is_empty() && callbacks == 0 {
            return;
        }
        let msg = format!(
            "{who} may move the task to another thread while the abort or exit it runs on carries a value this code cannot see (a resumed body's, or a `fallible` clause's `abort` value through a capability it was given), which may not be portable"
        );
        let notes = vec![Note {
            span,
            msg: "the abort is taken here".into(),
            surface: None,
        }];
        let blame = match unknown.is_empty() {
            true => vec![moves],
            false => vec![moves, unknown],
        };
        self.err_blamed(Rule::Migrate, at, msg, notes, blame);
    }

    /// A canonical guard's consumer called on the local `v` of type `ty`, in `flow`, checked
    /// as the call `g[c̄](v)` written there (`check_fn_call`), with `c̄` the capabilities in
    /// scope that serve its capability parameters (R-Canonical, R-OnAbort clause 5). Returns
    /// its effect; `None` when no consumer or capability resolves, which is reported.
    /// `(x, v, span)` is the guarded expression's id and the guarded value's name and span.
    fn canonical_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        ty: &Ty,
        (x, v, span): (ExprId, &str, Span),
    ) -> Option<Eff> {
        let (s, s_args) = match ty {
            Ty::Named(n, _, a) => (self.idx.struct_decl(n), a.as_slice()),
            _ => (None, &[][..]),
        };
        let consumer = |s: &StructDecl| self.idx.fn_decl(s.on_abort.as_deref()?);
        let Some(g) = s.and_then(consumer) else {
            // The payload's consumer would take it and leave the box's block unfreed.
            let payload = match ty {
                Ty::Boxed(_, inner) if let Ty::Named(n, ..) = &**inner => {
                    self.idx.struct_decl(n).and_then(consumer)
                }
                _ => None,
            };
            let msg = match payload {
                Some(g) => format!(
                    "`{ty}` is a box, and `{}` consumes what it holds: move it out, which frees the box, `on_abort {{ let v = unbox[c]({v}); {}(v) }}`",
                    g.name, g.name
                ),
                None => format!("`{ty}` designates no canonical abort consumer"),
            };
            self.err(Rule::Canonical, span, msg);
            return None;
        };
        let sub = subst_for(&g.tparams, s_args);
        let mut caps = Vec::new();
        for p in &g.caps {
            let args = self.cap_param_args(p, &sub);
            let named =
                (ctx.cap_for_effect(&self.idx, &p.effect, &args)).and_then(|c| ctx.cap_name(c.uid));
            let Some(name) = named else {
                let eff = fmt_effect(&p.effect, &args);
                self.err(
                    Rule::Canonical,
                    span,
                    format!("canonical consumer `{}` of `{ty}` needs a `{eff}` capability, and none is in scope here", g.name),
                );
                return None;
            };
            caps.push(CapArg {
                kind: CapArgKind::Name(name),
                span,
            });
        }
        let arg = Expr {
            kind: ExprKind::Var(v.to_string()),
            span,
            id: x,
        };
        let targs: Vec<(Ty, Span)> = s_args.iter().map(|t| (t.clone(), span)).collect();
        let call = (g.name.as_str(), None);
        let info = self.check_fn_call(ctx, flow, call, &targs, &caps, &[arg], span, None);
        if !info.eff.aborts.is_empty() {
            let why = info.eff.aborts_why(|_| true);
            self.err_blamed(
                Rule::OnAbort,
                span,
                format!(
                    "canonical consumer `{}` is an A edge; cleanup cannot unwind",
                    g.name
                ),
                Vec::new(),
                vec![why],
            );
        }
        Some(info.eff)
    }
}

/// A capability supplied to a callee, by the name it has here, with the ops the callee may
/// abort through (`InstSummary::abort_ops`; `None` for any).
type Reached<'a> = (String, &'a CapInfo, Option<BTreeSet<&'a str>>);

/// `` `rollback` may abort through `db.query`, supplied as `fallible` ``: each op of `caps` the
/// callee may abort through whose supplied kind takes an A edge under `shield`.
fn reached_aborts(callee: &str, caps: &[Reached], shield: Option<Level>) -> String {
    let parts: Vec<String> = (caps.iter())
        .flat_map(|(n, c, ops)| {
            let shielded = shields(shield, c.level);
            (c.sig.kinds.iter())
                .filter(move |(o, k)| {
                    ops.as_ref().is_none_or(|s| s.contains(o.as_str())) && op_edges(**k, shielded).a
                })
                .map(move |(o, k)| format!("`{n}.{o}`, supplied as `{k}`"))
        })
        .collect();
    format!("`{callee}` may abort through {}", parts.join(", and "))
}

/// Capability `c` may be a glue parameter's whose capability serves region `serves`
/// (`Checker::glue_serves`): the parameter names none, or `c` is an `Alloc` or `Free` serving
/// it. The run time records a served region only on those (R-Owner); a capability that only
/// carries one (an effect whose ops name `_`, or includes `Free`) serves none (decision 2822).
fn serving(serves: Option<&str>, c: &CapInfo) -> bool {
    serves.is_none_or(|r| c.sig.role.allocator() && c.sig.region.as_deref() == Some(r))
}

impl Ctx {
    /// R-OnAbort at the first A edge in guard block `b`, which arose at expression `site` and
    /// holds by `why`: the op, or the callee and the ops of the capabilities that carry the edge
    /// into it.
    fn guard_abort_msg(&self, b: &Block, site: Option<ExprId>, why: &Fact) -> String {
        const FIX: &str = "handle the abort inside the block, or use a terminal capability";
        let at = site.and_then(|id| find_expr(b, |e| e.id == id));
        let cap = |n: &str| match self.lookup(n) {
            Some(Binding::Cap(c)) => Some((n.to_string(), &**c)),
            _ => None,
        };
        match at.map(|e| &e.kind) {
            Some(ExprKind::Perform { cap: n, op, .. }) => {
                if let Some((_, c)) = cap(n)
                    && let Some(k) = c.sig.kinds.get(op)
                    && op_edges(*k, shields(self.shield, c.level)).a
                {
                    return format!(
                        "`{n}.{op}` is an A edge (`{op}: {k}`); cleanup cannot unwind ({FIX})"
                    );
                }
            }
            Some(ExprKind::Call { callee, caps, .. }) => {
                // The ops the edge holds by: the callee's `aborts` fact, as the call took it.
                let ops = |c: &CapInfo| -> Option<BTreeSet<&str>> {
                    let mut ops = BTreeSet::new();
                    for w in why {
                        match w {
                            Cause::Cap(u, Narrowing::Kind(op, _)) if *u == c.uid => {
                                ops.insert(op.as_str());
                            }
                            Cause::Cap(..) => {}
                            _ => return None,
                        }
                    }
                    Some(ops)
                };
                let reached: Vec<Reached> = (caps.iter())
                    .filter_map(|a| match &a.kind {
                        CapArgKind::Name(n) => cap(n),
                        CapArgKind::Region(..) => None,
                    })
                    .map(|(n, c)| (n, c, ops(c)))
                    .filter(|(_, c, ops)| {
                        let sh = shields(self.shield, c.level);
                        !c.kinds_cause(ops.as_ref(), ONLY_A, sh).is_empty()
                    })
                    .collect();
                if !reached.is_empty() {
                    let args: Vec<String> = caps.iter().map(|a| a.to_string()).collect();
                    let names: Vec<String> =
                        reached.iter().map(|(n, ..)| format!("`{n}`")).collect();
                    return format!(
                        "`{callee}[{}]` is an A edge: {}; cleanup cannot unwind (perform what it needs of {} in the block instead, or handle the abort inside it)",
                        args.join(", "),
                        reached_aborts(callee, &reached, self.shield),
                        names.join(", ")
                    );
                }
            }
            _ => {}
        }
        format!("an A edge escapes an `on_abort` block here: cleanup cannot unwind ({FIX})")
    }
}
