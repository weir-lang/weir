//! Destruction and the exit monitors: drop glue, `Rc` and region-owner destruction, storage
//! reclamation, `forget`/`discard`, and what an ending frame or run must not leave undestroyed.

use super::*;

/// The capabilities a `destroy` site passes to the glue and box reclaims it runs: those of
/// `destroy[caps]` first, then the site's scope (R-DropRow clause 9).
pub(super) fn destroy_caps<'p>(env: Env<'p>, explicit: Option<Vec<Id>>) -> DropCaps<'p> {
    match explicit {
        Some(ids) if !ids.is_empty() => DropCaps::Pool(env, ids.into()),
        _ => DropCaps::Site(env),
    }
}

/// The message of giving up `v`, `name`d or else "a …", as `how` says while it owes `m` itself
/// (`M::owes`): a continuation, a queue or table of them, a descriptor or an owner.
fn owed_msg(v: &Value<'_>, m: Monitor, name: Option<&dyn fmt::Display>, how: &str) -> String {
    let noun = match v {
        Value::Cont(_) => "continuation",
        Value::Queue(_) => "queue",
        Value::Slots(_) => "continuation table",
        Value::Fd(_) => "descriptor",
        Value::Group(..) => "group",
        _ => "region",
    };
    let who = match name {
        Some(n) => format!("{noun} `{n}`"),
        None => format!("a {noun}"),
    };
    match (m, v) {
        (Monitor::Resume, Value::Cont(_)) => format!("{who} is {how} unconsumed"),
        (Monitor::Resume, _) => format!("{who} is {how} holding continuations"),
        (Monitor::Linear, _) => format!("linear {who} is unconsumed at scope exit"),
        _ => format!("{who} is not released"),
    }
}

/// Handler-state field `self.f`, as a drop message names it.
#[derive(Clone, Copy)]
pub(super) struct SelfField<'s>(pub(super) &'s str);

impl fmt::Display for SelfField<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "self.{}", self.0)
    }
}

/// How drop glue finds its capabilities.
#[derive(Clone)]
pub(super) enum DropCaps<'p> {
    /// Lexically, by effect, at the destroy site.
    Site(Env<'p>),
    /// `destroy[caps]`: every glue and box reclaim the destruction runs takes its capability
    /// from `caps` first, then lexically at `Env` (R-DropRow clause 9).
    Pool(Env<'p>, Rc<[Id]>),
}

/// What destroys an `Rc` cell (`destroy_rc`).
#[derive(Clone, Copy)]
pub(super) enum RcDrop {
    /// One of its handles.
    Handle,
    /// The release of its tracked region.
    Release,
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// End of a run that did not halt: every box in region `r` (`what`) must have been
    /// destroyed, given up by `forget`/`discard`/`leak_ref` (explicit-drop), or be among
    /// `handed`, owned by the value `main` handed to the root, or by an `Rc` cell left in a
    /// cycle (`kept_to_the_end`).
    pub(super) fn sweep(&self, r: Id, what: &str, handed: &HashSet<Id>) -> R<()> {
        let (cyc, raws) = self.kept_to_the_end(r);
        let owned = self.regions[r].objs.iter().find(|&&o| {
            let obj = &self.objs[o];
            obj.boxed && obj.live() && !handed.contains(&o) && !cyc.contains(&o)
        });
        match owned {
            // A box a live raw allocation's slots own is storage only `unsafe` code reaches:
            // destroying it before the run ends is that code's obligation (decision 65).
            Some(&o) => viol_on(
                Monitor::ExplicitDrop,
                self.raw_owned().contains(&o),
                format!(
                    "a `Box {}` in {what} is neither destroyed nor leaked when the run ends",
                    self.ty(o)
                ),
            ),
            None if self.raw_held(r, &raws) => viol(
                Monitor::Raw,
                format!(
                    "a raw allocation in {what} is never freed while it holds a value that must be destroyed"
                ),
            ),
            None => Ok(()),
        }
    }

    /// The objects the slots of every raw allocation not freed own.
    fn raw_owned(&self) -> HashSet<Id> {
        let held = (self.raw.iter())
            .filter(|a| !a.freed)
            .flat_map(|a| a.slots.values().cloned())
            .collect();
        self.owned(held, true).0
    }

    /// The allocations of region `r` not freed: raw allocations and storage blocks. A box is
    /// counted by the block it sits on: every box is placed on storage when it is allocated, and
    /// gives it up only as it is reclaimed, after it is destroyed (`drop_fields`).
    pub(super) fn unfreed(&self, r: Id) -> usize {
        (self.regions[r].raws.iter())
            .filter(|&&a| !self.raw[a].freed)
            .count()
    }

    /// What the `Rc` cells of region `r` still live at its end (or the run's) own, cells
    /// included, and the raw allocations they reach: the checker lets no handle outlive its
    /// region, so such a cell is in a cycle no handle outside reaches, which leaks its memory
    /// and never runs its payload's glue (R-RegionRef clause 10). So is what a `static` holds,
    /// which nothing destroys (W-Static clause 2).
    pub(super) fn kept_to_the_end(&self, r: Id) -> (HashSet<Id>, HashSet<Id>) {
        let cells = (self.regions[r].objs.iter())
            .filter(|&&o| matches!(self.objs[o].kind, ObjKind::Rc(_)) && self.objs[o].live());
        let statics = (self.static_raws.values()).flat_map(|&a| self.raw[a].slots.values());
        let kept = cells.map(|&o| Value::Rc(o)).chain(statics.cloned());
        self.owned(kept.collect(), true)
    }

    /// The objects the values in `work` own, themselves included, through owned fields and a
    /// `Mutex`'s contents (a handle keeps its cell as a box its contents), and, `through_raw`,
    /// the live raw allocations they reach, whose slots own what they hold.
    pub(super) fn owned(
        &self,
        mut work: Vec<Value<'p>>,
        through_raw: bool,
    ) -> (HashSet<Id>, HashSet<Id>) {
        let (mut objs, mut raws) = (HashSet::new(), HashSet::new());
        while let Some(v) = work.pop() {
            match v {
                Value::Obj(o) | Value::Rc(o) => {
                    if objs.insert(o) {
                        work.extend(self.objs[o].fields.iter().flatten().cloned());
                    }
                }
                Value::Mutex(m) => {
                    if !self.mutexes[m].destroyed {
                        work.extend(self.cells[self.mutexes[m].cell].val.clone());
                    }
                }
                Value::Ptr { alloc, .. } | Value::Mem { alloc, .. } => {
                    if through_raw && backed(alloc) && !self.raw[alloc].freed && raws.insert(alloc)
                    {
                        work.extend(self.raw[alloc].slots.values().cloned());
                    }
                }
                Value::Cont(_)
                | Value::Queue(_)
                | Value::Owner(_)
                | Value::Atomic(_)
                | Value::Slots(_)
                | Value::Fd(_)
                | Value::Group(..)
                | Value::Uninit(_)
                | plain!() => {}
            }
        }
        (objs, raws)
    }

    /// Frame-exit monitors: run on normal exit and while an unwind passes, never on `Halt`.
    /// `at` is where the cells end (`dropped`). Once a drop owes a clause's `free`, the rest
    /// waits for it, in order (`Owed::Cells`, `M::drain`).
    pub(super) fn end_cells(&mut self, at: Option<Site<'p>>, cells: &[Id]) -> R<()> {
        for (n, &c) in cells.iter().enumerate().rev() {
            if self.owing.is_some() {
                let cells = cells[..=n].to_vec();
                self.owe(Owed::Cells { at, cells });
                return Ok(());
            }
            self.cells[c].live = false;
            if let Some(v) = self.cells[c].val.take() {
                let name = self.cells[c].name;
                self.dropped(at, name, v)?;
                if self.owing.is_some() {
                    self.owe(Owed::CellEnd(c));
                    continue;
                }
            }
            self.cell_end(c);
        }
        Ok(())
    }

    /// Cell `c`, its value dropped, ends.
    pub(super) fn cell_end(&mut self, c: Id) {
        if self.na.watching() {
            self.na.end_cell(c);
        }
        self.cells.free(c);
    }

    /// The owners inline object `o` holds, in its fields, payloads or elements at any depth and
    /// in their mutexes, in declaration order: what dropping it releases (R-Owner clause 13).
    fn held_owners(&self, o: Id, out: &mut Vec<Value<'p>>) {
        for f in self.objs[o].fields.iter().flatten() {
            match f {
                Value::Obj(c) => self.held_owners(*c, out),
                Value::Owner(_) | Value::Mutex(_) => out.push(f.clone()),
                _ => {}
            }
        }
    }

    /// Inline object `o` is dropped: its storage ends, then the owners it holds are released.
    fn drop_inline(
        &mut self,
        at: Option<Site<'p>>,
        name: impl fmt::Display + Copy,
        o: Id,
    ) -> R<()> {
        let mut held = Vec::new();
        if self.owners_made {
            self.held_owners(o, &mut held);
        }
        self.end_inline(o);
        (held.into_iter()).try_for_each(|v| self.dropped(at, name, v))
    }

    /// Value `v`, held as `name`, is given up without a destructor at `at`, the point of the
    /// running code that drops it: it must not need one, an inline object's storage ends with
    /// it (`end_inline`), and an owner, itself or one it holds, is released through its backing
    /// there. After a drop that owes a clause's `free`, it waits for that `free`
    /// (`Owed::Drop`).
    pub(super) fn dropped(
        &mut self,
        at: Option<Site<'p>>,
        name: impl fmt::Display + Copy,
        v: Value<'p>,
    ) -> R<()> {
        if self.owing.is_some() {
            let name = name.to_string();
            self.owe(Owed::Drop { at, name, v });
            return Ok(());
        }
        // A scalar owns nothing and is no uninitialised value.
        if v.scalar() {
            return Ok(());
        }
        if self.holds_uninit(&v) {
            // Never initialised in full, so there is nothing to destroy (R-Init).
            return match v {
                Value::Obj(o) => self.drop_inline(at, name, o),
                _ => Ok(()),
            };
        }
        match v {
            Value::Obj(o) | Value::Rc(o) => {
                let ty = self.ty(o);
                match self.unmet(o) {
                    Some(Monitor::Linear) => viol(
                        Monitor::Linear,
                        format!("linear `{name}: {ty}` is unconsumed at scope exit"),
                    ),
                    Some(m) => viol(m, format!("`{name}: {ty}` is still owned at scope exit")),
                    None => match v {
                        Value::Obj(o) => self.drop_inline(at, name, o),
                        _ => Ok(()),
                    },
                }
            }
            Value::Mutex(m) if !self.mutexes[m].destroyed => {
                let c = self.mutexes[m].cell;
                if let Some(inner) = self.cells[c].val.take() {
                    self.dropped(at, name, inner)
                } else {
                    Ok(())
                }
            }
            Value::Owner(r) if !self.unreleased_owner(r) => {
                walk!(
                    self,
                    match at {
                        Some(at) => {
                            let (point, span) = at.point();
                            Ok((Edge::Release { at: point }, span, span))
                        }
                        None => Err(Node::Release),
                    }
                );
                let prev = self.releasing.replace(at);
                let r = self.finish_release(r);
                self.releasing = prev;
                r
            }
            // A handle of a `held` literal that never became a task: what it moved is given up
            // with it (R-Held clause 1), once.
            Value::Closure(c) => match &c.held {
                Some(h) => {
                    let cells = self.moves_dropped(h);
                    self.end_cells(at, &cells)
                }
                None => Ok(()),
            },
            _ => match self.owes(&v) {
                Some(m) => viol(m, owed_msg(&v, m, Some(&name), "dropped")),
                None => Ok(()),
            },
        }
    }

    /// `Index::needs_drop` of a non-generic declaration, once per program: drops ask it per object.
    pub(super) fn decl_needs_drop(&self, key: usize, name: &str) -> bool {
        self.prep.needs_drop(key, || {
            (self.idx).needs_drop(&Ty::Named(name.into(), None, Vec::new()))
        })
    }

    /// What giving up object `o` unconsumed violates: linear, or explicit-drop for a box or a
    /// struct that needs drop.
    pub(super) fn unmet(&self, o: Id) -> Option<Monitor> {
        let obj = &self.objs[o];
        if !obj.live() {
            return None;
        }
        let (name, key, destr, generic, glue) = match obj.kind {
            ObjKind::Struct(s) => {
                let key = std::ptr::from_ref(s).addr();
                (
                    &s.name,
                    key,
                    s.destr,
                    !s.tparams.is_empty(),
                    s.drop.is_some(),
                )
            }
            ObjKind::Variant(e, _) => {
                let key = std::ptr::from_ref(e).addr();
                (&e.name, key, e.destr, !e.tparams.is_empty(), false)
            }
            ObjKind::Rc(_) | ObjKind::Dyn => return Some(Monitor::ExplicitDrop),
            // A cell (a pool node or region value that is no object) owes what its value owes:
            // a box it holds is a pointer to storage elsewhere. A boxed one (`new[c] (e)`) owes
            // its own destruction too, unless its value is linear.
            ObjKind::Cell => {
                let inner = obj.fields.first()?.as_ref().and_then(|v| self.unmet_val(v));
                return match inner {
                    Some(Monitor::Linear) => inner,
                    _ if obj.boxed => Some(Monitor::ExplicitDrop),
                    _ => inner,
                };
            }
            // An array owes what its elements owe (R-Array: its kind is its element's), or,
            // boxed, its own destruction.
            ObjKind::Array(..) if obj.boxed => return Some(Monitor::ExplicitDrop),
            ObjKind::Array(..) => return self.fields_owe(o),
        };
        if destr == Destr::Linear {
            return Some(Monitor::Linear);
        }
        if !generic {
            return (obj.boxed || self.decl_needs_drop(key, name)).then_some(Monitor::ExplicitDrop);
        }
        // An instance linear by its arguments runs no glue (a `Buf` of linear elements,
        // R-Kinds clause 5); without glue its fields decide.
        let inst = Ty::Named(name.as_str().into(), None, obj.targs.to_vec());
        if glue && self.idx.destr(&inst) == Destr::Linear {
            return Some(Monitor::Linear);
        }
        if obj.boxed || glue {
            return Some(Monitor::ExplicitDrop);
        }
        self.fields_owe(o)
    }

    /// What object `o`'s fields owe: linear if one is, else what one owes.
    fn fields_owe(&self, o: Id) -> Option<Monitor> {
        let mut field_mon = None;
        for v in self.objs[o].fields.iter().flatten() {
            match self.unmet_val(v) {
                Some(Monitor::Linear) => return Some(Monitor::Linear),
                Some(m) => field_mon = Some(m),
                None => {}
            }
        }
        field_mon
    }

    /// What a holder of `v` owes for it: a continuation makes its holder linear (R-Linear
    /// clause 6); the resume monitor judges one only where it is itself given up (`owes`).
    pub(super) fn unmet_val(&self, v: &Value<'p>) -> Option<Monitor> {
        match self.owes(v) {
            Some(Monitor::Resume) => Some(Monitor::Linear),
            m => m,
        }
    }

    /// What giving up `v` unconsumed leaves owed, by the monitor that judges it: resume for a
    /// fresh continuation or a queue or table holding one, linear for an empty one or a
    /// descriptor, explicit-drop for an unreleased owner, and what an object (`unmet`) or a live
    /// mutex's contents owe.
    pub(super) fn owes(&self, v: &Value<'p>) -> Option<Monitor> {
        match *v {
            Value::Obj(o) | Value::Rc(o) => self.unmet(o),
            Value::Cont(c) => self.conts[c].fresh().then_some(Monitor::Resume),
            Value::Queue(q) if self.queues[q].is_empty() => Some(Monitor::Linear),
            Value::Slots(t) if !self.tables[t].holds_conts(self.sims.len()) => {
                Some(Monitor::Linear)
            }
            Value::Queue(_) | Value::Slots(_) => Some(Monitor::Resume),
            Value::Fd(_) | Value::Group(..) => Some(Monitor::Linear),
            Value::Owner(r) => self.unreleased_owner(r).then_some(Monitor::ExplicitDrop),
            Value::Mutex(m) if self.mutexes[m].destroyed => None,
            Value::Mutex(m) => {
                (self.cells[self.mutexes[m].cell].val.as_ref()).and_then(|inner| self.owes(inner))
            }
            Value::Atomic(_)
            | Value::Ptr { .. }
            | Value::Mem { .. }
            | Value::Uninit(_)
            | plain!() => None,
        }
    }

    /// The resume monitor's verdict on giving up `v` as `how` says, `name`d or not.
    fn unresumed(&self, v: &Value<'p>, name: Option<&dyn fmt::Display>, how: &str) -> R<()> {
        match self.owes(v) {
            Some(Monitor::Resume) => viol(Monitor::Resume, owed_msg(v, Monitor::Resume, name, how)),
            _ => Ok(()),
        }
    }

    /// `discard` consumes only linear values (R-Linear): giving up a non-linear value that needs
    /// drop, or a box, leaves it undestroyed as surely as dropping it at scope exit. It runs
    /// nothing, so a linear value that owns drop glue, a box or an unreleased tracked owner
    /// (itself or in its fields) abandons them too.
    pub(super) fn discarded(&self, name: &str, v: &Value<'p>) -> R<()> {
        let Value::Obj(o) = *v else {
            return Ok(());
        };
        let obj = &self.objs[o];
        let ty = obj.kind.name();
        match self.unmet(o) {
            // Its own box is judged once it is given up (`eval`'s `Discard`).
            Some(Monitor::Linear) => {
                match (obj.fields.iter().flatten()).find_map(|f| self.abandoned(f)) {
                    Some(what) => viol(
                        Monitor::ExplicitDrop,
                        format!(
                            "`{name}: {ty}` is discarded owning {what}, which is never destroyed"
                        ),
                    ),
                    None => Ok(()),
                }
            }
            Some(m) => viol(
                m,
                format!("`{name}: {ty}` is discarded without being destroyed"),
            ),
            None => Ok(()),
        }
    }

    /// What giving `v` up without running anything abandons: a box, a struct with drop glue or
    /// an unreleased tracked owner, reached through owned fields; `None` if nothing.
    fn abandoned(&self, v: &Value<'p>) -> Option<String> {
        match *v {
            Value::Obj(o) => {
                let obj = &self.objs[o];
                if !obj.live() {
                    return None;
                }
                if obj.boxed {
                    return Some(format!("a `Box {}`", obj.kind.name()));
                }
                if let ObjKind::Struct(s) = obj.kind
                    && s.drop.is_some()
                {
                    return Some(format!("a `{}` with drop glue", s.name));
                }
                (obj.fields.iter().flatten()).find_map(|f| self.abandoned(f))
            }
            Value::Rc(o) if !self.objs[o].destroyed() => Some(match self.objs[o].kind {
                ObjKind::Rc(Count::Atomic) => "an `Arc` handle".into(),
                _ => "an `Rc` handle".into(),
            }),
            Value::Owner(r) if self.unreleased_owner(r) => {
                Some("an unreleased tracked or pool owner".into())
            }
            Value::Mutex(m) if !self.mutexes[m].destroyed => self.cells[self.mutexes[m].cell]
                .val
                .as_ref()
                .and_then(|inner| self.abandoned(inner)),
            _ => None,
        }
    }

    /// `forget` or `discard` gives up `v` (`leak`); an inline object's storage ends with the value
    /// (`end_inline`), while a box it leaked stays in its region.
    pub(super) fn give_up(&mut self, name: &str, v: Value<'p>) -> R<()> {
        let inline = v.object();
        self.leak(name, v)?;
        if let Some(o) = inline {
            self.end_inline(o);
        }
        Ok(())
    }

    /// `forget`/`discard`: ownership ends without destruction. Owned contents (inline fields,
    /// boxes) are leaked with it, so region release no longer counts them; abandoning a
    /// continuation is the resume monitor's.
    pub(super) fn leak(&mut self, name: &str, v: Value<'p>) -> R<()> {
        match v {
            Value::Obj(o) => {
                step!(
                    self,
                    StepKind::Leak {
                        obj: self.serial(o),
                        ty: self.ty(o),
                    }
                );
                self.objs[o].mark_leaked();
                let fields: Vec<Value<'p>> =
                    self.objs[o].fields.iter().flatten().cloned().collect();
                fields.into_iter().try_for_each(|f| self.leak(name, f))
            }
            // As an object's fields, the contents stay in place: a `leak_ref`'d mutex is still
            // locked through the reference it returns.
            Value::Mutex(m) => match self.cells[self.mutexes[m].cell].val.clone() {
                Some(inner) => self.leak(name, inner),
                None => Ok(()),
            },
            _ => self.unresumed(&v, Some(&name), "abandoned"),
        }
    }

    /// The capabilities drop glue `d` of `ty` takes, as `caps` says, for a value whose `home`
    /// is `home`: among those serving the region a parameter names (`home` the value's), the
    /// first of its instance; where none serves it, a `Free` of an owner's region is that
    /// owner's `free`, as the checker resolves them (`Checker::glue_cap`).
    fn drop_caps(
        &mut self,
        caps: &DropCaps<'_>,
        d: &DropDecl,
        ty: &str,
        tenv: &Env<'_>,
        home: Option<Id>,
    ) -> R<Vec<Id>> {
        let mut out = Vec::with_capacity(d.caps.len());
        for p in &d.caps {
            let args = self.cap_param_args(p, tenv);
            let serves = match p.region.as_deref() {
                Some(HOME) => home,
                Some(prelude::HEAP) => Some(HEAP_REGION),
                _ => None,
            };
            let fits = |i: Id| {
                self.inst_of(i, &p.effect, &args)
                    && serves.is_none_or(|r| self.insts[i].region == Some(r))
            };
            let found = match caps {
                DropCaps::Site(env) => env_caps(env).find(|&i| fits(i)),
                DropCaps::Pool(env, ids) => {
                    ids.iter().copied().chain(env_caps(env)).find(|&i| fits(i))
                }
            };
            if let Some(i) = found {
                out.push(i);
                continue;
            }
            if let Some(r) = serves
                && p.effect == Role::Free.effect()
                && self.regions[r].owned()
            {
                let mut inst = Inst::new(
                    InstKind::Region(r),
                    Role::Free.effect(),
                    Role::Free,
                    Vec::new(),
                    Vec::new(),
                );
                inst.region = Some(r);
                inst.active = true;
                out.push(self.push_inst(|_| inst));
                continue;
            }
            let e = crate::syntax::fmt_effect(&p.effect, &args);
            return viol(
                Monitor::Ambient,
                format!("the drop glue of `{ty}` uses `{e}`, and none is supplied"),
            );
        }
        Ok(out)
    }

    /// Runs the destruction of `v`; the result `()` is delivered to the current top frame.
    pub(super) fn destroy(&mut self, v: Value<'p>, caps: DropCaps<'p>) -> R<Mode<'p>> {
        match v {
            Value::Obj(o) => {
                step!(
                    self,
                    StepKind::Destroy {
                        obj: self.serial(o),
                        ty: self.ty(o),
                    }
                );
                self.check_obj(o)?;
                let kind = self.objs[o].kind;
                let ty = kind.name();
                let linear = match kind {
                    ObjKind::Struct(s) => s.destr == Destr::Linear,
                    ObjKind::Variant(e, _) => e.destr == Destr::Linear,
                    // Linear as its element (R-Array): an element that is linear.
                    ObjKind::Array(..) => self.fields_owe(o) == Some(Monitor::Linear),
                    ObjKind::Rc(_) | ObjKind::Cell | ObjKind::Dyn => false,
                };
                if linear {
                    return viol(
                        Monitor::Linear,
                        format!("linear `{ty}` is destroyed instead of consumed"),
                    );
                }
                let ObjKind::Struct(s @ StructDecl { drop: Some(d), .. }) = kind else {
                    return Ok(self.drop_fields(o, caps));
                };
                let tenv = type_env(None, &s.tparams, self.objs[o].targs.clone());
                let home = self.home_of(o);
                let ids = self.drop_caps(&caps, d, ty, &tenv, home)?;
                let env = bind(
                    &type_env(
                        cap_env(&d.caps, ids),
                        &s.tparams,
                        self.objs[o].targs.clone(),
                    ),
                    "self",
                    Bind::SelfObj(o),
                );
                self.identity_obj(o, || format!("the `{ty}` whose drop glue runs"))?;
                let scope = identity::Scope {
                    ambient: None,
                    home,
                    params: Vec::new(),
                    handled: Vec::new(),
                    installed: None,
                };
                let env = match scope.says(true) {
                    true => push(&env, Entry::Regions(Rc::new(scope))),
                    false => env,
                };
                step!(
                    self,
                    StepKind::Enter(Frame::Drop {
                        obj: self.serial(o),
                        ty
                    })
                );
                self.k.push(K::DropBody {
                    obj: o,
                    caps,
                    site: self.point,
                });
                Ok(self.block(&d.body, env))
            }
            Value::Rc(o) => self.destroy_rc(o, caps, RcDrop::Handle),
            Value::Owner(r) => {
                if matches!(
                    self.regions[r].class,
                    Some(RegionClass::Tracked | RegionClass::Pool)
                ) {
                    self.regions[r].start_release();
                    let items = (self.regions[r].tracked())
                        .filter(|&o| !self.objs[o].destroyed())
                        .map(|o| match self.objs[o].kind {
                            ObjKind::Rc(_) => Value::Rc(o),
                            _ => Value::Obj(o),
                        })
                        .collect();
                    self.k.push(DestroyList::frame(
                        items,
                        caps,
                        Value::Unit,
                        ListEnd::Release(r),
                    ));
                } else {
                    self.finish_release(r)?;
                }
                Ok(Mode::Ret(Value::Unit))
            }
            Value::Mutex(m) => {
                self.mutexes[m].destroyed = true;
                let c = self.mutexes[m].cell;
                self.cells[c].live = false;
                match self.cells[c].val.take() {
                    Some(inner) => self.destroy(inner, caps),
                    None => Ok(Mode::Ret(Value::Unit)),
                }
            }
            _ => {
                self.unresumed(&v, None, "destroyed")?;
                Ok(Mode::Ret(Value::Unit))
            }
        }
    }

    /// `destroy` of an `Rc` cell, `by` one of its handles or a tracked release. A handle is one
    /// fewer, and the last one runs the payload's glue and frees the cell. A release runs the
    /// glue of a cell whose glue has not run, whatever its count.
    pub(super) fn destroy_rc(&mut self, o: Id, caps: DropCaps<'p>, by: RcDrop) -> R<Mode<'p>> {
        match by {
            RcDrop::Release if self.objs[o].destroyed() => return Ok(Mode::Ret(Value::Unit)),
            RcDrop::Release => self.check_obj(o)?,
            RcDrop::Handle => {
                // During a release, a cell whose glue already ran only loses this handle
                // (native `rc_dec`).
                let glue_ran = self.objs[o].destroyed() && self.objs[o].count > 0;
                if glue_ran && (self.objs[o].region).is_some_and(|r| self.regions[r].releasing()) {
                    self.objs[o].drop_handle(&mut self.hb);
                    return Ok(Mode::Ret(Value::Unit));
                }
                self.check_obj(o)?;
                if !self.objs[o].drop_handle(&mut self.hb) {
                    return Ok(Mode::Ret(Value::Unit));
                }
            }
        }
        step!(
            self,
            StepKind::Destroy {
                obj: self.serial(o),
                ty: self.ty(o),
            }
        );
        Ok(self.drop_fields(o, caps))
    }

    /// After the user destructor: field drop glue in declaration order, then storage.
    pub(super) fn drop_fields(&mut self, o: Id, caps: DropCaps<'p>) -> Mode<'p> {
        let items = (self.objs[o].fields.iter_mut())
            .filter_map(Option::take)
            .filter(|v| {
                matches!(
                    v,
                    Value::Obj(_)
                        | Value::Owner(_)
                        | Value::Rc(_)
                        | Value::Queue(_)
                        | Value::Cont(_)
                        | Value::Mutex(_)
                )
            })
            .collect();
        self.consumed(o);
        let end = if self.objs[o].boxed {
            ListEnd::Reclaim(o)
        } else {
            ListEnd::Nothing
        };
        self.k
            .push(DestroyList::frame(items, caps, Value::Unit, end));
        Mode::Ret(Value::Unit)
    }

    /// `unbox[caps](b)` (docs/research/unbox.md): the payload of box `b` is moved out and the
    /// box's block reclaimed (`reclaim`, through `caps`), its glue not run. A struct, variant or
    /// array payload is the box's object (`box_value`): its fields move to a new inline object,
    /// so a borrow into the block is stale (object-liveness), as a cell's is; the payload is
    /// the value the reclaim's `K::DestroyList` delivers, so it is never owned twice.
    pub(super) fn unbox(&mut self, mut vals: Vec<Value<'p>>, caps: DropCaps<'p>) -> R<Mode<'p>> {
        let Some(Value::Obj(o)) = vals.pop() else {
            return ill("`unbox` takes a box");
        };
        if !self.objs[o].boxed {
            return ill("`unbox` of a value that is not a box");
        }
        self.check_obj(o)?;
        let kind = self.objs[o].kind;
        let fields = std::mem::take(&mut self.objs[o].fields);
        let payload = match kind {
            ObjKind::Cell => match fields.into_iter().next().flatten() {
                Some(v) => v,
                None => return ill("`unbox` of an empty box"),
            },
            // A byte store's bytes move with it.
            ObjKind::Array(_, _, Store::Bytes) => {
                let bytes = std::mem::take(&mut self.objs[o].bytes);
                Value::Obj(self.byte_array(bytes, true))
            }
            ObjKind::Struct(_) | ObjKind::Variant(..) | ObjKind::Array(..) => {
                let (targs, thread) = (self.objs[o].targs.clone(), self.objs[o].thread);
                Value::Obj(self.new_obj(kind, targs, fields, thread))
            }
            ObjKind::Rc(_) | ObjKind::Dyn => {
                return ill(format!("`unbox` of a `{}`", kind.name()));
            }
        };
        self.consumed(o);
        self.k.push(DestroyList::frame(
            VecDeque::new(),
            caps,
            payload,
            ListEnd::Reclaim(o),
        ));
        Ok(Mode::Ret(Value::Unit))
    }

    /// A box's storage reclaim performs `free⟨r⟩` of its lease on the capability the
    /// checker charges (R-DropRow clause 9): the first `Free` serving `r` of `destroy[caps]`,
    /// else the innermost in scope. A region owner frees its own storage.
    pub(super) fn reclaim(&mut self, o: Id, caps: &DropCaps<'_>) -> R<Mode<'p>> {
        let Some(r) = (self.objs[o].region).filter(|&r| !self.regions[r].owned()) else {
            return Ok(Mode::Ret(Value::Unit));
        };
        let ty = self.ty(o);
        step!(
            self,
            StepKind::Free {
                obj: self.serial(o),
                ty,
                region: r
            }
        );
        let cap = match caps {
            DropCaps::Site(env) => self.free_cap(env_caps(env), r),
            DropCaps::Pool(env, ids) => self.free_cap(ids.iter().copied().chain(env_caps(env)), r),
        };
        let Some(st) = self.objs[o].take_storage() else {
            return ill(format!("a `Box {ty}` on no storage"));
        };
        self.end_lease(st);
        match cap {
            Some(i) => self.perform(i, "free", vec![Self::lease_block(st)], None),
            None => viol(
                Monitor::Ambient,
                format!(
                    "reclaiming a `Box {ty}` needs a `Free` for its region, and none is supplied"
                ),
            ),
        }
    }

    pub(super) fn drop_all(
        &mut self,
        at: Option<Site<'p>>,
        name: &str,
        vals: Vec<Value<'p>>,
    ) -> R<()> {
        vals.into_iter().try_for_each(|v| self.dropped(at, name, v))
    }

    /// The region struct `o`'s `home` is, read off what a field typed in `home` holds (R-Home
    /// makes them agree): a pointer's allocation, a box's or `Rc`'s region, a `Gen`'s pool, or
    /// the home of a value homed there. `None` when no field holds such a value (an enum field
    /// in a variant without one): the run time has no other trace of a type's region, and the
    /// glue then resolves its capabilities by instance only.
    pub(super) fn home_of(&self, o: Id) -> Option<Id> {
        let ObjKind::Struct(s) = self.objs[o].kind else {
            return None;
        };
        let vals = &self.objs[o].fields;
        (s.fields.iter().zip(vals)).find_map(|(f, v)| self.home_in(&f.ty, v.as_ref()?))
    }

    /// The region `home` is, as value `v` of declared type `t` shows it.
    fn home_in(&self, t: &Ty, v: &Value<'p>) -> Option<Id> {
        match (t, v) {
            (Ty::Ptr(r, _), Value::Ptr { alloc, .. }) if r == HOME && backed(*alloc) => {
                Some(self.raw[*alloc].region)
            }
            (Ty::Boxed(r, _), Value::Obj(o)) | (Ty::Rc(_, r, _), Value::Rc(o)) if r == HOME => {
                self.objs[*o].region
            }
            (Ty::Gen(r, _), Value::Gen(g, ..)) if r == HOME => Some(*g),
            (Ty::Boxed(_, t), Value::Obj(o)) => self.home_in(t, &Value::Obj(*o)),
            (Ty::Named(_, h, args), Value::Obj(o)) => {
                if h.as_deref() == Some(HOME) {
                    return self.home_of(*o);
                }
                // Only the type arguments can name the outer `home`: the value's own fields
                // name its own home, which is another region.
                let own = |r: &str| {
                    if r == HOME {
                        "\0own".into()
                    } else {
                        r.to_string()
                    }
                };
                let (tparams, fields): (_, Vec<&Ty>) = match self.objs[*o].kind {
                    ObjKind::Struct(s) => (&s.tparams, s.fields.iter().map(|f| &f.ty).collect()),
                    ObjKind::Variant(e, var) => {
                        (&e.tparams, var.fields.iter().map(|f| &f.0).collect())
                    }
                    _ => return None,
                };
                let sub = subst_for(tparams, args);
                (fields.into_iter().zip(&self.objs[*o].fields)).find_map(|(ft, fv)| {
                    self.home_in(&ft.map_regions(&own).subst_ty(&sub), fv.as_ref()?)
                })
            }
            _ => None,
        }
    }

    /// Writes `v` to `p`, for the assignment `at`, which drops the value overwritten.
    pub(super) fn write(&mut self, p: &Place<'p>, v: Value<'p>, at: &'p Expr) -> R<()> {
        let (s, deeper) = self.walk_open(p)?;
        let at = Some(Site::At(at));
        if let Slot::Whole(o) = s {
            let old = self.replace_whole(o, v)?;
            self.stamp_write(&Place::at(Root::Obj(o)))?;
            return self.dropped(at, "assigned-over value", old);
        }
        if let Slot::RawSlice(..) | Slot::Len(_) = s {
            return ill("a slice view is not assignable");
        }
        if let Slot::Raw(a, k) = s {
            // Initialising a raw slot is `ptr_write`'s job; a write through a borrow overwrites
            // an initialised slot, and that value must not need destroying.
            self.raw_init(a, k)?;
            if let Some(old) = self.raw[a].slot(k)
                && self.owes(old).is_some()
            {
                return viol(
                    Monitor::Raw,
                    "a write through a borrow over a raw slot holding a value that must be destroyed",
                );
            }
        }
        self.race(s, Acc::Write)?;
        let via = self.via.get();
        let views = self.viewed_at(s);
        self.stamp_write(deeper.as_ref().unwrap_or(p))?;
        if let Some(old) = self.store_over(s, v, views) {
            self.dropped(at, "assigned-over value", old)?;
        }
        // What the slot now holds is read field by field through a borrow (decision 2281).
        self.via.set(via);
        self.held_access(s, Acc::Write)?;
        Ok(())
    }

    /// `e.f` (`at`) on a temporary: the field is moved out and the rest of the temporary dies.
    /// The projection auto-dereferences every box `new[c] (e)` made (a cell) on the way; each is
    /// the temporary's own and dies with it (W-ExplicitDrop clause 4).
    pub(super) fn project(&mut self, v: Value<'p>, field: &str, at: &'p Expr) -> R<Mode<'p>> {
        let Value::Obj(mut o) = v else {
            return ill(format!("`.{field}` of a value that is not a struct"));
        };
        self.check_obj(o)?;
        let mut cell = false;
        while let ObjKind::Cell = self.objs[o].kind {
            let Some(Value::Obj(inner)) = self.objs[o].fields[0].take() else {
                return ill(format!("`.{field}` of a box not holding a struct"));
            };
            (o, cell) = (inner, true);
            self.check_obj(o)?;
        }
        let ObjKind::Struct(s) = self.objs[o].kind else {
            return ill(format!("`{}` has no field `{field}`", self.ty(o)));
        };
        let j = self.struct_field(s, field)?;
        let Some(x) = self.objs[o].fields[j].take() else {
            return viol(Monitor::ObjectLiveness, "a moved-out place is read");
        };
        self.touch(&x)?;
        let rest: Vec<(usize, Value<'p>)> = (self.objs[o].fields.iter_mut().enumerate())
            .filter_map(|(j, f)| f.take().map(|f| (j, f)))
            .collect();
        for (j, f) in rest {
            self.dropped(Some(Site::At(at)), s.fields[j].name.as_str(), f)?;
        }
        let ty = &s.name;
        if s.destr == Destr::Linear {
            return viol(
                Monitor::Linear,
                format!("linear temporary `{ty}` is consumed only in part"),
            );
        }
        if cell || self.objs[o].boxed || s.drop.is_some() {
            return viol(
                Monitor::ExplicitDrop,
                format!("temporary `{ty}` is not destroyed"),
            );
        }
        self.end_inline(o);
        Ok(Mode::Ret(x))
    }

    pub(super) fn finish_release(&mut self, r: Id) -> R<()> {
        if self.regions[r].released() {
            return Ok(());
        }
        self.regions[r].mark_released();
        step!(self, StepKind::RegionRelease { region: r });
        // What `Rc` cells left in a cycle hold leaks with the region (R-RegionRef clause 10).
        let (cyc, raws) = self.kept_to_the_end(r);
        // An owned allocation the region holds: a box placed in it, or one a live cell of it
        // points to (`alloc_ref(a, b)` with `b` a box).
        let live = |o: Id| self.objs[o].boxed && self.objs[o].live() && !cyc.contains(&o);
        let live_box = self.regions[r].objs.iter().any(|&o| {
            let obj = &self.objs[o];
            live(o)
                || (matches!(obj.kind, ObjKind::Cell) && obj.live() && !cyc.contains(&o))
                    && matches!(obj.fields.first(), Some(Some(Value::Obj(b))) if live(*b))
        });
        if live_box {
            return viol(
                Monitor::RegionLiveness,
                "a region is released while an owned allocation in it is live",
            );
        }
        // Storage released without destruction (an arena's) must hold nothing
        // that needed it: tracked releases destroyed theirs first, and `leak_ref` gave its up.
        // A node `gen_free` moved out of a pool (`region` cleared) is its caller's to destroy.
        for &o in &self.regions[r].objs {
            if self.objs[o].region != Some(r) || cyc.contains(&o) {
                continue;
            }
            let ty = self.ty(o);
            match self.unmet(o) {
                Some(Monitor::Linear) => {
                    return viol(
                        Monitor::Linear,
                        format!("linear `{ty}` is unconsumed when its region is released"),
                    );
                }
                Some(m) => {
                    return viol(
                        m,
                        format!("`{ty}` is released with its region without being destroyed"),
                    );
                }
                None => {}
            }
        }
        if self.raw_held(r, &raws) {
            return viol(
                Monitor::Raw,
                "a region is released with an unfreed raw allocation holding a value that must be destroyed",
            );
        }
        // The region's storage is gone, and with it what its objects and raw allocations held:
        // a later access through a borrow or a raw pointer into it is an access of freed
        // storage. The objects stay, released, for such an access to find.
        for j in 0..self.regions[r].objs.len() {
            let o = self.regions[r].objs[j];
            if self.objs[o].region == Some(r) {
                self.free_contents(o, Monitor::RegionLiveness);
            }
        }
        for j in 0..self.regions[r].raws.len() {
            let a = self.regions[r].raws[j];
            if !self.raw[a].freed {
                self.free_raw(a, Monitor::RegionLiveness);
            }
        }
        // What the owner took from its backing goes back to it.
        self.release_owner_storage(r)
    }

    /// Whether a live raw allocation of region `r`, other than the `leaked` ones a cycle of `Rc`
    /// cells holds (`kept_to_the_end`), holds an initialised value that must be destroyed.
    pub(super) fn raw_held(&self, r: Id, leaked: &HashSet<Id>) -> bool {
        self.regions[r].raws.iter().any(|&a| {
            let raw = &self.raw[a];
            !raw.freed && !leaked.contains(&a) && raw.slots.values().any(|v| self.owes(v).is_some())
        })
    }

    /// Initialises slot `index`; the value it overwrites must not need destroying.
    pub(super) fn raw_put(&mut self, a: usize, index: usize, v: Value<'p>, op: &str) -> R<()> {
        if self.leased_byte(a, index) {
            return viol(
                Monitor::Raw,
                format!("`{op}` over storage lent to a live allocation"),
            );
        }
        if let Some(old) = self.slot_val(Slot::Raw(a, index))
            && self.owes(old).is_some()
        {
            return viol(
                Monitor::Raw,
                format!("`{op}` over an initialised slot holding a value that must be destroyed"),
            );
        }
        self.set_slot(Slot::Raw(a, index), Some(v));
        // The stamp's walk is no access: an access through a pointer that carries a tag stays
        // through it (`Value::Ptr::via`), not the root's; one through a pointer with none is
        // left the root's, a route around every activation (decision 9135).
        let via = self.via.get();
        let stamped = self.stamp_write(&Place::at(Root::Raw(a, index)));
        if !super::alias::untracked(via) {
            self.via.set(via);
        }
        stamped
    }
}
