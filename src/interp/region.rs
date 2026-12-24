//! Regions and their owners: creation, placement, release, and the generation-checked slots of
//! a `pool` region (`gen_*`).

use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A region owner of `class`: `arena[c]()`, `tracked_arena[c]()` or `pool[c]()`.
    pub(super) fn new_owner(&mut self, class: RegionClass, backing: Id) -> Mode<'p> {
        let class = Some(class);
        let region = self.new_region(class);
        self.regions[region].back_with(backing);
        self.owners_made = true;
        if self.walk.is_some() {
            self.regions[region].made_in = self.current_scope();
        }
        step!(self, StepKind::RegionNew { region, class });
        Mode::Ret(Value::Owner(region))
    }

    pub(super) fn new_region(&mut self, class: Option<RegionClass>) -> Id {
        self.regions.push(Region::new(class))
    }

    /// An allocation into region `r` needs it unreleased.
    pub(super) fn live_region(&self, r: Id, msg: &str) -> R<()> {
        if self.regions[r].released() {
            return viol(Monitor::RegionLiveness, msg);
        }
        Ok(())
    }

    /// Places object `o` in region `r`; a `track`ed one is destroyed at a tracked or pool
    /// release.
    pub(super) fn place_in(&mut self, o: Id, r: Id, track: bool) {
        self.objs[o].region = Some(r);
        self.regions[r].place(o, track);
        step!(
            self,
            StepKind::Alloc {
                obj: self.serial(o),
                ty: self.ty(o),
                region: r,
            }
        );
    }

    /// The region a capability argument `[a.alloc]`/`[a.free]` serves (`region_cap`).
    pub(super) fn region_named(&mut self, env: &Env<'_>, name: &str) -> R<Id> {
        let v = match lookup(env, name) {
            Some(Bind::Cell(c)) => match self.cell_val(c)? {
                Value::Ref(p, _) => self.peek(&p)?,
                v => v,
            },
            _ => return ill(format!("`{name}` is not a region owner in scope")),
        };
        match v {
            Value::Owner(r) => Ok(r),
            _ => ill(format!("`{name}` is not a region owner")),
        }
    }

    /// The region of the owner operand `e` (`alloc_ref(a, v)`, `gen_new(c.nodes, v)`): the
    /// owner its place holds or borrows, through every borrow, as its type's brand names it
    /// (R-Home clause 6, `Ty::owner_brand`).
    pub(super) fn owner_at(&mut self, env: &Env<'p>, e: &'p Expr) -> R<Id> {
        let mut v = self.peek(&self.place(e, env)?)?;
        while let Value::Ref(p, _) = v {
            v = self.peek(&p)?;
        }
        match v {
            Value::Owner(r) => Ok(r),
            _ => ill("an owner operand holds no region owner"),
        }
    }

    /// R-GenCheck at a place through `*[pa] g`: each `Gen` handle on its path is checked
    /// against its pool before the access, innermost first. `Some` is the panic a stale handle
    /// raises (a generation violation with no `Panic`), which drops the stored value `pending`.
    pub(super) fn gen_guard(
        &mut self,
        e: &'p Expr,
        env: &Env<'p>,
        pending: &mut Option<Value<'p>>,
    ) -> R<Option<Mode<'p>>> {
        match &e.kind {
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => self.gen_guard(b, env, pending),
            ExprKind::Deref(b, caps) => {
                if let Some(m) = self.gen_guard(b, env, pending)? {
                    return Ok(Some(m));
                }
                let handle = self.place(b, env)?;
                let Value::Gen(r, slot, generation) = self.peek(&handle)? else {
                    return Ok(None);
                };
                if self.regions[r].released() {
                    return viol(
                        Monitor::RegionLiveness,
                        "handle used after its pool was released",
                    );
                }
                self.access(Loc::PoolSlot(r, slot), Acc::Read)?;
                if self.regions[r].pool.get(slot, generation).is_some() {
                    return Ok(None);
                }
                let caps = self.cap_args(env, caps)?;
                if !caps.is_empty()
                    && let Some(v) = pending.take()
                {
                    self.k.push(K::Trapped {
                        val: v,
                        env: env.clone(),
                    });
                }
                let what = "stale `Gen` handle dereferenced";
                self.gen_bad(&caps, what, "stale", env.clone()).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn unreleased_owner(&self, r: Id) -> bool {
        matches!(
            self.regions[r].class,
            Some(RegionClass::Tracked | RegionClass::Pool)
        ) && !self.regions[r].released()
    }

    pub(super) fn gen_op(
        &mut self,
        op: GenOp,
        args: &'p [Expr],
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        match op {
            GenOp::New => {
                let r = self.owner_at(&env, &args[0])?;
                self.live_region(r, "allocation into a released region")?;
                if self.regions[r].class != Some(RegionClass::Pool) {
                    return ill(format!("`{name}` takes a pool region owner"));
                }
                let v = vals.pop().expect("arg");
                // The node's storage comes from the pool's backing (research/alloc-storage.md §2.4).
                let layout = self.value_layout(&v);
                self.pool_node(r, layout, Pooled::Gen { v })
            }
            GenOp::Get => {
                let Some(Value::Gen(r, slot, generation)) = vals.pop() else {
                    return ill("`gen_get` takes a `Gen` handle");
                };
                if self.regions[r].released() {
                    return viol(
                        Monitor::RegionLiveness,
                        "handle read after its pool was released",
                    );
                }
                self.access(Loc::PoolSlot(r, slot), Acc::Read)?;
                let Some(o) = self.regions[r].pool.get(slot, generation) else {
                    return self.gen_bad(&caps, "stale `Gen` handle dereferenced", "stale", env);
                };
                self.check_obj(o)?;
                let raw = if let ObjKind::Cell = self.objs[o].kind {
                    let Some(val) = self.objs[o].fields[0].clone() else {
                        return viol(Monitor::ObjectLiveness, "a moved-out place is read");
                    };
                    val
                } else {
                    Value::Obj(o)
                };
                if !self.copyable(&raw) {
                    return viol(
                        Monitor::ObjectLiveness,
                        "non-copy value read through `gen_get`",
                    );
                }
                let v = self.copy(&raw)?;
                self.touch(&v)?;
                Ok(Mode::Ret(v))
            }
            GenOp::Set => {
                let new_val = vals.pop().expect("val");
                let Some(Value::Gen(r, slot, generation)) = vals.pop() else {
                    return ill("`gen_set` takes a `Gen` handle");
                };
                if self.regions[r].released() {
                    return viol(
                        Monitor::RegionLiveness,
                        "handle written after its pool was released",
                    );
                }
                self.access(Loc::PoolSlot(r, slot), Acc::Write)?;
                let Some(o) = self.regions[r].pool.get(slot, generation) else {
                    if !caps.is_empty() {
                        self.k.push(K::Trapped {
                            val: new_val,
                            env: env.clone(),
                        });
                    }
                    return self.gen_bad(&caps, "stale `Gen` handle dereferenced", "stale", env);
                };
                self.check_obj(o)?;
                let old = if let ObjKind::Cell = self.objs[o].kind {
                    let Some(old) = self.objs[o].fields[0].replace(new_val) else {
                        return viol(Monitor::ObjectLiveness, "a moved-out place is read");
                    };
                    old
                } else {
                    if !matches!(new_val, Value::Obj(_)) {
                        return ill("`gen_set` replacement does not match slot type");
                    }
                    self.replace_whole(o, new_val)?
                };
                self.touch(&old)?;
                Ok(Mode::Ret(old))
            }
            GenOp::Free | GenOp::Live => {
                let r = self.owner_at(&env, &args[0])?;
                if self.regions[r].released() {
                    return viol(
                        Monitor::RegionLiveness,
                        "pool accessed after it was released",
                    );
                }
                if self.regions[r].class != Some(RegionClass::Pool) {
                    return ill(format!("`{name}` takes a pool region owner"));
                }
                let Some(Value::Gen(gr, slot, generation)) = vals.pop() else {
                    return ill(format!("`{name}` takes a `Gen` handle"));
                };
                if op == GenOp::Live {
                    if gr == r {
                        self.access(Loc::PoolSlot(r, slot), Acc::Read)?;
                    }
                    let live = gr == r && self.regions[r].pool.get(slot, generation).is_some();
                    return Ok(Mode::Ret(Value::Bool(live)));
                }
                if gr != r {
                    return self.gen_bad(&caps, "foreign `Gen` handle freed", "foreign", env);
                }
                self.access(Loc::Allocator(r), Acc::Write)?;
                self.access(Loc::PoolSlot(r, slot), Acc::Write)?;
                let Some(o) = self.regions[r].pool.free(slot, generation) else {
                    return self.gen_bad(&caps, "stale `Gen` handle freed", "stale", env);
                };
                self.check_obj(o)?;
                if let Some(st) = self.objs[o].take_storage() {
                    self.pool_node_free(r, st)?;
                }
                let val = if let ObjKind::Cell = self.objs[o].kind {
                    self.objs[o].mark_destroyed();
                    let Some(val) = self.objs[o].fields[0].take() else {
                        return viol(Monitor::ObjectLiveness, "a moved-out place is read");
                    };
                    self.consumed(o);
                    val
                } else {
                    self.objs[o].region = None;
                    let reg = &mut self.regions[r];
                    reg.untrack(o);
                    Value::Obj(o)
                };
                self.touch(&val)?;
                Ok(Mode::Ret(val))
            }
        }
    }

    /// `gen_new` of `v` in pool `r`, its node's storage `st` taken: the handle to it.
    pub(super) fn gen_placed(&mut self, r: Id, v: Value<'p>, st: Lease) -> R<Mode<'p>> {
        // A box is a pointer the node holds, not the node (`Gen[p] Box[r] T`).
        let o = match v {
            Value::Obj(o) if !self.objs[o].boxed => o,
            other => self.new_obj(ObjKind::Cell, Vec::new(), vec![Some(other)], None),
        };
        self.objs[o].on_storage(st);
        self.place_in(o, r, true);
        self.access(Loc::Allocator(r), Acc::Write)?;
        let (slot, generation) = self.regions[r].pool.alloc(o);
        self.access(Loc::PoolSlot(r, slot), Acc::Write)?;
        Ok(Mode::Ret(Value::Gen(r, slot, generation)))
    }

    /// A stale or foreign `Gen` handle: a panic with `Panic` in scope, else a generation violation.
    fn gen_bad(&mut self, caps: &[Id], what: &str, kind: &str, env: Env<'p>) -> R<Mode<'p>> {
        if caps.is_empty() {
            return viol(
                Monitor::Generation,
                format!("{what} with no `Panic` capability"),
            );
        }
        self.trigger_panic(caps, &format!("{kind} pool handle"), env)
    }
}
