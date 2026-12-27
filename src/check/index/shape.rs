//! What a value of a type can hold that runs code (R-BoundSupply clause 2): the one `Ty` walk
//! every question of what a type carries reads (`Index::carrier_shape`), memoised by type.

use super::*;
use std::sync::Arc;

/// What a value of a type can hold that runs code (R-BoundSupply clause 2), by one walk listing
/// every `Ty` variant (`Index::carrier_shape`): what every question of what a type carries reads.
/// What runs is a backing: a region owner's or a `Slots` table's `Alloc`. A `dyn` box holds
/// none: its body uses only the capabilities each call supplies and its captures hold no owner
/// (R-Dyn clauses 2-3), and its storage is its region's, freed through that region's `Free` or
/// with the region (R-DropRow clause 9).
#[derive(Debug, Default)]
pub(in crate::check) struct Shape {
    /// Whether it can hold a backed instance by its own making, not through a borrow or a type
    /// parameter: a region owner or `Slots` table, through fields and owning, region or raw
    /// pointers (a `Buf`'s elements) and slice views (`Carry::owned`, R-HandOut clause 4).
    pub(in crate::check) instance: bool,
    /// Whether it can hold a region owner so, outside a `Mutex` (whose payload is written only
    /// under its lock, R-SharedState clause 3): storage whose allocator state an allocation
    /// through it writes (`Index::holds_owner`, R-Owner clause 12).
    pub(in crate::check) owner: bool,
    /// Whether destroying it destroys a region owner it holds, by value or through an owning
    /// pointer, not one behind a handle, or a value of a clause's answer type `R`, which a
    /// `with` may make an owner (R-Owner clause 8): what dropping a value with no `destroy`
    /// releases (R-Owner clause 10).
    pub(in crate::check) releases: bool,
    /// The homes it names only in owned structs it holds, at any depth, by value or through an
    /// owning pointer (R-Home clause 15): regions that move and end with that part. One a part
    /// outside such a struct names too is not among them: that part outlives the struct where
    /// it is overwritten, moved out or never there (`Index::held_regions`).
    pub(in crate::check) homes: Vec<String>,
    /// Whether it can hold or borrow a backed instance (an owner or `Slots` table) by its own
    /// making or through any number of borrows, a borrow field's among them (R-Owner clause 8:
    /// a value that "is, holds or borrows one"): what `Index::carry` reads, so every question of
    /// what a value carries looks as deep. A parameter of the type whose owner's backing the
    /// body runs is one its summary lists (`enters_backings`, R-Owner clause 9; hole 7280); a
    /// table's backing runs only in its handler's clauses (R-ContCapture), so no body enters a
    /// backing through one it was handed (decision 7346).
    pub(in crate::check) handed: bool,
}

/// What a value of a type may carry into code handed it (`Index::carry`), one answer read by
/// every site: what code using it may run (`any`), what releasing it releases (`released`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::check) struct Carry {
    /// It is, holds or borrows a backed instance, through any number of borrows
    /// (`Shape::handed`).
    pub(in crate::check) held: bool,
    /// It holds one by its own making, not through a borrow (`Shape::instance`): what its
    /// release releases (decision 7168: destroying a value never releases what it borrows).
    pub(in crate::check) owned: bool,
    /// It names a type parameter or the answer type `R` an instantiation may make one: what
    /// that makes it is its instantiating code's, which sees the instance (R-Owner clause 7).
    pub(in crate::check) generic: bool,
}

impl Carry {
    /// Whether code handed the value may run what it carries (`Index::may_carry`).
    pub(in crate::check) fn any(self) -> bool {
        self.held || self.generic
    }
    /// Whether releasing the value may release an instance, entering its backing.
    pub(in crate::check) fn released(self) -> bool {
        self.owned || self.generic
    }
}

/// Where the shape walk stands: how the value holds what is here.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct At {
    /// By value, or through an owning pointer, release list or type argument: destroying the
    /// value destroys it.
    owned: bool,
    /// Through a field or pointer the value is made of, not a borrow or a type argument only:
    /// the instances it holds are the value's own (`Shape::instance`).
    made: bool,
    /// Not in a `Mutex` payload (`Shape::owner`).
    unlocked: bool,
    /// Through a borrow: what it reaches there is handed, not made (`Shape::handed`).
    lent: bool,
}

/// The regions a value's parts name (`Index::homes_in`): the homes of the owned structs it
/// holds, and those named outside every owned struct of that home.
#[derive(Default)]
struct Homes {
    own: Vec<String>,
    named: Vec<String>,
    /// The instances walked, each with the homes of the owned structs around it: a part named
    /// inside one owned struct is walked again beside it, where its regions count.
    seen: FxSet<(Ty, Vec<String>)>,
}

impl Homes {
    fn name(&mut self, regions: Vec<String>, within: &[String]) {
        (self.named).extend(regions.into_iter().filter(|r| !within.contains(r)));
    }
}

impl Index<'_> {
    /// The shape of `ty` (`Shape`), memoised by type. A recursive type is walked once per
    /// instance, or once per declaration in a program with an expansive cycle (W-Type), whose
    /// instances never repeat (as `Index::seen_key` keys them).
    pub(in crate::check) fn carrier_shape(&self, ty: &Ty) -> Arc<Shape> {
        if let Some(s) = self.shapes.read().expect("shape memo").get(ty) {
            return s.clone();
        }
        let mut out = Shape::default();
        let at = At {
            owned: true,
            made: true,
            unlocked: true,
            lent: false,
        };
        self.shape_in(ty, at, &mut out, &mut FxSet::default());
        // An expansive program's instances never repeat: its values own no home.
        if self.finite() {
            let mut homes = Homes::default();
            self.homes_in(ty, &[], &mut homes);
            let Homes { mut own, named, .. } = homes;
            own.retain(|r| !named.contains(r));
            out.homes = own;
        }
        let s = Arc::new(out);
        (self.shapes.write().expect("shape memo")).insert(ty.clone(), s.clone());
        s
    }

    /// Whether struct `n`'s own glue destroys what its raw pointers reach (a `Buf`'s elements):
    /// it owns them as it does a field.
    fn destroys_elements(&self, n: &str) -> bool {
        let mut any = false;
        if let Some(d) = self.struct_decl(n).and_then(|s| s.drop.as_ref()) {
            walk_block(&d.body, &mut |e| {
                any |= matches!(&e.kind, ExprKind::Call { callee, .. }
                    if Builtin::from_name(callee) == Some(Builtin::Raw(RawOp::DestroyRaw)));
            });
        }
        any
    }

    /// The regions the parts of a value of type `ty` name (`Shape::homes`), `ty` inside owned
    /// structs of the homes `within`.
    fn homes_in(&self, ty: &Ty, within: &[String], out: &mut Homes) {
        match ty {
            Ty::Mutex(t) | Ty::Array(_, t) => self.homes_in(t, within, out),
            Ty::Boxed(r, t) | Ty::Rc(_, r, t) => {
                out.name(vec![r.clone()], within);
                self.homes_in(t, within, out);
            }
            Ty::Named(n, home, args) if home.is_some() || !args.is_empty() => {
                let home = home.as_deref().unwrap_or(HOME);
                // An argument's `home` is the enclosing declaration's, not this one's.
                let clash = home != HOME && {
                    let mut named = Vec::new();
                    args.iter().for_each(|a| a.regions(&mut named));
                    named.iter().any(|r| r == HOME)
                };
                if clash {
                    let mut held = Vec::new();
                    ty.held_regions(&mut held);
                    return out.name(held, within);
                }
                let mut within = Cow::Borrowed(within);
                if self.owned(n) {
                    out.own.push(home.to_string());
                    // A field of a parameter's type names no home, so its value may leave.
                    for a in args {
                        self.homes_in(a, &within, out);
                    }
                    if let Err(at) = within.binary_search_by(|r| r.as_str().cmp(home)) {
                        within.to_mut().insert(at, home.to_string());
                    }
                }
                if !out.seen.insert((ty.clone(), within.to_vec())) {
                    return;
                }
                let elements = self.destroys_elements(n);
                for f in self.fields_homed(n, Some(home), args).unwrap_or_default() {
                    match f {
                        Ty::Ptr(r, t) if elements => {
                            out.name(vec![r], &within);
                            self.homes_in(&t, &within, out);
                        }
                        f => self.homes_in(&f, &within, out),
                    }
                }
            }
            _ => {
                let mut held = Vec::new();
                ty.held_regions(&mut held);
                out.name(held, within);
            }
        }
    }

    fn shape_in(&self, ty: &Ty, at: At, out: &mut Shape, seen: &mut FxSet<(String, Vec<Ty>, At)>) {
        match ty {
            // Through a borrow it holds no instance of its own, though it hands what it reaches
            // (`Shape::handed`).
            Ty::Borrow(_, t, _) => {
                let at = At {
                    owned: false,
                    made: false,
                    lent: true,
                    ..at
                };
                self.shape_in(t, at, out, seen)
            }
            // Through a region or raw pointer, a view or a handle, it holds the instances
            // there, never destroys them.
            Ty::RRef(_, t) | Ty::Ptr(_, t) | Ty::Slice(t) | Ty::Gen(_, t) => {
                self.shape_in(t, At { owned: false, ..at }, out, seen)
            }
            Ty::Mutex(t) => self.shape_in(
                t,
                At {
                    unlocked: false,
                    ..at
                },
                out,
                seen,
            ),
            Ty::Boxed(_, t) | Ty::Rc(_, _, t) | Ty::Array(_, t) => self.shape_in(t, at, out, seen),
            // Releasing a tracked or pool owner runs the glue of what it lists (R-Owner clause 5).
            Ty::Owner(class, _, ts) => {
                out.instance |= at.made;
                out.handed |= at.made || at.lent;
                out.owner |= at.made && at.unlocked;
                out.releases |= at.made && at.owned;
                if matches!(class, RegionClass::Tracked | RegionClass::Pool) {
                    for t in ts {
                        self.shape_in(t, at, out, seen);
                    }
                }
            }
            Ty::Slots(..) | Ty::NewSlots => {
                out.instance |= at.made;
                out.handed |= at.made || at.lent;
            }
            Ty::Named(n, _, args) => {
                let key = match self.finite() {
                    true => (n.to_string(), args.clone(), at),
                    false => (n.to_string(), Vec::new(), at),
                };
                if !seen.insert(key) {
                    return;
                }
                for f in self.fields_at(n, args).unwrap_or_default() {
                    self.shape_in(&f, at, out, seen);
                }
                // A type argument's glue may destroy its values from raw storage (`Buf<T>`'s
                // elements), an owner among them, though no field names them.
                if at.owned {
                    for a in args {
                        self.shape_in(a, At { made: false, ..at }, out, seen);
                    }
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
            | Ty::Fn(_)
            | Ty::Dyn(..) => {}
            // What an instantiation makes it is its instantiating code's: out of view here
            // (R-BoundSupply clause 4), carried where that code destroys it (`destroyed_tparams`).
            Ty::Answer(k) => out.releases |= at.made && at.owned && !k.copy,
            Ty::Param(_) => {}
        }
    }
}
