//! Objects, cells and places: allocating them, walking a place to its slot, and reading,
//! copying, moving and writing through it under the liveness, loan and migration monitors.

use super::alias::Foot;
use super::*;
use crate::check::Alias;
use std::mem;

/// A run's first frozen-referent hit (`M::frozen`): its violation, and the span, trace length
/// and stdout length the run had when it was noted.
#[derive(Clone)]
pub(super) struct FrozenHit {
    raw: bool,
    /// Of a `static`'s storage, which `unsafe` code alone reaches: what follows, a false fact
    /// among it, follows from that code's broken obligation (R-UnsafeScope clause 5).
    in_static: bool,
    detail: String,
    span: Span,
    trace: usize,
    stdout: usize,
}

/// Where an object a view or span names is held in place (`M::homes`, `M::set_home`): the place,
/// and each object on its path that holds the next one there, with the field it holds it in and
/// the index of the path step that names that field.
#[derive(Clone)]
pub(super) struct Home<'p> {
    at: Place<'p>,
    held: Vec<(Id, usize, usize)>,
}

/// A view made of an array (`array_view`) a place holds in place, as `M::viewed` finds it: the
/// elements lie in the place's storage, which a store over the place does not end, so the view is
/// of the array it holds after (`M::reseat`).
pub(super) struct Viewed<'p> {
    /// The fields and elements from the place's value down to the array.
    path: Vec<usize>,
    /// The view's allocation, and the array it is of.
    view: Id,
    of: Id,
    /// Where the array was recorded as held (`Home::at`).
    at: Option<Place<'p>>,
}

/// The declared index of each field a literal gives: every field once (W-Arity, W-Name).
pub(super) fn literal_slots(s: &StructDecl, fields: &[FieldInit]) -> R<Vec<usize>> {
    let mut slots = Vec::with_capacity(fields.len());
    for f in fields {
        let Some(j) = s.fields.iter().position(|d| d.name == f.name) else {
            return ill(format!("`{}` has no field `{}`", s.name, f.name));
        };
        if slots.contains(&j) {
            return ill(format!("field `{}` is given twice", f.name));
        }
        slots.push(j);
    }
    if let Some(missing) = (0..s.fields.len()).find(|j| !slots.contains(j)) {
        return ill(format!(
            "this `{}` literal does not give field `{}`",
            s.name, s.fields[missing].name
        ));
    }
    Ok(slots)
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    pub(super) fn new_cell(&mut self, name: &'p str, v: Value<'p>) -> Id {
        self.cells.push(Cell {
            name,
            val: Some(v),
            live: true,
            stamp: 0,
        })
    }

    /// An object holding `fields`; it and each field count one slot against `MAX_MEMORY`.
    pub(super) fn new_obj(
        &mut self,
        kind: ObjKind<'p>,
        targs: Vec<Ty>,
        fields: Vec<Option<Value<'p>>>,
        thread: Option<Thread>,
    ) -> Id {
        let charged = SLOT_BYTES * (1 + fields.len());
        self.mem += charged;
        let serial = self.objs.made();
        self.objs
            .push(Obj::new(kind, targs, fields, thread, charged, serial))
    }

    /// The number a trace shows for object `o` (`Obj::serial`).
    pub(super) fn serial(&self, o: Id) -> usize {
        self.objs[o].serial
    }

    /// The type name of object `o`, as steps and messages show it.
    pub(super) fn ty(&self, o: Id) -> &'p str {
        self.objs[o].kind.name()
    }

    /// A struct from a literal's values; `slots[i]` is the declared field of value `i`.
    pub(super) fn struct_obj(
        &mut self,
        s: &'p StructDecl,
        targs: Vec<Ty>,
        slots: Rc<[usize]>,
        vals: Vec<Value<'p>>,
    ) -> Id {
        let thread = s.affine.then_some(self.thread);
        let mut fields = vec![None; s.fields.len()];
        for (&j, v) in slots.iter().zip(vals) {
            fields[j] = Some(v);
        }
        self.new_obj(ObjKind::Struct(s), targs, fields, thread)
    }

    /// A variant from a literal's values. `targs` are the enum's type arguments where the
    /// creator knows them (a literal, a thawed `const`): `comptime match` reads them, and a
    /// boxed variant's layout.
    pub(super) fn variant_obj(
        &mut self,
        e: &'p EnumDecl,
        v: &'p VariantDecl,
        targs: Vec<Ty>,
        vals: Vec<Value<'p>>,
    ) -> Id {
        let thread = e.affine.then_some(self.thread);
        let fields = vals.into_iter().map(Some).collect();
        self.new_obj(ObjKind::Variant(e, v), targs, fields, thread)
    }

    /// `Some(v)` or `None` of `Option<payload>`: the type argument rides on the object, as a
    /// literal's does, so `comptime match` reflects the payload at its type.
    pub(super) fn option_val(&mut self, payload: Ty, some: Option<Value<'p>>) -> Value<'p> {
        let ((en, vdecl), vals) = match some {
            Some(v) => (self.prep.some, vec![v]),
            None => (self.prep.none, Vec::new()),
        };
        Value::Obj(self.variant_obj(en, vdecl, vec![payload], vals))
    }

    /// `Ok(v)` or `Err(v)` of `Result<ok, err>`, typed as `option_val`'s.
    pub(super) fn result_val(
        &mut self,
        [ok, err]: [Ty; 2],
        res: Result<Value<'p>, Value<'p>>,
    ) -> Value<'p> {
        let ((en, vdecl), val) = match res {
            Ok(v) => (self.prep.ok, v),
            Err(v) => (self.prep.err, v),
        };
        Value::Obj(self.variant_obj(en, vdecl, vec![ok, err], vec![val]))
    }

    pub(super) fn new_lit_obj(&mut self, lit: NewLit<'p>, vals: Vec<Value<'p>>) -> Id {
        match lit {
            NewLit::Struct(s, targs, slots) => self.struct_obj(s, targs, slots, vals),
            NewLit::Variant(e, v, targs) => self.variant_obj(e, v, targs, vals),
            NewLit::Dyn(cl, _) => {
                let fields = std::iter::once(Value::Closure(cl))
                    .chain(vals)
                    .map(Some)
                    .collect();
                // A `dyn` box is portable (R-Dyn clause 3): no creator thread to monitor.
                self.new_obj(ObjKind::Dyn, Vec::new(), fields, None)
            }
            NewLit::Value => {
                let v = vals
                    .into_iter()
                    .next()
                    .expect("`new[c] (e)` has one operand");
                self.box_value(v)
            }
        }
    }

    /// The object a box of value `v` points at (`new[c] (e)`): a struct, variant or array value
    /// is its object, as `new[c] S { … }` would make it; any other value, a box or `Rc` handle
    /// included, is held by a cell, which its contents' steps go through (`PathStep::Content`).
    fn box_value(&mut self, v: Value<'p>) -> Id {
        match v {
            Value::Obj(o)
                if !self.objs[o].boxed
                    && matches!(
                        self.objs[o].kind,
                        ObjKind::Struct(_) | ObjKind::Variant(..) | ObjKind::Array(..)
                    ) =>
            {
                o
            }
            other => self.new_obj(ObjKind::Cell, Vec::new(), vec![Some(other)], None),
        }
    }

    pub(super) fn place(&self, e: &'p Expr, env: &Env<'_>) -> R<Place<'p>> {
        Ok(match &e.kind {
            ExprKind::Var(x) => {
                let root = match lookup(env, x) {
                    Some(Bind::Cell(c)) => Root::Cell(c),
                    Some(Bind::SelfObj(o)) => Root::Obj(o),
                    Some(Bind::SelfInst(i)) => Root::Inst(i),
                    _ => return ill(format!("`{x}` is not a place in scope")),
                };
                Place::at(root)
            }
            ExprKind::Field(b, f) => self.place(b, env)?.with(PathStep::Field(f)),
            ExprKind::Deref(x, _) => self.place(x, env)?.with(PathStep::Deref),
            ExprKind::ReflectField(b, f) => {
                let base = self.place(b, env)?;
                let Some(i) = refl(env, f)?.field else {
                    return ill(format!("`{f}` is a variant, not a field"));
                };
                let step = self.refl_step(&base, i)?;
                base.with(step)
            }
            _ => return ill("a place is a variable, a field or a dereference"),
        })
    }

    /// The place `.[f]` steps below: `base` after the auto-derefs a field step makes, holding
    /// an object.
    pub(super) fn refl_target(&self, base: &Place<'p>) -> R<Place<'p>> {
        let mut q = base.clone();
        loop {
            let s = self.slot(&q)?;
            match (s, self.slot_val(s)) {
                (Slot::Whole(_), _) | (_, Some(Value::Obj(_))) => return Ok(q),
                (_, Some(Value::Ref(r, _))) => q = Place::clone(r),
                (_, Some(&Value::Rc(o))) => q = Place::at(Root::Obj(o)).with(PathStep::Content),
                (_, None) => return viol(Monitor::ObjectLiveness, "a moved-out place is read"),
                (_, Some(v)) => return ill(format!("`.[f]` does not apply to {}", self.show(v))),
            }
        }
    }

    /// The step `.[f]` takes below `base` for field `i`: a struct field by name, or a payload of
    /// the variant the place holds, after the auto-derefs a field step makes.
    fn refl_step(&self, base: &Place<'p>, i: usize) -> R<PathStep<'p>> {
        let q = self.refl_target(base)?;
        let s = self.slot(&q)?;
        let o = match (s, self.slot_val(s)) {
            (Slot::Whole(o), _) | (_, Some(&Value::Obj(o))) => o,
            _ => unreachable!("`refl_target` stops at an object"),
        };
        match self.objs[o].kind {
            ObjKind::Struct(s) if i < s.fields.len() => Ok(PathStep::Field(&s.fields[i].name)),
            ObjKind::Variant(_, v) if i < v.fields.len() => Ok(PathStep::Payload(v, i)),
            kind => ill(format!("`{}` has no field {i}", kind.name())),
        }
    }

    pub(super) fn check_obj(&self, o: Id) -> R<()> {
        let obj = &self.objs[o];
        let ty = obj.kind.name();
        if obj.destroyed() {
            return viol(
                Monitor::ObjectLiveness,
                format!("`{ty}` accessed after its destructor ran"),
            );
        }
        if let Some(r) = obj.region
            && self.regions[r].released()
        {
            return viol(
                Monitor::RegionLiveness,
                format!("`{ty}` accessed after its region was released"),
            );
        }
        if let Some(m) = obj.ended() {
            let what = match m {
                Monitor::RegionLiveness => "the region holding it was released",
                Monitor::Raw => "the raw allocation holding it was freed",
                _ => "its value was dropped",
            };
            return viol(m, format!("`{ty}` accessed after {what}"));
        }
        if let Some(t) = obj.thread
            && t != self.thread
        {
            return viol(
                Monitor::Migration,
                format!(
                    "non-portable `{ty}` created on thread {t} is accessed on thread {}",
                    self.thread
                ),
            );
        }
        Ok(())
    }

    /// A borrow of `p` taken now, its walk having reached `p` in `zone`: at the run's write
    /// stamp, past a handle if the walk ended past one, and of or through handler state with
    /// its instances, and whether a `finally` took it of a `shared` one's (`check_access`,
    /// `through`). A shared borrow taken inside what a shared borrow freezes, outside handles
    /// and handler state, is a read through that one and keeps its stamp: a use of it observes
    /// what that borrow's would, a write since that borrow was taken included (frozen-referent).
    pub(super) fn access_in(&mut self, p: &Place<'p>, write: bool, zone: Zone) -> Access {
        if !write {
            self.note_lent(p);
        }
        let lies = match zone.freeze {
            Freeze::Handle(_) => Lies::Handle,
            Freeze::State(_) => Lies::Own,
            Freeze::Open | Freeze::Frozen(_) => Lies::Open,
        };
        let (past, inst) = match (p.root, zone.state) {
            (_, Some(i)) => (Past::State(lies), i),
            (Root::Inst(i), None) => (Past::State(Lies::Own), Insts::one(inst_id(i))),
            (_, None) if lies == Lies::Open => (Past::No, Insts::NONE),
            (_, None) => (Past::Handle, Insts::NONE),
        };
        // Whether a clause entry comes before the borrow or after it decides what a use of it
        // checks (`check_access`, `through`): a read of each instance's entry stamp.
        for i in inst.ids() {
            self.entered.note_read(i);
        }
        let fin = self.in_finally() && inst.ids().any(|i| !self.exclusive_state(i));
        let epoch = match (write, past, zone.freeze) {
            (false, Past::No, Freeze::Frozen(t)) => t,
            _ => self.stamp,
        };
        Access {
            write,
            past,
            inst,
            fin,
            epoch,
        }
    }

    /// Whether a `finally` runs above every clause on the stack: the code running is a
    /// `finally`'s, or a callee's or closure's it called.
    fn in_finally(&self) -> bool {
        self.k.finally() > 0
            && self.k.iter().rev().find_map(|f| match f {
                K::Finally { .. } => Some(true),
                K::Clause { .. } => Some(false),
                _ => None,
            }) == Some(true)
    }

    /// `zone.through(a)` for a reference with access `a`: one made of or through handler state
    /// is as one made outside it while no clause of its instances was entered since it was
    /// taken (R-Loan clauses 14 and 15 hold in the activation that took it), over the state's
    /// own storage too unless a `finally` made it of a `shared` instance's (`Access::fin`); once
    /// one was, that clause may have written what it reaches, as a `shared` instance's may
    /// (clause 4).
    pub(super) fn through(&self, zone: Zone, a: Access) -> Zone {
        let fresh = if !matches!(a.past, Past::State(_))
            || a.inst == Insts::NONE
            || a.inst.ids().any(|i| self.entered[i] > a.epoch)
        {
            Fresh::No
        } else if a.fin {
            Fresh::Yes
        } else {
            Fresh::Own
        };
        zone.through(a, fresh)
    }

    /// Whether instance `i` is a user handler's whose state its clauses hold exclusively. Its
    /// declaration, which no transition writes, is read unrecorded.
    fn exclusive_state(&self, i: usize) -> bool {
        matches!(&self.insts.peek(i).kind, InstKind::User { decl, .. } if decl.exclusive_state())
    }

    /// R-Loan: a borrow of handler state is used after another clause of the same instance was
    /// entered, so both held it at once. For a `shared` receiver only a writing borrow counts. A
    /// borrow made through an instance's state (its `&mut`s and boxes) is one of that state too
    /// (R-Loan clause 3, design decision 84), and one made through several instances' states is
    /// one of each.
    pub(super) fn check_access(&self, q: &Place<'_>, a: Access) -> R<()> {
        let root = match q.root {
            Root::Inst(i) => Some(i),
            _ => None,
        };
        let through = match a.past {
            Past::State(_) => a.inst,
            _ => Insts::NONE,
        };
        for i in root.into_iter().chain(through.ids()) {
            let InstKind::User { decl, .. } = &self.insts.peek(i).kind else {
                continue;
            };
            if self.entered[i] > a.epoch && (a.write || decl.attrs.recv == Recv::Excl) {
                return viol(
                    Monitor::ReceiverLoan,
                    format!(
                        "a borrow of `{}` state is used after another of its clauses was entered",
                        decl.name
                    ),
                );
            }
        }
        Ok(())
    }

    /// The migration monitor on a use (read, move, copy) of a value: non-portable state it owns
    /// must be used on the thread that created it.
    pub(super) fn touch(&self, v: &Value<'p>) -> R<()> {
        // Before the first thread starts every object is thread 0's or portable.
        if self.threads == 0 {
            return Ok(());
        }
        if let Value::Mutex(m) = v {
            if let Some(inner) = self.cells[self.mutexes[*m].cell].val.as_ref() {
                return self.touch(inner);
            }
            return Ok(());
        }
        let (Value::Obj(o) | Value::Rc(o)) = v else {
            return Ok(());
        };
        let obj = &self.objs[*o];
        if let Some(t) = obj.thread
            && t != self.thread
        {
            return viol(
                Monitor::Migration,
                format!(
                    "non-portable `{}` created on thread {t} is used on thread {}",
                    obj.kind.name(),
                    self.thread
                ),
            );
        }
        if let Value::Obj(_) = v {
            for f in obj.fields.iter().flatten() {
                self.touch(f)?;
            }
        }
        Ok(())
    }

    /// A read through a local whose scope ended: inside a resumed or cancelled continuation
    /// it is cont-capture, otherwise a dangling borrow.
    fn dead_cell<T>(&self, name: &str) -> R<T> {
        let m = if self.k.iter().any(|f| matches!(f, K::ResumeRet { .. })) {
            Monitor::ContCapture
        } else {
            Monitor::BorrowLiveness
        };
        viol(m, format!("`{name}` is used after its scope ended"))
    }

    /// The field of object `o` that `step` names.
    fn field_index(&self, o: Id, step: PathStep<'p>) -> R<usize> {
        let obj = &self.objs[o];
        match (step, obj.kind) {
            (PathStep::Payload(v, i), kind) => {
                let now = match kind {
                    ObjKind::Variant(_, cur) if std::ptr::eq(cur, v) => None,
                    ObjKind::Variant(_, cur) => Some(cur.name.as_str()),
                    kind => Some(kind.name()),
                };
                if let Some(now) = now {
                    return viol(
                        Monitor::Shape,
                        format!(
                            "borrow into variant `{}` read after enum became `{now}`",
                            v.name
                        ),
                    );
                }
                if i < obj.fields.len() {
                    Ok(i)
                } else {
                    ill(format!("variant `{}` has no payload `{i}`", v.name))
                }
            }
            (PathStep::Field(f), ObjKind::Struct(s)) => self.struct_field(s, f),
            (PathStep::Content, ObjKind::Rc(_) | ObjKind::Cell) => Ok(0),
            // An element place is made only for an index the built-in found in range.
            (PathStep::Elem(i), ObjKind::Array(..)) if i < obj.arity() => Ok(i),
            (step, kind) => ill(format!("`{}` has no field `{step}`", kind.name())),
        }
    }

    pub(super) fn struct_field(&self, s: &StructDecl, f: &str) -> R<usize> {
        match s.fields.iter().position(|d| d.name == f) {
            Some(j) => Ok(j),
            None => ill(format!("`{}` has no field `{f}`", s.name)),
        }
    }

    pub(super) fn slot_val(&self, s: Slot) -> Option<&Value<'p>> {
        match s {
            Slot::Cell(c) => self.cells[c].val.as_ref(),
            // A whole replacement visits the slots of both layouts (`replace_whole`): a field
            // the old variant lacks holds nothing yet. An array's element is its store's.
            Slot::Field(o, i) => self.objs[o].elem(i),
            Slot::Inst(i, j) => self.insts[i].fields[j].1.as_ref(),
            Slot::Raw(a, k) => match self.raw[a].elems {
                // A slot of an array's view is the array's element (`array_view`).
                Some(o) => self.objs[o].elem(k),
                None => self.raw[a].slot(k),
            },
            Slot::Whole(_) | Slot::RawSlice(..) | Slot::Len(_) => None,
        }
    }

    /// Sets slot `s` to `v` (uninitialised for `None`), returning what it held.
    pub(super) fn set_slot(&mut self, s: Slot, v: Option<Value<'p>>) -> Option<Value<'p>> {
        let old = match s {
            Slot::Cell(c) => std::mem::replace(&mut self.cells[c].val, v),
            Slot::Field(o, i) => self.objs[o].set_elem(i, v),
            Slot::Inst(i, j) => std::mem::replace(&mut self.insts[i].fields[j].1, v),
            Slot::Raw(a, k) => match self.raw[a].elems {
                Some(o) => self.objs[o].set_elem(k, v),
                None => self.raw[a].set(k, v),
            },
            Slot::Whole(_) | Slot::RawSlice(..) | Slot::Len(_) => {
                panic!("a whole object or slice view is not assignable")
            }
        };
        self.stored(s, old)
    }

    /// The views made of the arrays that object `top` is or holds in place through structs and
    /// arrays. An enum's payload is none: a store over the enum ends it, as it may change the
    /// variant (R-ShapeStable).
    fn viewed(&self, top: Option<Id>) -> Vec<Viewed<'p>> {
        let mut out = Vec::new();
        if let Some(o) = top.filter(|_| !self.array_views.is_empty()) {
            self.views_in(o, &mut Vec::new(), &mut out);
        }
        out
    }

    fn views_in(&self, o: Id, path: &mut Vec<usize>, out: &mut Vec<Viewed<'p>>) {
        let obj = &self.objs[o];
        match obj.kind {
            ObjKind::Struct(_) => {}
            ObjKind::Array(..) => {
                if let Some(&view) = self.array_views.get(&o) {
                    out.push(Viewed {
                        path: path.clone(),
                        view,
                        of: o,
                        at: self.homes.get(&o).map(|h| h.at.clone()),
                    });
                }
            }
            ObjKind::Variant(..) | ObjKind::Rc(_) | ObjKind::Cell | ObjKind::Dyn => return,
        }
        for (i, f) in obj.fields.iter().enumerate() {
            if let Some(&Value::Obj(x)) = f.as_ref()
                && !self.objs[x].boxed
            {
                path.push(i);
                self.views_in(x, path, out);
                path.pop();
            }
        }
    }

    /// The views of what slot `s` holds, which a store over it is about to write whole.
    pub(super) fn viewed_at(&self, s: Slot) -> Vec<Viewed<'p>> {
        self.viewed(self.slot_val(s).and_then(Value::object))
    }

    /// After a store over the place whose value was `views`' top and now is object `top`: each
    /// view is of the array that lies where its own did, each element of it written just now
    /// (frozen-referent: a shared borrow of one taken before is used after a write).
    fn reseat(&mut self, top: Option<Id>, views: Vec<Viewed<'p>>) {
        self.stamp += u64::from(!views.is_empty());
        for v in views {
            let now = v.path.iter().try_fold(top, |o, &i| {
                let held = self.objs[o?].fields.get(i)?.as_ref()?;
                Some(held.object())
            });
            let Some(now) = now
                .flatten()
                .filter(|&o| o != v.of && matches!(self.objs[o].kind, ObjKind::Array(..)))
            else {
                continue;
            };
            if self.array_views.get(&v.of) == Some(&v.view) {
                self.array_views.remove(&v.of);
            }
            self.array_views.insert(now, v.view);
            self.raw[v.view].elems = Some(now);
            let obj = &mut self.objs[now];
            obj.inner = self.stamp;
            obj.stamps.fill(self.stamp);
            if let Some(at) = v.at {
                self.set_home(now, at);
            }
            // A footprint reached through the view holds the elements of the array it was of.
            if self.na.watching() {
                self.na.stored(Loc::Field(v.of, 0));
            }
        }
    }

    /// Stores `v` over slot `s`, written whole: `set_slot`, the views of what it held `reseat`ed.
    pub(super) fn store_over(
        &mut self,
        s: Slot,
        v: Value<'p>,
        views: Vec<Viewed<'p>>,
    ) -> Option<Value<'p>> {
        let top = v.object();
        let old = self.set_slot(s, Some(v));
        self.reseat(top, views);
        old
    }

    /// Slot `s` was stored to over `old`: tells the `noalias` monitor (`na_stored`).
    fn stored(&mut self, s: Slot, old: Option<Value<'p>>) -> Option<Value<'p>> {
        if self.na.watching() {
            self.na_stored(s, old.as_ref().is_none_or(|v| v.object().is_some()));
        }
        old
    }

    pub(super) fn slot(&self, p: &Place<'p>) -> R<Slot> {
        self.walk(p).map(|(s, _)| s)
    }

    /// A borrow names the storage it reaches, not the references it passes through: `&r.x`
    /// stays valid after `r` dies, and `&b.x` through a box names the box, not `b`.
    pub(super) fn resolve(&self, p: Place<'p>) -> R<Place<'p>> {
        Ok(self.resolve_in(p, Zone::OPEN)?.0)
    }

    /// `resolve` from `p`'s root in `zone`, with the zone its walk ended in, which a borrow of
    /// it takes (`access_in`).
    pub(super) fn resolve_in(&self, p: Place<'p>, mut zone: Zone) -> R<(Place<'p>, Zone)> {
        let deeper = self.walk_in(&p, None, &mut zone)?.1;
        Ok((deeper.unwrap_or(p), zone))
    }

    /// The walk a use of a reference with access `a` makes from its place `q`, as a walk
    /// through the reference does.
    pub(super) fn walk_through(&self, q: &Place<'p>, a: Access) -> R<Slot> {
        Ok(self.walk_in(q, None, &mut self.through(Zone::OPEN, a))?.0)
    }

    /// `&p` or `&mut p`: a reference to the storage `p` reaches (`walk_open`).
    pub(super) fn borrow(&mut self, p: Place<'p>, write: bool) -> R<Value<'p>> {
        let mut zone = Zone::OPEN;
        let deeper = self.walk_open_in(&p, &mut zone)?.1;
        let p = deeper.unwrap_or(p);
        let a = self.access_in(&p, write, zone);
        Ok(Value::Ref(Rc::new(p), a))
    }

    /// The slot `p` denotes, and the place it reduces to when the walk follows a reference or
    /// enters a box.
    pub(super) fn walk(&self, p: &Place<'p>) -> R<(Slot, Option<Place<'p>>)> {
        self.walk_in(p, None, &mut { Zone::OPEN })
    }

    /// `walk` for a write or a borrow: first opens each uninitialised struct `p` passes through
    /// into an object whose fields are all uninitialised, so that its fields can be initialised
    /// one by one (R-Init). Only a walk that opens a struct goes again.
    pub(super) fn walk_open(&mut self, p: &Place<'p>) -> R<(Slot, Option<Place<'p>>)> {
        self.walk_open_in(p, &mut { Zone::OPEN })
    }

    fn walk_open_in(&mut self, p: &Place<'p>, zone: &mut Zone) -> R<(Slot, Option<Place<'p>>)> {
        let mut closed = None;
        let w = self.walk_in(p, Some(&mut closed), zone);
        let Some((s, t)) = closed else {
            return w;
        };
        self.open_slot(s, &t)?;
        *zone = Zone::OPEN;
        self.walk_open_in(p, zone)
    }

    /// `walk`; given `closed`, stops at the first uninitialised struct the place passes through
    /// from a variable or a field (never through an `Rc`'s contents) and leaves its slot and
    /// type there. `zone` is where `p`'s root lies, and where the walk ends once it returns;
    /// inside a frozen zone, a slot on the way written since the borrow was taken is a
    /// frozen-referent hit (`frozen`).
    pub(super) fn walk_in(
        &self,
        p: &Place<'p>,
        mut closed: Option<&mut Option<(Slot, Rc<Ty>)>>,
        zone: &mut Zone,
    ) -> R<(Slot, Option<Place<'p>>)> {
        // The access a walk ends in goes through the reference its place was reached by: the
        // innermost walk of a chain of references sets it last (`alias.rs`).
        self.via.set(p.via);
        if self.handle_root(p.root) {
            let inst = match p.root {
                Root::Inst(i) => Some(inst_id(i)),
                _ => None,
            };
            *zone = zone.past_handle(inst);
        }
        let since = match zone.freeze {
            Freeze::Frozen(t) => Some(t),
            Freeze::Open | Freeze::Handle(_) | Freeze::State(_) => None,
        };
        let (mut slot, mut rest): (Slot, &[PathStep<'p>]) = match p.root {
            Root::Cell(c) => {
                if !self.cells[c].live {
                    return self.dead_cell(self.cells[c].name);
                }
                (Slot::Cell(c), &p.path)
            }
            Root::Obj(o) => {
                self.check_obj(o)?;
                match p.path.split_first() {
                    None => {
                        self.frozen(since, self.objs[o].inner, p.root);
                        return Ok((Slot::Whole(o), None));
                    }
                    Some((PathStep::Deref, _)) => return ill("a struct is dereferenced"),
                    Some((&f, rest)) => {
                        if let PathStep::Content = f {
                            closed = None;
                        }
                        (Slot::Field(o, self.field_index(o, f)?), rest)
                    }
                }
            }
            Root::RawSlice(a, k, n) => {
                // A view is metadata: its `len` is a `usize`, and its elements are reached
                // through `slice_ptr` and the raw built-ins. A use of it whole (`slice_ptr`,
                // `simd_load`, a byte built-in's operand) is a use of every slot in its range.
                return match p.path.as_slice() {
                    [] => {
                        if let Some(t) = since {
                            self.frozen(since, self.view_stamp(a, k, n, t), p.root);
                        }
                        Ok((Slot::RawSlice(a, k, n), None))
                    }
                    [PathStep::Field("len")] => Ok((Slot::Len(n), None)),
                    [PathStep::Field(f)] => ill(format!("a slice has no field `{f}`")),
                    _ => ill("a slice view is used beyond its `len`"),
                };
            }
            Root::Raw(a, k) => {
                // A borrow of the slot needs only the allocation live and the slot in range; a
                // use of the slot's value, or of a field of it, needs the slot initialised.
                self.raw_access(a, k, RawUse::Borrow)?;
                if p.path.is_empty() {
                    let seen = since.map_or(0, |_| self.held_stamp(Slot::Raw(a, k)));
                    self.frozen(since, seen, p.root);
                    return Ok((Slot::Raw(a, k), None));
                }
                self.raw_init(a, k)?;
                closed = None;
                (Slot::Raw(a, k), &p.path)
            }
            Root::Inst(i) => {
                closed = None;
                if !self.insts[i].active {
                    return viol(
                        Monitor::ObjectLiveness,
                        format!(
                            "state of an ended `{}` handler is used",
                            self.insts[i].effect
                        ),
                    );
                }
                let Some((&f, rest)) = p.path.split_first() else {
                    return ill("handler state is used whole, not by field");
                };
                (Slot::Inst(i, self.inst_field(i, f)?), rest)
            }
        };
        let mut seen = since.map_or(0, |_| self.slot_stamp(slot));
        while let Some((&f, tail)) = rest.split_first() {
            let deref = matches!(f, PathStep::Deref);
            let below = if deref { tail } else { rest };
            let q = match self.slot_val(slot) {
                None => return viol(Monitor::ObjectLiveness, "a moved-out place is read"),
                Some(Value::Ref(q, a)) => {
                    self.check_access(q, *a)?;
                    *zone = self.through(*zone, *a);
                    q.then(below)
                }
                Some(Value::Rc(o)) => Place {
                    root: Root::Obj(*o),
                    path: [PathStep::Content].iter().chain(below).copied().collect(),
                    via: p.via,
                },
                // `*[pa] g`: the node in place, checked by `gen_guard` before the access.
                Some(Value::Gen(r, s, g)) if deref => {
                    if self.regions[*r].released() {
                        return viol(
                            Monitor::RegionLiveness,
                            "handle used after its pool was released",
                        );
                    }
                    let Some(o) = self.regions[*r].pool.get(*s, *g) else {
                        return viol(
                            Monitor::Generation,
                            "stale `Gen` handle dereferenced with no `Panic` capability",
                        );
                    };
                    let content = matches!(self.objs[o].kind, ObjKind::Cell);
                    Place {
                        root: Root::Obj(o),
                        path: (content.then_some(PathStep::Content).into_iter())
                            .chain(below.iter().copied())
                            .collect(),
                        via: p.via,
                    }
                }
                // A field step auto-derefs a box; `*b` names its contents whole, a cell's
                // (`new[c] (e)`, `box_value`) through its content.
                Some(Value::Obj(o)) if self.objs[*o].boxed => {
                    let content = matches!(self.objs[*o].kind, ObjKind::Cell);
                    Place {
                        root: Root::Obj(*o),
                        path: (content.then_some(PathStep::Content).into_iter())
                            .chain(below.iter().copied())
                            .collect(),
                        via: p.via,
                    }
                }
                Some(Value::Obj(o)) if !deref => {
                    self.check_obj(*o)?;
                    slot = Slot::Field(*o, self.field_index(*o, f)?);
                    if since.is_some() {
                        seen = seen.max(self.slot_stamp(slot));
                    }
                    rest = tail;
                    continue;
                }
                Some(Value::Uninit(t)) => {
                    let Some(c) = closed else {
                        return ill("read of an uninitialised value");
                    };
                    *c = Some((slot, Rc::clone(t)));
                    return Ok((slot, None));
                }
                Some(v) => return ill(format!("`{f}` does not apply to {}", self.show(v))),
            };
            let (s, deeper) = self.walk_in(&q, closed, zone)?;
            self.frozen(since, seen, p.root);
            return Ok((s, Some(deeper.unwrap_or(q))));
        }
        if since.is_some() {
            seen = seen.max(self.held_stamp(slot));
        }
        self.frozen(since, seen, p.root);
        Ok((slot, None))
    }

    /// Whether storage at `r` lies past a handle (`Freeze::Handle`, `Zone::state`): handler
    /// state, the contents of an `Rc` or of region storage (an `alloc_ref` cell, a pool node),
    /// and a slot or view of the view of an array that lies past one (`array_view`: the slot is
    /// its element). A raw allocation's slots and views are no handle's: a borrow of them made
    /// from a pointer read past one is (`Value::Ptr::past`, `Past::Handle`).
    fn handle_root(&self, r: Root) -> bool {
        match r {
            Root::Cell(_) => false,
            Root::Raw(a, _) | Root::RawSlice(a, ..) => {
                (self.raw[a].elems).is_some_and(|o| self.handle_root(Root::Obj(o)))
            }
            Root::Obj(o) => {
                let obj = &self.objs[o];
                matches!(obj.kind, ObjKind::Rc(_)) || (obj.region.is_some() && !obj.boxed)
            }
            Root::Inst(_) => true,
        }
    }

    /// The latest write stamp of view slots `k .. k + n` of raw allocation `a` and of what they
    /// hold in place, as far as it is past `t`: the slots are scanned only when the array's
    /// `inner`, or the allocation's `top`, says something in it was written after `t`.
    fn view_stamp(&self, a: Id, k: usize, n: usize, t: u64) -> u64 {
        let whole = match self.raw[a].elems {
            Some(o) => self.objs[o].inner,
            None => self.raw[a].top,
        };
        if whole <= t {
            return whole;
        }
        (k..k + n)
            .map(|i| self.held_stamp(Slot::Raw(a, i)))
            .max()
            .unwrap_or(0)
    }

    /// Frozen-referent: a walk inside what a shared borrow taken at write stamp `since` freezes
    /// passed a slot of storage at `root` written at `seen`, after it. The run's first such hit
    /// is noted, not raised: it ends the run only if no other monitor does (`frozen_report`).
    fn frozen(&self, since: Option<u64>, seen: u64, root: Root) {
        if since.is_none_or(|t| seen <= t) {
            return;
        }
        let in_static = match root {
            Root::Raw(a, _) | Root::RawSlice(a, ..) => {
                // The slots of an array's view are where the array is.
                let at = self.raw[a].elems.and_then(|o| self.home(o)).map(|p| p.root);
                match at.unwrap_or(root) {
                    Root::Raw(a, _) => self.is_static_raw(a),
                    _ => false,
                }
            }
            _ => false,
        };
        if (self.frozen.borrow().as_ref()).is_some_and(|h| h.in_static || !in_static) {
            return;
        }
        // A view of an array (`array_view`, a byte view of one) is safe code's, an element of it
        // among them: its hit is the checker's obligation.
        let elems = match root {
            Root::RawSlice(a, ..) | Root::Raw(a, _) => self.raw[a].elems,
            _ => None,
        };
        let what = match (root, elems) {
            _ if in_static => "a `static`".to_string(),
            (_, Some(o)) | (Root::Obj(o), _) => match self.objs[o].kind {
                ObjKind::Array(..) => "an array".to_string(),
                _ => format!("a `{}`", self.ty(o)),
            },
            (Root::Cell(c), _) => format!("`{}`", self.cells[c].name),
            (Root::Inst(i), _) => {
                format!("the state of a `{}` handler", self.insts.peek(i).effect)
            }
            (Root::Raw(..) | Root::RawSlice(..), _) => "a raw slot".into(),
        };
        *self.frozen.borrow_mut() = Some(FrozenHit {
            raw: in_static || elems.is_none() && matches!(root, Root::Raw(..) | Root::RawSlice(..)),
            in_static,
            detail: format!("a shared borrow is used after {what}, which it freezes, was written"),
            span: self.span,
            trace: self.trace.len(),
            stdout: self.stdout.len(),
        });
    }

    /// Frozen-referent: a write of a static, which its borrows freeze for the whole run, is a
    /// hit where it is made (W-Const clause 7).
    fn static_written(&self) {
        self.frozen.borrow_mut().get_or_insert_with(|| FrozenHit {
            raw: false,
            in_static: false,
            detail: "a constant's static, which every borrow of it freezes, is written".into(),
            span: self.span,
            trace: self.trace.len(),
            stdout: self.stdout.len(),
        });
    }

    /// Ends a run that ended in `r` with its frozen-referent hit, as the run stood when it was
    /// noted, unless another monitor's violation ended it or a sleep set cut it short. One of a
    /// `static` is a `raw` violation, whatever ended the run after it.
    pub(super) fn frozen_report<T>(&mut self, r: R<T>) -> R<T> {
        let Some(hit) = self.frozen.take() else {
            return r;
        };
        let by = match r {
            Err(Stop::Pruned) => return r,
            _ if hit.in_static => Monitor::Raw,
            Err(Stop::Violation(..)) => return r,
            _ => Monitor::FrozenReferent,
        };
        self.span = hit.span;
        self.trace.truncate(hit.trace);
        self.stdout.truncate(hit.stdout);
        viol_on(by, hit.raw, hit.detail)
    }

    /// The write stamp of slot `s` itself (`stamp_write`); of an object whole, of anything in it.
    /// An array's elements unrecorded (`Obj::lent`) are each its latest write before they were
    /// lent, or its `inner` while none of them is.
    fn slot_stamp(&self, s: Slot) -> u64 {
        let field = |o: Id, i: usize| {
            let obj = &self.objs[o];
            match (obj.stamps.get(i), obj.kind, obj.lent) {
                (Some(&t), ..) => t,
                (None, ObjKind::Array(..), Some(floor)) if obj.stamps.is_empty() => floor,
                (None, ObjKind::Array(..), None) => obj.inner,
                (None, ..) => 0,
            }
        };
        match s {
            Slot::Cell(c) => self.cells[c].stamp,
            Slot::Field(o, i) => field(o, i),
            Slot::Whole(o) => self.objs[o].inner,
            Slot::Raw(a, k) => match self.raw[a].elems {
                Some(o) => field(o, k),
                None => self.raw[a].stamps.get(k),
            },
            Slot::Inst(i, j) => self.insts[i].stamps.get(j).copied().unwrap_or(0),
            Slot::RawSlice(..) | Slot::Len(_) => 0,
        }
    }

    /// The latest write stamp of slot `s` and of what its value holds in place.
    fn held_stamp(&self, s: Slot) -> u64 {
        let inner = match self.slot_val(s) {
            Some(&Value::Obj(o)) if !self.objs[o].boxed => self.objs[o].inner,
            _ => 0,
        };
        self.slot_stamp(s).max(inner)
    }

    /// Frozen-referent: records a write of `p`, a place `resolve` gave (no reference or box
    /// step on its path), at the run's next write stamp: of its slot, and of every object it
    /// lies in from `p`'s root down; of a handler state field, which a walk inside what a fresh
    /// shared borrow of its exclusive instance's state freezes checks (`Fresh::Own`). A slot of
    /// an array's view is the array's element, written at the array's home (`home`).
    pub(super) fn stamp_write(&mut self, p: &Place<'p>) -> R<()> {
        if let Root::Raw(a, k) = p.root
            && let Some(o) = self.raw[a].elems
        {
            let at = self.home(o).unwrap_or_else(|| Place::at(Root::Obj(o)));
            return self.stamp_write(&at.with(PathStep::Elem(k)).then(&p.path));
        }
        self.stamp += 1;
        let t = self.stamp;
        let (mut slot, rest) = match p.root {
            Root::Cell(c) => {
                if self.is_static(c) {
                    self.static_written();
                }
                (Slot::Cell(c), &p.path[..])
            }
            Root::Raw(a, k) => {
                self.raw[a].top = t;
                (Slot::Raw(a, k), &p.path[..])
            }
            Root::Obj(o) => {
                self.objs[o].inner = t;
                let Some((&f, rest)) = p.path.split_first() else {
                    let obj = &mut self.objs[o];
                    if !matches!(obj.kind, ObjKind::Array(..)) || obj.lent.is_some() {
                        obj.stamps = vec![t; obj.arity()];
                    }
                    return Ok(());
                };
                (Slot::Field(o, self.field_index(o, f)?), rest)
            }
            Root::Inst(i) => {
                let Some((&f, rest)) = p.path.split_first() else {
                    return Ok(());
                };
                (Slot::Inst(i, self.inst_field(i, f)?), rest)
            }
            Root::RawSlice(..) => return Ok(()),
        };
        for &f in rest {
            let Some(&Value::Obj(o)) = self.slot_val(slot) else {
                return ill(format!("`{f}` does not apply to a value held in place"));
            };
            self.objs[o].inner = t;
            slot = Slot::Field(o, self.field_index(o, f)?);
        }
        let (o, i) = match slot {
            Slot::Cell(c) => {
                self.cells[c].stamp = t;
                return Ok(());
            }
            Slot::Raw(a, k) => {
                self.raw[a].stamps.set(k, t);
                return Ok(());
            }
            Slot::Field(o, i) => (o, i),
            Slot::Inst(i, j) => {
                let stamps = &mut self.insts[i].stamps;
                if stamps.len() <= j {
                    stamps.resize(j + 1, 0);
                }
                stamps[j] = t;
                return Ok(());
            }
            _ => return Ok(()),
        };
        let obj = &mut self.objs[o];
        let n = obj.arity();
        // An array's elements are recorded one by one once a shared borrow below it is made,
        // the ones unwritten since at its latest write before (`slot_stamp`).
        let fill = match (obj.kind, obj.lent) {
            (ObjKind::Array(..), None) => return Ok(()),
            (ObjKind::Array(..), Some(floor)) => floor,
            _ => 0,
        };
        let stamps = &mut obj.stamps;
        if stamps.len() < n {
            stamps.resize(n, fill);
        }
        stamps[i] = t;
        Ok(())
    }

    /// The field of instance `i`'s state that `step` names.
    fn inst_field(&self, i: Id, step: PathStep<'p>) -> R<usize> {
        let inst = &self.insts[i];
        let j = match step {
            PathStep::Field(f) => inst.fields.iter().position(|(n, _)| *n == f),
            _ => None,
        };
        j.map_or_else(
            || {
                ill(format!(
                    "`{}` handler state has no field `{step}`",
                    inst.effect
                ))
            },
            Ok,
        )
    }

    /// Frozen-referent: records a write of elements `off .. off + n` of array `o` (a byte
    /// built-in's or the device's) at one stamp, as `stamp_write` records one element's where
    /// the array is held (`home`), each element too once they are recorded (`Obj::lent`).
    pub(super) fn stamp_elems(&mut self, o: Id, off: usize, n: usize) -> R<()> {
        if n == 0 {
            return Ok(());
        }
        let at = self.home(o).unwrap_or_else(|| Place::at(Root::Obj(o)));
        self.stamp_write(&at.with(PathStep::Elem(off)))?;
        let (t, obj) = (self.stamp, &mut self.objs[o]);
        if !obj.stamps.is_empty() {
            obj.stamps[off + 1..off + n].fill(t);
        }
        Ok(())
    }

    /// A shared borrow of place `p`, a resolved one, was made: it may later be checked against
    /// single element writes of each array that it lies below whole, through its view or an
    /// element step, so from here on they are recorded one by one (`Obj::lent`, `stamp_write`).
    fn note_lent(&mut self, p: &Place<'p>) {
        if let Root::Raw(a, _) | Root::RawSlice(a, ..) = p.root
            && let Some(o) = self.raw[a].elems
        {
            self.objs[o].record_elems();
        }
        for (k, step) in p.path.iter().enumerate() {
            if !matches!(step, PathStep::Elem(_)) {
                continue;
            }
            let array = match (p.root, k) {
                (Root::Obj(o), 0) => Some(o),
                _ => {
                    let above = Place {
                        root: p.root,
                        path: p.path[..k].to_vec(),
                        via: p.via,
                    };
                    (self.walk(&above).ok()).and_then(|(s, _)| self.slot_val(s)?.object())
                }
            };
            if let Some(o) = array {
                self.objs[o].record_elems();
            }
        }
    }

    /// Records `at`, a place `resolve` gave, as where object `o` is held in place, when a view
    /// or span of `o` is made (`array_view`, `slice`, `bytes_base`), with the objects on the way
    /// that hold it there (`Home::held`).
    pub(super) fn set_home(&mut self, o: Id, at: Place<'p>) {
        let mut held = Vec::new();
        let mut cur = match at.root {
            Root::Obj(x) => Some(x),
            Root::Cell(c) => self.cells[c].val.as_ref().and_then(Value::object),
            _ => None,
        };
        for (k, &step) in at.path.iter().enumerate() {
            let Some(x) = cur else { break };
            let Ok(i) = self.field_index(x, step) else {
                break;
            };
            held.push((x, i, k));
            cur = self.objs[x]
                .fields
                .get(i)
                .and_then(Option::as_ref)
                .and_then(Value::object);
        }
        self.homes.insert(o, Home { at, held });
    }

    /// Where object `o` is held in place, as its last view or span recorded it (`homes`): a
    /// write through the view or span is a write of that place. If its holder has moved since,
    /// it is the place below the outermost object on the recorded way that still holds `o`
    /// there, so the write still stamps every object that holds it in place, and a read of one
    /// whole sees it wherever it now lives (decision 7101). A home that is a box's contents
    /// whole (`Slot::Whole`) is `Root::Obj(o)` itself, the place its callers fall back to, so
    /// it is not told apart (decision 6702).
    pub(super) fn home(&self, o: Id) -> Option<Place<'p>> {
        let h = self.homes.get(&o)?;
        if let Ok((s, _)) = self.walk(&h.at)
            && matches!(self.slot_val(s), Some(&Value::Obj(x)) if x == o)
        {
            return Some(h.at.clone());
        }
        let (mut next, mut from) = (o, None);
        for &(x, i, k) in h.held.iter().rev() {
            match self.objs[x].fields.get(i) {
                Some(Some(Value::Obj(y))) if *y == next => (next, from) = (x, Some(k)),
                _ => break,
            }
        }
        Some(Place {
            root: Root::Obj(next),
            path: h.at.path[from?..].to_vec(),
            via: 0,
        })
    }

    /// Makes the uninitialised struct `t` in `s` an object whose fields are all uninitialised.
    fn open_slot(&mut self, s: Slot, t: &Ty) -> R<()> {
        let Ty::Named(name, _, targs) = t else {
            return ill(format!("a field of an uninitialised `{t}` is used"));
        };
        let Some(decl) = self.idx.struct_decl(name) else {
            return ill(format!("no struct `{}`", name.as_str()));
        };
        let env = type_env(None, &decl.tparams, targs.clone());
        let vals = decl
            .fields
            .iter()
            .map(|f| Value::Uninit(Rc::new(subst_ty_env(&f.ty, &env).into_owned())))
            .collect();
        let o = self.struct_obj(decl, targs.clone(), (0..decl.fields.len()).collect(), vals);
        self.set_slot(s, Some(Value::Obj(o)));
        Ok(())
    }

    /// Whether `v` is, or holds in a field, a value not yet initialised (R-Init).
    pub(super) fn holds_uninit(&self, v: &Value<'p>) -> bool {
        self.uninit_made && self.uninit_in(v)
    }

    fn uninit_in(&self, v: &Value<'p>) -> bool {
        matches!(v, Value::Uninit(_))
            || v.object()
                .is_some_and(|o| (self.objs[o].fields.iter().flatten()).any(|f| self.uninit_in(f)))
    }

    /// Agrees with the checker's `is_copy`: a `Box[r] T` moves even when `T` is bitcopy.
    pub(super) fn copyable(&self, v: &Value<'p>) -> bool {
        match v {
            Value::Ptr { .. } | Value::Mem { .. } | plain!() => true,
            Value::Obj(o) => !self.objs[*o].boxed && self.bitcopy(*o),
            Value::Rc(_)
            | Value::Cont(_)
            | Value::Queue(_)
            | Value::Owner(_)
            | Value::Atomic(_)
            | Value::Mutex(_)
            | Value::Slots(_)
            | Value::Fd(_)
            | Value::Group(..)
            | Value::Uninit(_) => false,
        }
    }

    fn bitcopy(&self, o: Id) -> bool {
        let obj = &self.objs[o];
        match obj.kind {
            // A generic struct or enum is `copy` per instance (R-Kinds clause 5); a concrete
            // struct is what it declares, so an unchecked `copy` struct of a `Cont` duplicates it.
            ObjKind::Struct(s) => {
                s.copy
                    && (s.tparams.is_empty()
                        || (obj.fields.iter().flatten()).all(|v| self.copyable(v)))
            }
            ObjKind::Variant(e, _) => {
                e.copy && (obj.fields.iter().flatten()).all(|v| self.copyable(v))
            }
            // An array is `copy` as its element (R-Array): every element copies; a byte store's
            // bytes always.
            ObjKind::Array(..) => (obj.fields.iter().flatten()).all(|v| self.copyable(v)),
            ObjKind::Rc(_) | ObjKind::Cell | ObjKind::Dyn => false,
        }
    }

    /// A bitcopy struct, enum or array copies its inline fields too; references stay shared.
    /// The copy pays for its fields (`pay_bytes`), so copying a large array is no free step;
    /// a byte store's copy pays and counts its bytes as a fresh one does (`byte_array`).
    pub(super) fn copy(&mut self, v: &Value<'p>) -> R<Value<'p>> {
        let Some(o) = v.object() else {
            return Ok(v.clone());
        };
        let src = &self.objs[o];
        if let ObjKind::Array(_, _, Store::Bytes) = src.kind {
            let bytes = src.bytes.clone();
            self.pay_bytes(bytes.len())?;
            return Ok(Value::Obj(self.byte_array(bytes, true)));
        }
        let (kind, targs, mut fields, thread) =
            (src.kind, src.targs.clone(), src.fields.clone(), src.thread);
        self.pay_bytes(SLOT_BYTES * fields.len())?;
        for f in fields.iter_mut().flatten() {
            if f.object().is_some() {
                *f = self.copy(f)?;
            }
        }
        Ok(Value::Obj(self.new_obj(kind, targs, fields, thread)))
    }

    /// Reads a place: copies a copyable value, moves anything else. A pointer read past a
    /// handle is marked so (`Value::Ptr::past`).
    pub(super) fn read(&mut self, p: &Place<'p>) -> R<Value<'p>> {
        let mut zone = Zone::OPEN;
        let s = self.walk_in(p, None, &mut zone)?.0;
        if let Slot::Len(n) = s {
            return Ok(Value::Fixed(IntTy::Usize, n as i128));
        }
        if self.slot_val(s).is_some_and(|v| self.holds_uninit(v)) {
            return ill("read of an uninitialised value");
        }
        if let Slot::Raw(a, k) = s {
            self.raw_init(a, k)?;
        }
        let v = if let Slot::Whole(o) = s {
            // The object's storage itself (a box's contents), not a box value: read whole, or
            // moved out whole (decision 2281).
            let copied = self.bitcopy(o);
            self.whole_access(o, if copied { Acc::Read } else { Acc::Write })?;
            let v = Value::Obj(o);
            if copied { self.copy(&v)? } else { v }
        } else {
            let Some(v) = self.slot_val(s) else {
                return viol(Monitor::ObjectLiveness, "a moved-out place is read");
            };
            if self.copyable(v) {
                let mut v = v.clone();
                self.race(s, Acc::Read)?;
                if let (Value::Ptr { past, .. }, true) = (&mut v, zone.is_past()) {
                    *past = true;
                }
                self.copy(&v)?
            } else {
                self.race(s, Acc::Write)?;
                self.set_slot(s, None).expect("present")
            }
        };
        self.touch(&v)?;
        Ok(v)
    }

    /// Inspects a place without moving.
    pub(super) fn peek(&self, p: &Place<'p>) -> R<Value<'p>> {
        match self.slot(p)? {
            Slot::Whole(o) => Ok(Value::Obj(o)),
            Slot::Len(n) => Ok(Value::Fixed(IntTy::Usize, n as i128)),
            Slot::Raw(a, k) => {
                self.raw_init(a, k)?;
                self.slot_val(Slot::Raw(a, k)).cloned().map_or_else(
                    || viol(Monitor::Raw, "a borrow of a raw slot is used uninitialised"),
                    Ok,
                )
            }
            s => self.slot_val(s).cloned().map_or_else(
                || viol(Monitor::ObjectLiveness, "a moved-out place is read"),
                Ok,
            ),
        }
    }

    /// Stores `v` over the whole object `o`, storage of its own rather than a slot (a pool node,
    /// a box's contents): `o` keeps its identity and storage, and the returned inline object
    /// holds what it held.
    pub(super) fn replace_whole(&mut self, o: Id, v: Value<'p>) -> R<Value<'p>> {
        let Value::Obj(n) = v else {
            return ill("a whole object is assigned a value that is not one");
        };
        let views = self.viewed(Some(o));
        let slots = self.objs[o].fields.len().max(self.objs[n].fields.len());
        for i in 0..slots {
            self.race(Slot::Field(o, i), Acc::Write)?;
        }
        let bytes = self.objs[o].bytes.len().max(self.objs[n].bytes.len());
        self.elems_access(o, 0, bytes, Acc::Write)?;
        let new = &mut self.objs[n];
        let (kind, mut targs, mut fields) = (
            new.kind,
            mem::take(&mut new.targs),
            mem::take(&mut new.fields),
        );
        let (mut bytes, mut charged) = (mem::take(&mut new.bytes), mem::take(&mut new.charged));
        let old = &mut self.objs[o];
        let old_kind = mem::replace(&mut old.kind, kind);
        mem::swap(&mut old.targs, &mut targs);
        mem::swap(&mut old.fields, &mut fields);
        mem::swap(&mut old.bytes, &mut bytes);
        mem::swap(&mut old.charged, &mut charged);
        let held = &mut self.objs[n];
        (held.kind, held.targs, held.fields) = (old_kind, targs, fields);
        (held.bytes, held.charged) = (bytes, charged);
        if self.na.watching() {
            // Both layouts' slots: an object only the old layout held moved out with it.
            for i in 0..slots {
                let held = (self.objs[n].fields.get(i).and_then(Option::as_ref))
                    .is_none_or(|v| v.object().is_some());
                self.na_stored(Slot::Field(o, i), held);
            }
        }
        self.reseat(Some(o), views);
        Ok(Value::Obj(n))
    }

    /// Exchanges what the whole objects `a` and `b` hold (`swap` of two boxes' contents): `b`'s
    /// contents stored over `a` (`replace_whole`), whose old contents `b` then holds, so each of
    /// `b`'s slots, at both layouts, was stored to over what `b` held there (`na_stored`), as
    /// `a`'s were: the state two `replace`s through a temporary leave.
    pub(super) fn exchange_whole(&mut self, a: Id, b: Id) -> R<()> {
        let views = self.viewed(Some(b));
        self.replace_whole(a, Value::Obj(b))?;
        self.reseat(Some(b), views);
        if self.na.watching() {
            let slots = self.objs[a].fields.len().max(self.objs[b].fields.len());
            for i in 0..slots {
                let held = (self.objs[a].fields.get(i).and_then(Option::as_ref))
                    .is_none_or(|v| v.object().is_some());
                self.na_stored(Slot::Field(b, i), held);
            }
        }
        Ok(())
    }

    pub(super) fn cell_val(&self, c: Id) -> R<Value<'p>> {
        self.peek(&Place::at(Root::Cell(c)))
    }

    pub(super) fn read_var(&mut self, env: &Env<'_>, x: &str) -> R<Value<'p>> {
        match lookup(env, x) {
            Some(Bind::Cell(c)) => self.read_cell(c),
            None => {
                if let Some((e, v)) = self.idx.variant(x) {
                    if !e.tparams.is_empty() {
                        return ill(format!(
                            "`{}` takes {} type arguments, given 0",
                            e.name,
                            e.tparams.len()
                        ));
                    }
                    if !v.fields.is_empty() {
                        return ill(format!("variant `{x}` takes {} arguments", v.fields.len()));
                    }
                    return Ok(Value::Obj(self.variant_obj(e, v, Vec::new(), Vec::new())));
                }
                ill(format!("`{x}` is not a value in scope"))
            }
            _ => ill(format!("`{x}` is not a value in scope")),
        }
    }

    /// Reads local `c` as `read` reads its place: a scalar `scalar_cell` copies out leaves the
    /// provenance of a local, what `read` leaves of its walk; any other read takes `read`'s way.
    fn read_cell(&mut self, c: Id) -> R<Value<'p>> {
        if let Some(v) = self.scalar_cell(c) {
            self.via.set(0);
            return Ok(v);
        }
        self.read(&Place::at(Root::Cell(c)))
    }

    /// The scalar (`Value::scalar`) local `c` holds, when reading it is its copy: neither the
    /// data-race nor the `noalias` monitor records the access. An ended local holds nothing: its
    /// value is taken where it ends (`end_cells`), and a walk to it stops the run (`dead_cell`).
    #[inline]
    pub(super) fn scalar_cell(&self, c: Id) -> Option<Value<'p>> {
        if self.hb.recording() || self.na.watching() {
            return None;
        }
        self.cells[c].val.as_ref().filter(|v| v.scalar()).cloned()
    }

    /// Writes `v` over local `c` (assignment `at`) as `write` writes its place. Over a scalar
    /// (held by a live local, as `scalar_cell` says), with neither the data-race nor the
    /// `noalias` monitor recording an access, that write is its stamp, its store and the
    /// provenance of a local: the value written over owes nothing, so a free owed meanwhile
    /// waits for nothing of it.
    pub(super) fn write_cell(&mut self, c: Id, v: Value<'p>, at: &'p Expr) -> R<()> {
        if !self.hb.recording()
            && !self.na.watching()
            && self.cells[c].val.as_ref().is_some_and(Value::scalar)
        {
            self.via.set(0);
            self.stamp += 1;
            let cell = &mut self.cells[c];
            cell.stamp = self.stamp;
            cell.val = Some(v);
            return Ok(());
        }
        self.write(&Place::at(Root::Cell(c)), v, at)
    }

    /// Reads local `x` for a consuming form (`discard`, `forget`, `destroy`, `resume`, a guard).
    pub(super) fn take_var(&mut self, env: &Env<'_>, x: &str) -> R<Value<'p>> {
        let Some(Bind::Cell(c)) = lookup(env, x) else {
            return ill(format!("`{x}` is not a value in scope"));
        };
        if !self.cells[c].live {
            return self.dead_cell(x);
        }
        if self.cells[c].val.is_none() {
            return viol(
                Monitor::ObjectLiveness,
                format!("`{x}` used after it was moved"),
            );
        }
        self.read(&Place::at(Root::Cell(c)))
    }

    /// Follows references to the value `pick` accepts; each hop costs fuel, so a reference
    /// cycle is inconclusive.
    pub(super) fn follow(
        &mut self,
        mut v: Value<'p>,
        what: &str,
        pick: impl Fn(&Self, &Value<'p>) -> Option<Id>,
    ) -> R<Id> {
        loop {
            if let Some(id) = pick(self, &v) {
                return Ok(id);
            }
            let Value::Ref(p, _) = v else {
                return ill(format!("{} is not {what}", self.show(&v)));
            };
            self.tick()?;
            v = self.peek(&p)?;
        }
    }

    pub(super) fn queue_at(&mut self, e: &'p Expr, env: &Env<'_>) -> R<Id> {
        let v = self.peek(&self.place(e, env)?)?;
        self.follow(v, "a queue", |_, v| match *v {
            Value::Queue(q) => Some(q),
            _ => None,
        })
    }

    /// `o`'s destructor ran or a consumer took its contents (`match`, an unwrap, `gen_free`):
    /// it is destroyed, and what is left of its contents is freed.
    pub(super) fn consumed(&mut self, o: Id) {
        self.objs[o].mark_destroyed();
        self.free_contents(o, Monitor::ObjectLiveness);
    }

    /// Whether `o` is inline storage: a value's own, in no region and not a box, so its storage
    /// ends with the value.
    fn inline(&self, o: Id) -> bool {
        let obj = &self.objs[o];
        !obj.boxed && obj.region.is_none()
    }

    /// The value holding `o` is dropped or given up: an inline object's storage ends with it,
    /// and a stale borrow into it is borrow-liveness's.
    pub(super) fn end_inline(&mut self, o: Id) {
        self.end_storage(o, Monitor::BorrowLiveness);
    }

    /// The storage holding `o` ends without a destructor: if `o` is inline, it ends with it,
    /// its contents freed (`free_contents`) and a stale access to it reported by `why`.
    pub(super) fn end_storage(&mut self, o: Id, why: Monitor) {
        if self.inline(o) {
            self.objs[o].mark_ended(why);
            self.free_contents(o, why);
        }
    }

    /// Frees `o`'s contents and returns their memory (`MAX_MEMORY`): its bytes and its fields,
    /// whose values die with it. An inline object a field holds has no other owner, so its
    /// storage ends too, a stale access to it reported by `why`. Each inline struct, variant or
    /// array freed gives its slot back (`Arena::free`): what still names it is stale.
    pub(super) fn free_contents(&mut self, o: Id, why: Monitor) {
        let mut work = vec![o];
        while let Some(o) = work.pop() {
            let obj = &mut self.objs[o];
            let (fields, charged) = obj.take_contents();
            self.mem -= charged;
            let reusable = obj.reusable();
            for f in fields.into_iter().flatten() {
                if let Value::Obj(c) = f
                    && self.inline(c)
                {
                    self.objs[c].mark_ended(why);
                    work.push(c);
                }
            }
            if reusable {
                self.objs.free(o);
            }
        }
    }

    /// The checks every access through a raw pointer makes: the allocation is live and `index`
    /// is one of its slots.
    pub(super) fn raw_access(&self, a: usize, index: usize, by: RawUse) -> R<()> {
        self.raw_live(a, by)?;
        let raw = &self.raw[a];
        if index >= raw.len {
            return viol(
                Monitor::Raw,
                format!(
                    "{by} at slot {index} of a raw allocation of {} slots",
                    raw.len
                ),
            );
        }
        Ok(())
    }

    /// Raw allocation `a` is still storage: not freed or moved, and, an array's view, the array
    /// still live; `by` names what reaches it.
    pub(super) fn raw_live(&self, a: usize, by: impl fmt::Display) -> R<()> {
        let raw = &self.raw[a];
        if raw.freed {
            return viol(Monitor::Raw, format!("{by} through {}", raw.gone()));
        }
        if let Some(o) = raw.elems
            && self.check_obj(o).is_err()
        {
            return viol(
                Monitor::Raw,
                format!("{by} through a view of an array whose storage ended"),
            );
        }
        Ok(())
    }

    /// The location the race monitor tracks slot `k` of raw allocation `a` as: of an array's
    /// view, the array's element, which safe code reaches as a field too.
    pub(super) fn raw_loc(&self, a: Id, k: usize) -> Loc {
        match self.raw[a].elems {
            Some(o) => Loc::Field(o, k),
            None => Loc::Raw(a, k),
        }
    }

    /// Raw allocation `a` is freed (`free_raw`, or its region's release): its slots are freed
    /// and their memory returned. An inline object a slot still holds dies with it, a stale
    /// access to it reported by `why`.
    pub(super) fn free_raw(&mut self, a: Id, why: Monitor) {
        let raw = &mut self.raw[a];
        raw.freed = true;
        let slots = std::mem::take(&mut raw.slots);
        self.mem -= std::mem::take(&mut raw.charged);
        for v in slots.into_values() {
            if let Value::Obj(o) = v {
                self.end_storage(o, why);
            }
        }
    }

    /// A use of raw slot `index` through a borrow needs it initialised.
    pub(super) fn raw_init(&self, a: usize, index: usize) -> R<()> {
        if self.slot_val(Slot::Raw(a, index)).is_none() {
            return viol(
                Monitor::Raw,
                format!("a borrow of raw slot {index} is used before it is initialised"),
            );
        }
        Ok(())
    }

    /// The access a raw read of slot `index` makes: a write when it moves the value out (one
    /// that is not copyable), for the race detector, a read when it copies it.
    pub(super) fn raw_read_acc(&self, a: usize, index: usize) -> Acc {
        match self.slot_val(Slot::Raw(a, index)) {
            Some(v) if !self.copyable(v) => Acc::Write,
            _ => Acc::Read,
        }
    }

    /// Takes the value of slot `index` for a move, or copies it when its type is copyable.
    pub(super) fn raw_take(&mut self, a: usize, index: usize, op: &str) -> R<Value<'p>> {
        let Some(v) = self.slot_val(Slot::Raw(a, index)).cloned() else {
            return viol(Monitor::Raw, format!("`{op}` of an uninitialised slot"));
        };
        if self.copyable(&v) {
            self.copy(&v)
        } else {
            self.set_slot(Slot::Raw(a, index), None);
            Ok(v)
        }
    }
}

/// The access hub: the store computes the locations an access covers and tells the monitors,
/// the data-race monitor (`Hb`, decision 134) and the `noalias` monitor (`Na`, core.md §8.24),
/// which answer a conflict the store names.
impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Records a plain access of slot `s`; a write or read the current strand's clock does not
    /// order after a conflicting one is a data race.
    pub(super) fn race(&mut self, s: Slot, acc: Acc) -> R<()> {
        let loc = match s {
            Slot::Cell(c) => Loc::Cell(c),
            Slot::Field(o, i) => Loc::Field(o, i),
            Slot::Inst(i, j) => Loc::Inst(i, j),
            // A raw slot is tracked by its slot, accessed whole by `ptr_read`, `ptr_write`,
            // `ptr_copy`, `destroy_raw`, a reallocation's move and `free_raw`; an array view's
            // slot as the array's element (`raw_loc`). A view or its `len` is no access: the
            // byte built-ins and the device access a run of its elements (`elems_access`).
            Slot::Raw(a, k) => self.raw_loc(a, k),
            Slot::Whole(_) | Slot::RawSlice(..) | Slot::Len(_) => return Ok(()),
        };
        self.access(loc, acc)?;
        self.held_access(s, acc)
    }

    /// Records an access of each field of the value slot `s` holds in place, as an access of
    /// the slot whole is one of them: a borrow of the slot reaches its fields as fields
    /// (`Loc::Field`), through `ptr_ref` or `ptr_mut` for a raw slot, so a field read through
    /// one and a write, move or free of the slot are accesses of one location (decision 2281).
    pub(super) fn held_access(&mut self, s: Slot, acc: Acc) -> R<()> {
        match self.slot_val(s).and_then(Value::object) {
            Some(o) => self.inline_access(o, acc),
            None => Ok(()),
        }
    }

    /// Records an access of every field of object `o` held in place (not a box, which is
    /// storage of its own), and of the objects its fields hold in place.
    pub(super) fn inline_access(&mut self, o: Id, acc: Acc) -> R<()> {
        if (!self.hb.recording() && !self.na.watching()) || self.objs[o].boxed {
            return Ok(());
        }
        self.whole_access(o, acc)
    }

    /// Records an access of object `o` whole, its own storage or held in place: each field, the
    /// objects its fields hold in place, and a byte store's elements (`elems_access`). Its
    /// fields pay as a copy's do (`M::copy`), so a large array moved whole is no free step.
    pub(super) fn whole_access(&mut self, o: Id, acc: Acc) -> R<()> {
        let recording = self.hb.recording();
        if !recording && !self.na.watching() {
            return Ok(());
        }
        if let ObjKind::Array(_, _, Store::Bytes) = self.objs[o].kind {
            return self.elems_access(o, 0, self.objs[o].bytes.len(), acc);
        }
        if recording {
            self.pay_bytes(SLOT_BYTES * self.objs[o].fields.len())?;
        }
        for i in 0..self.objs[o].fields.len() {
            self.access(Loc::Field(o, i), acc)?;
            if let Some(&Value::Obj(inner)) = self.objs[o].fields[i].as_ref() {
                self.inline_access(inner, acc)?;
            }
        }
        Ok(())
    }

    /// Records a plain access of elements `off .. off + n` of array `o` by a byte built-in or
    /// the device, one per element, each a shadow location as a slot is: once recording, an
    /// element pays a unit of fuel, as the step that accesses a slot does.
    pub(super) fn elems_access(&mut self, o: Id, off: usize, n: usize, acc: Acc) -> R<()> {
        let recording = self.hb.recording();
        if !recording && !self.na.watching() {
            return Ok(());
        }
        for i in off..off + n {
            self.access(Loc::Field(o, i), acc)?;
            if recording {
                self.pay(1)?;
            }
        }
        Ok(())
    }

    /// Records a plain access of `loc`, which races with a conflicting one its strand's clock
    /// does not order after (`Hb::access`), and which the `noalias` monitor judges against the
    /// live activations' routes (`Na::access`).
    pub(super) fn access(&mut self, loc: Loc, acc: Acc) -> R<()> {
        if self.na.watching() {
            self.na_access(loc, acc);
        }
        if !self.hb.recording() {
            return Ok(());
        }
        let own = self.own_loc(loc);
        let Err(race) = self.hb.access(loc, acc, own) else {
            return Ok(());
        };
        let name = self.loc_name(loc);
        // No safe code reaches a raw slot, or a field of a value held in one.
        let raw =
            matches!(loc, Loc::Raw(..)) || matches!(loc, Loc::Field(o, _) if self.held_in_raw(o));
        viol_on(Monitor::DataRace, raw, race.detail(acc, &name))
    }

    /// Whether object `o` is held in place in a live raw slot, there or inside an object held
    /// so: its fields are reached through borrows made by `ptr_ref` or `ptr_mut`. Read only where
    /// a race is reported, so it records nothing for the sleep sets.
    fn held_in_raw(&self, o: Id) -> bool {
        fn holds(objs: &Arena<Obj<'_>>, x: Id, o: Id) -> bool {
            let obj = objs.peek(x);
            x == o
                || (!obj.boxed
                    && (obj.fields.iter().flatten())
                        .any(|f| matches!(f, &Value::Obj(y) if holds(objs, y, o))))
        }
        (self.raw.untracked()).filter(|r| !r.freed).any(|r| {
            (r.slots.values()).any(|v| matches!(v, &Value::Obj(x) if holds(&self.objs, x, o)))
        })
    }

    /// Whether `loc` belongs to an element the running transition made: no other transition
    /// reaches its shadow before this one ends, so the sleep sets need not record it.
    fn own_loc(&self, loc: Loc) -> bool {
        match loc {
            Loc::Cell(c) => self.cells.own(c),
            Loc::Field(o, _) => self.objs.own(o),
            Loc::Inst(i, _) => self.insts.own(i),
            Loc::Queue(q) => self.queues.own(q),
            Loc::PoolSlot(r, _) | Loc::Allocator(r) => self.regions.own(r),
            Loc::Raw(a, _) => self.raw.own(a),
        }
    }

    fn loc_name(&self, loc: Loc) -> String {
        match loc {
            Loc::Cell(c) => self.cells[c].name.to_string(),
            Loc::Field(o, i) => match self.objs[o].kind {
                ObjKind::Struct(s) => format!("{}.{}", s.name, s.fields[i].name),
                ObjKind::Array(_, _, Store::Bytes) => format!("byte {i} of a byte buffer"),
                ObjKind::Array(..) => format!("Array[{i}]"),
                kind => format!("{}.{i}", kind.name()),
            },
            Loc::Inst(i, j) => format!("self.{}", self.insts[i].fields[j].0),
            Loc::Queue(_) => "a queue".into(),
            Loc::PoolSlot(r, s) => format!("pool slot {s} of region r{r}"),
            Loc::Allocator(r) => format!("the allocator of region r{r}"),
            Loc::Raw(_, k) => format!("slot {k} of a raw allocation"),
        }
    }

    /// The activation whose parameters `params` were just bound to `cells`, in type environment
    /// `env`, begins: each parameter native code marks `noalias` gets a fresh tag (`Na::enter`).
    pub(super) fn na_enter(
        &mut self,
        params: &'p [Param],
        cells: &[Id],
        env: &Env<'p>,
        who: &'p str,
    ) {
        for (p, &c) in params.iter().zip(cells) {
            // Only a borrow is marked, and only a borrow or a type parameter substitutes to one.
            if !matches!(p.ty, Ty::Borrow(..) | Ty::Param(_)) {
                continue;
            }
            let alias = |m: &Self| {
                let ty = subst_ty_env(&p.ty, env);
                m.idx.param_alias(&ty)
            };
            // A non-generic activation's parameter types are its declaration's.
            let alias = if type_args(env).is_none() {
                self.prep.alias(p, || alias(self))
            } else {
                alias(self)
            };
            let readonly = match alias {
                Alias::Unique => false,
                Alias::Frozen => true,
                Alias::May => continue,
            };
            let Some(Value::Ref(q, a)) = &self.cells[c].val else {
                continue;
            };
            let (q, a) = (Rc::clone(q), *a);
            let place = self.na.enter(Place::clone(&q), c, who, &p.name, readonly);
            self.cells[c].val = Some(Value::Ref(Rc::new(place), a));
        }
    }

    /// An access of `loc`, through the reference `Na::via` names: a conflict of routes is the
    /// run's first hit, unless it has one.
    fn na_access(&mut self, loc: Loc, acc: Acc) {
        if self.na.stale() {
            self.na_refresh();
        }
        if let Some(route) = self.na.access(loc, acc, self.via.get()) {
            let detail = route.detail(&self.na_loc(loc));
            let (span, trace, stdout) = (self.span, self.trace.len(), self.stdout.len());
            (self.na).hit(detail, route.by_unsafe, span, trace, stdout);
        }
    }

    /// Slot `s` was just stored to over a value that `held` an object or nothing (`Na::stored`).
    /// After the store, never at the access before it, or the next access, which may come
    /// before the store (the old value's fields, `held_access`), computes the footprint from
    /// what the slot held.
    fn na_stored(&mut self, s: Slot, held: bool) {
        if !held {
            return;
        }
        if let Some(loc) = self.slot_loc(s) {
            self.na.stored(loc);
        }
    }

    /// Computes again the footprints a write may have changed since they were computed, and the
    /// shares of the covered slots a store reached (`Na::take_dirty`) first, which a footprint's
    /// stretch reads.
    fn na_refresh(&mut self) {
        for s in self.na.take_dirty() {
            let objs = self.na_share(s);
            self.na.fill(s, objs);
        }
        for i in 0..self.na.live() {
            if let Some(p) = self.na.stale_place(i) {
                let foot = self.na_foot(p);
                self.na.set_foot(i, foot);
                let (raw, objs) = (&self.raw, &self.objs);
                let objects = |s: Slot| match s {
                    Slot::Raw(a, _) => raw[a].objects,
                    Slot::Field(o, _) => {
                        (objs[o].fields.iter().flatten()).any(|v| v.object().is_some())
                    }
                    _ => true,
                };
                for s in self.na.missing(i, objects) {
                    let objs = self.na_share(s);
                    self.na.fill(s, objs);
                }
            }
        }
        self.na.refreshed();
    }

    /// The objects the value in slot `s` holds in place, it included: a covered slot's share.
    fn na_share(&self, s: Slot) -> Vec<Id> {
        let mut f = Foot::default();
        self.na_held(s, &mut f);
        f.into_objs()
    }

    /// The location slot `s` is, when it is one place.
    fn slot_loc(&self, s: Slot) -> Option<Loc> {
        match s {
            Slot::Cell(c) => Some(Loc::Cell(c)),
            Slot::Field(o, i) => Some(Loc::Field(o, i)),
            Slot::Inst(i, j) => Some(Loc::Inst(i, j)),
            Slot::Raw(a, k) => Some(self.raw_loc(a, k)),
            _ => None,
        }
    }

    /// The locations `p`'s referent holds in place now, none once it is gone, and the slots its
    /// walk passes on the way.
    fn na_foot(&self, p: &Place<'p>) -> Foot {
        let via = self.via.get();
        let mut f = Foot::default();
        for k in 0..p.path.len() {
            let prefix = Place {
                root: p.root,
                path: p.path[..k].to_vec(),
                via: p.via,
            };
            if let Ok((s, _)) = self.walk(&prefix)
                && let Some(l) = self.slot_loc(s)
            {
                f.pass(l);
            }
        }
        let walked = self.walk(p);
        self.via.set(via);
        let Ok((s, _)) = walked else {
            return f;
        };
        if let Some(l) = self.slot_loc(s) {
            f.hold(l);
        }
        match s {
            Slot::Whole(o) => {
                self.na_inline(o, &mut f);
                return f;
            }
            Slot::RawSlice(a, k, n) => {
                f.hold_stretch(a, self.raw[a].elems, k, n);
                return f;
            }
            Slot::Len(_) => return f,
            _ => {}
        }
        self.na_held(s, &mut f);
        f
    }

    /// The objects the value in slot `s` holds in place, it included.
    fn na_held(&self, s: Slot, f: &mut Foot) {
        if let Some(&Value::Obj(o)) = self.slot_val(s)
            && !self.objs[o].boxed
        {
            self.na_inline(o, f);
        }
    }

    /// Object `o` and every object it holds in place.
    fn na_inline(&self, o: Id, f: &mut Foot) {
        if !f.hold_obj(o) {
            return;
        }
        for v in self.objs[o].fields.iter().flatten() {
            if let &Value::Obj(x) = v
                && !self.objs[x].boxed
            {
                self.na_inline(x, f);
            }
        }
    }

    fn na_loc(&self, loc: Loc) -> String {
        match loc {
            Loc::Cell(c) => format!("`{}`", self.cells[c].name),
            Loc::Field(o, i) => match self.objs[o].kind {
                ObjKind::Array(_, _, Store::Bytes) => format!("byte {i} of a byte buffer"),
                ObjKind::Array(..) => format!("element {i} of an array"),
                _ => format!("field {i} of a `{}`", self.ty(o)),
            },
            Loc::Inst(..) => "handler state".into(),
            _ => "a raw slot".into(),
        }
    }

    /// Ends a run that ended in `r` with its first `noalias` hit, unless another monitor's
    /// violation ended it (`frozen_report`'s rule): the `unsafe` code's obligation when a route
    /// of it went through the user's own raw-pointer built-ins (`alias::UNSAFE`), else the
    /// checker's.
    pub(super) fn na_report<T>(&mut self, r: R<T>) -> R<T> {
        if matches!(r, Err(Stop::Violation(..) | Stop::Pruned)) {
            return r;
        }
        let Some((detail, by_unsafe)) =
            (self.na).rewind(&mut self.span, &mut self.trace, &mut self.stdout)
        else {
            return r;
        };
        viol_on(Monitor::Noalias, by_unsafe, detail)
    }
}
