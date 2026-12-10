//! Inline arrays `Array[n] T` (R-Array). An array is an object (`ObjKind::Array`) whose fields
//! are its elements in index order, so a move, a copy (every element copies), the liveness,
//! loan, race and migration monitors, `owes`, the end of storage and the drop walks treat an
//! element as they treat a struct field, and `destroy` runs the elements' glue in index order
//! (`drop_fields`). An element's place is a `PathStep::Elem` step below the array's place. A
//! view (`array_view`) is a raw allocation naming the array (`RawAlloc::elems`, raw.rs): the
//! slice functions reach the elements through it with the raw built-ins, under the `raw`
//! monitor.

use super::bytes::int_arg;
use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// An array of `elems`, in index order, each of layout `elem` (`T`'s): what a literal's
    /// operands or `array_repeat`'s copies make. It pays for its elements (`pay_bytes`) and
    /// counts them against `MAX_MEMORY` (`new_obj`).
    pub(super) fn array_obj(
        &mut self,
        elems: Vec<Value<'p>>,
        elem: (usize, usize),
    ) -> R<Value<'p>> {
        self.pay_bytes(SLOT_BYTES * elems.len())?;
        let fields = elems.into_iter().map(Some).collect();
        // Portable as its elements are: they carry their own creator threads (`touch`).
        let o = self.new_obj(ObjKind::Array(elem.0, elem.1), Vec::new(), fields, None);
        self.within_memory()?;
        Ok(Value::Obj(o))
    }

    /// `[e1, …, en]` at `at`: its operands, evaluated left to right, moved into its elements.
    pub(super) fn array_lit(
        &mut self,
        at: &'p Expr,
        vals: Vec<Value<'p>>,
        env: &Env<'_>,
    ) -> R<Value<'p>> {
        if vals.is_empty() {
            return ill("an array literal has at least one element");
        }
        let elem = self.elem_layout(at, env);
        self.array_obj(vals, elem)
    }

    /// The element layout of the array literal or `array_repeat` call `at` makes: its element
    /// type's as the check recorded it (`Index::array_elem`) under `env`'s type arguments; an
    /// unchecked run, with no types, takes a word per element.
    fn elem_layout(&self, at: &Expr, env: &Env<'_>) -> (usize, usize) {
        let t = self.idx.array_elem(at).unwrap_or(&Ty::Error);
        self.ty_layout(&subst_ty_env(t, env))
    }

    /// The array built-ins on their evaluated operands (R-Array).
    pub(super) fn array_op(
        &mut self,
        op: ArrayOp,
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        match op {
            // `n` copies of the `copy` value `x`; with none, `x` is dropped.
            ArrayOp::Repeat => {
                let (Some(n), Some(x)) = (vals.pop(), vals.pop()) else {
                    return ill("`array_repeat` takes a value and a length");
                };
                let n = int_arg(&n)?;
                if !(0..=BYTES_MAX).contains(&n) {
                    return ill(format!(
                        "`array_repeat` length {n} is outside `0..={BYTES_MAX}`"
                    ));
                }
                let Some(at) = self.point else {
                    return ill("`array_repeat` runs at no call");
                };
                let elem = self.elem_layout(at, &env);
                let mut elems = Vec::with_capacity(n as usize);
                for _ in 1..n {
                    elems.push(self.copy(&x)?);
                }
                if n == 0 {
                    self.dropped(None, name, x)?;
                } else {
                    elems.push(x);
                }
                Ok(Mode::Ret(self.array_obj(elems, elem)?))
            }
            ArrayOp::Get | ArrayOp::Replace | ArrayOp::Ref | ArrayOp::Mut => {
                let x = match op {
                    ArrayOp::Replace => vals.pop(),
                    _ => None,
                };
                let (Some(i), Some(a)) = (vals.pop(), vals.pop()) else {
                    return ill(format!("`{name}` takes an array and an index"));
                };
                let (q, o, acc) = self.array_arg(&a, name)?;
                let n = self.objs[o].fields.len();
                let i = int_arg(&i)?;
                let i = match usize::try_from(i) {
                    Ok(i) if i < n => i,
                    _ => return self.array_trap(op, &caps, (i, n), env),
                };
                let p = q.with(PathStep::Elem(i));
                match (op, x) {
                    (ArrayOp::Get, _) => Ok(Mode::Ret(self.read(&p)?)),
                    (ArrayOp::Replace, Some(x)) => Ok(Mode::Ret(self.replace_elem(&p, x)?)),
                    _ => {
                        // A borrow of the element, made as `&e[i]` would be (`ExprKind::Borrow`).
                        let (p, zone) = self.resolve_in(p, self.through(Zone::OPEN, acc))?;
                        let acc = self.access_in(&p, op == ArrayOp::Mut, zone);
                        Ok(Mode::Ret(Value::Ref(Rc::new(p), acc)))
                    }
                }
            }
            // The `n` elements as a slice view of length `n`: a view of the array's own raw
            // allocation (`array_view_alloc`), metadata as `ptr_slice`'s view is. It is a borrow
            // of the array made now, as `&*a` is (`access_in`): past a handle it freezes nothing,
            // else a shared one freezes the elements (`walk_in`'s view arm).
            ArrayOp::View | ArrayOp::ViewMut => {
                let Some(a) = vals.pop() else {
                    return ill(format!("`{name}` takes an array"));
                };
                let (q, o, acc) = self.array_arg(&a, name)?;
                let n = self.objs[o].fields.len();
                let raw = self.array_view_alloc(o);
                // A store through the view writes the array where it is held (`stamp_write`).
                let (home, zone) = self.resolve_in(q, self.through(Zone::OPEN, acc))?;
                let via = home.via;
                self.set_home(o, home);
                let mut place = Place::at(Root::RawSlice(raw, 0, n));
                place.via = via;
                let acc = self.access_in(&place, op == ArrayOp::ViewMut, zone);
                Ok(Mode::Ret(Value::Ref(Rc::new(place), acc)))
            }
        }
    }

    /// An element built-in's index `i` past the end `n`: under `[p]` it panics through `p`; the
    /// proved form, written without one, fires the `fact` monitor, as the proved byte built-ins
    /// do: the entry fact `i < a.len` the checker relied on was false (R-EntryFact).
    fn array_trap(
        &mut self,
        op: ArrayOp,
        caps: &[Id],
        (i, n): (i128, usize),
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        if caps.is_empty() {
            return viol(
                Monitor::Fact,
                format!("`{}`: {OOB}, which its entry facts ruled out", op.name()),
            );
        }
        self.trigger_bounds(caps, i, n as i128, env)
    }

    /// The place and object of the array the borrow `v` of built-in `name` names, checked as a
    /// use of the borrow and of the array: the borrow is still valid (R-Loan), the array live.
    fn array_arg(&self, v: &Value<'p>, name: &str) -> R<(Place<'p>, Id, Access)> {
        let Value::Ref(q, acc) = v else {
            return ill(format!("`{name}` takes a borrow of an array"));
        };
        self.check_access(q, *acc)?;
        let o = match self.walk_through(q, *acc)? {
            // A box's contents, reached through `*b`.
            Slot::Whole(o) => o,
            s => {
                if let Slot::Raw(a, k) = s {
                    self.raw_init(a, k)?;
                }
                match self.slot_val(s) {
                    Some(&Value::Obj(o)) => o,
                    Some(Value::Uninit(_)) => return ill("read of an uninitialised value"),
                    Some(_) => return ill(format!("`{name}` takes a borrow of an array")),
                    None => return viol(Monitor::ObjectLiveness, "a moved-out place is read"),
                }
            }
        };
        self.check_obj(o)?;
        if !matches!(self.objs[o].kind, ObjKind::Array(..)) {
            return ill(format!("`{name}` takes a borrow of an array"));
        }
        Ok((Place::clone(q), o, *acc))
    }

    /// `array_replace`: `x` is stored into the element at `p`, a write of it, and the element
    /// it held is returned, its glue unrun: the caller owns it.
    fn replace_elem(&mut self, p: &Place<'p>, x: Value<'p>) -> R<Value<'p>> {
        let (s, deeper) = self.walk(p)?;
        if self.slot_val(s).is_none() {
            return viol(Monitor::ObjectLiveness, "a moved-out place is read");
        }
        self.race(s, Acc::Write)?;
        let via = self.via.get();
        self.stamp_write(deeper.as_ref().unwrap_or(p))?;
        let old = self.set_slot(s, Some(x)).expect("present");
        // What the element now holds is read field by field through a borrow (decision 2281).
        self.via.set(via);
        self.held_access(s, Acc::Write)?;
        self.touch(&old)?;
        Ok(old)
    }

    /// The raw allocation that is array `o`'s view, made at its first `array_view`: its slots
    /// are the array's elements (`RawAlloc::elems`), its slot layout the element's. One per
    /// array, so every view of it names the same slots, as a `Buf`'s views name its one
    /// allocation; it lives as long as the array, which `raw_live` checks.
    fn array_view_alloc(&mut self, o: Id) -> Id {
        if let Some(&a) = self.array_views.get(&o) {
            return a;
        }
        let ObjKind::Array(elem, align) = self.objs[o].kind else {
            unreachable!("`array_arg` found an array");
        };
        let a = self.raw.push(RawAlloc::view(
            self.objs[o].region.unwrap_or(HEAP_REGION),
            self.objs[o].fields.len(),
            elem,
            align.max(1),
            o,
        ));
        self.array_views.insert(o, a);
        a
    }
}
