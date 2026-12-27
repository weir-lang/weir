//! Inline arrays `Array[n] T` (R-Array). An array is an object (`ObjKind::Array`) whose elements
//! are, in index order, its fields, or for an `Array[n] u8` its bytes (`Store::Bytes`, decision
//! 12554), so a move, a copy (every element copies), the liveness, loan, race and migration
//! monitors, `owes`, the end of storage and the drop walks treat an element as they treat a
//! struct field, and `destroy` runs the elements' glue in index order (`drop_fields`). An
//! element's place is a `PathStep::Elem` step below the array's place, its slot `Slot::Field`,
//! whose value `Obj::elem` lends whichever the store. A view (`array_view`) is a raw allocation
//! naming the array (`RawAlloc::elems`, raw.rs): the slice functions reach the elements through
//! it with the raw built-ins, under the `raw` monitor, and the byte built-ins read and write a
//! run of them (`elem_bytes`, `put_elem_bytes`).

use super::bytes::int_arg;
use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// An array of `elems`, in index order, each of layout `elem` (`T`'s), held as `store`
    /// says: what a literal's operands or `array_repeat`'s copies make. It pays for what it
    /// holds as a copy of it does (`pay_bytes`, `M::copy`: a slot an element, a byte store its
    /// bytes) and counts it against `MAX_MEMORY` (`new_obj`, `byte_array`).
    pub(super) fn array_obj(
        &mut self,
        elems: Vec<Value<'p>>,
        (elem, store): ((usize, usize), Store),
    ) -> R<Value<'p>> {
        self.pay_bytes(match store {
            Store::Bytes => elems.len(),
            Store::Fields => SLOT_BYTES * elems.len(),
        })?;
        let o = match store {
            Store::Bytes => {
                let bytes = (elems.iter())
                    .map(|v| super::bytes::byte_arg(v))
                    .collect::<R<Vec<u8>>>()?;
                self.byte_array(bytes, true)
            }
            Store::Fields => {
                let fields = elems.into_iter().map(Some).collect();
                // Portable as its elements are: they carry their own creator threads (`touch`).
                self.new_obj(
                    ObjKind::Array(elem.0, elem.1, store),
                    Vec::new(),
                    fields,
                    None,
                )
            }
        };
        self.within_memory()?;
        Ok(Value::Obj(o))
    }

    /// An `Array[n] u8` holding `bytes` (`Store::Bytes`): portable, no creator thread; `charge`d
    /// its bytes against `MAX_MEMORY`, as static bytes are not (`static_bytes`).
    pub(super) fn byte_array(&mut self, bytes: Vec<u8>, charge: bool) -> Id {
        let n = bytes.len();
        let o = self.new_obj(
            ObjKind::Array(1, 1, Store::Bytes),
            Vec::new(),
            Vec::new(),
            None,
        );
        self.objs[o].bytes = bytes;
        if charge {
            self.objs[o].charged += n;
            self.mem += n;
        }
        o
    }

    /// Elements `off .. off + n` of array `o` as bytes: a byte store's run, or each `u8` value.
    pub(super) fn elem_bytes(&self, o: Id, off: usize, n: usize) -> R<Vec<u8>> {
        let obj = &self.objs[o];
        if let ObjKind::Array(_, _, Store::Bytes) = obj.kind {
            return Ok(obj.bytes[off..off + n].to_vec());
        }
        (off..off + n)
            .map(|i| match obj.elem(i) {
                Some(v) => super::bytes::byte_arg(v),
                None => viol(Monitor::ObjectLiveness, "a moved-out place is read"),
            })
            .collect()
    }

    /// Writes `data` over elements `off ..` of array `o`: a byte store's run, or each as a `u8`.
    pub(super) fn put_elem_bytes(&mut self, o: Id, off: usize, data: &[u8]) {
        let obj = &mut self.objs[o];
        if let ObjKind::Array(_, _, Store::Bytes) = obj.kind {
            obj.bytes[off..off + data.len()].copy_from_slice(data);
            return;
        }
        for (i, &b) in (off..).zip(data) {
            obj.set_elem(i, Some(Value::Fixed(IntTy::U8, i128::from(b))));
        }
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
        let elem = self.elem_layout(at, env, &vals[0]);
        self.array_obj(vals, elem)
    }

    /// The element layout of the array literal or `array_repeat` call `at` makes, and how it
    /// holds them: its element type's as the check recorded it (`Index::array_elem`) under
    /// `env`'s type arguments. A typed byte also identifies its compact layout without the
    /// checker (`--unchecked`); otherwise an unknown element occupies a word.
    fn elem_layout(&self, at: &Expr, env: &Env<'_>, first: &Value<'_>) -> ((usize, usize), Store) {
        let Some(t) = self.idx.array_elem(at) else {
            return match first {
                Value::Fixed(IntTy::U8, _) => ((1, 1), Store::Bytes),
                _ => (self.ty_layout(&Ty::Error), Store::Fields),
            };
        };
        let t = subst_ty_env(t, env);
        let store = Store::of(&t);
        (self.ty_layout(&t), store)
    }

    /// The array built-ins on their evaluated operands (R-Array).
    pub(super) fn array_op(
        &mut self,
        op: ArrayOp,
        targs: &[(Ty, Span)],
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        match op {
            ArrayOp::Empty => Ok(Mode::Ret(self.empty_array(targs, &env)?)),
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
                let elem = self.elem_layout(at, &env, &x);
                if elem.1 == Store::Bytes {
                    // Its copies are its byte, made at once.
                    let b = super::bytes::byte_arg(&x)?;
                    self.pay_bytes(n as usize)?;
                    let o = self.byte_array(vec![b; n as usize], true);
                    self.within_memory()?;
                    return Ok(Mode::Ret(Value::Obj(o)));
                }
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
                let n = self.objs[o].arity();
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
                        let write = op == ArrayOp::Mut;
                        let acc = self.access_in(&p, write, zone);
                        self.note_lent(o, write);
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
                let n = self.objs[o].arity();
                let raw = self.array_view_alloc(o);
                // A store through the view writes the array where it is held (`stamp_write`).
                let (home, zone) = self.resolve_in(q, self.through(Zone::OPEN, acc))?;
                // Native code keeps a static in read-only memory.
                if let Root::Cell(c) = home.root
                    && self.is_static(c)
                    && !self.raw[raw].read_only
                {
                    self.raw[raw].read_only = true;
                }
                let via = home.via;
                self.set_home(o, home);
                let mut place = Place::at(Root::RawSlice(raw, 0, n));
                place.via = via;
                let write = op == ArrayOp::ViewMut;
                let acc = self.access_in(&place, write, zone);
                self.note_lent(o, write);
                Ok(Mode::Ret(Value::Ref(Rc::new(place), acc)))
            }
        }
    }

    /// A borrow below array `o` whole was made, `write` or shared: a shared one may later be
    /// checked against single element writes, so from here on they are recorded one by one
    /// (`Obj::lent`, `stamp_write`).
    pub(super) fn note_lent(&mut self, o: Id, write: bool) {
        if !write && self.objs[o].lent.is_none() {
            self.objs[o].lent = Some(self.objs[o].inner);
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
        let views = self.viewed_at(s);
        self.stamp_write(deeper.as_ref().unwrap_or(p))?;
        let old = self.store_over(s, x, views).expect("present");
        // What the element now holds is read field by field through a borrow (decision 2281).
        self.via.set(via);
        self.held_access(s, Acc::Write)?;
        self.touch(&old)?;
        Ok(old)
    }

    /// `array_empty<T>()`: the array of no element, laid out as `T`s are.
    fn empty_array(&mut self, targs: &[(Ty, Span)], env: &Env<'p>) -> R<Value<'p>> {
        let Some((t, _)) = targs.first() else {
            return ill("`array_empty` takes its element type");
        };
        let t = subst_ty_env(t, env);
        self.array_obj(Vec::new(), (self.ty_layout(&t), Store::of(&t)))
    }

    /// The place `&x` of a constant `x` (`Index::is_static`) borrows: the one cell that holds
    /// it, or the part of a `const`'s a field path names, made at its first use, which no scope
    /// ends and nothing may write (W-Const clause 7; `M::stamp_write` reports a write). As native
    /// code's read-only global, what it holds is no thread's.
    pub(super) fn static_place(&mut self, x: &'p Expr, env: &Env<'p>) -> R<Place<'p>> {
        if let ExprKind::Field(b, f) = &x.kind {
            return Ok(self.static_place(b, env)?.with(PathStep::Field(f)));
        }
        let empty = match &x.kind {
            ExprKind::Call { targs, .. } if x.is_empty_array() => Some(&targs[..]),
            _ => None,
        };
        let key = match (&x.kind, empty) {
            (ExprKind::Const(c, _), _) => Static::Const(c),
            (_, Some([(t, _), ..])) => {
                let t = subst_ty_env(t, env);
                Static::Empty(self.ty_layout(&t), Store::of(&t))
            }
            _ => Static::Written(x.id),
        };
        let c = match self.static_cells.get(&key) {
            Some(&c) => c,
            None => {
                let v = match empty {
                    Some(targs) => self.empty_array(targs, env)?,
                    None => {
                        let Some(v) = self.idx.constant(x) else {
                            return ill("a borrow of a constant without a value");
                        };
                        if !self.idx.is_frozen(&v.ty) {
                            return ill("a borrow of a constant whose type is not frozen");
                        }
                        self.thaw(&v.ty, &v.value)?
                    }
                };
                self.unthreaded(&v);
                let c = self.new_cell(STATIC_CELL, v);
                self.static_cells.insert(key, c);
                c
            }
        };
        Ok(Place::at(Root::Cell(c)))
    }

    /// Makes what frozen value `v` holds no thread's: an `affine` struct's `const` is each use's
    /// own where it is copied, but one static serves every thread, read-only.
    fn unthreaded(&mut self, v: &Value<'p>) {
        if let Value::Obj(o) = *v {
            self.objs[o].thread = None;
            for i in 0..self.objs[o].fields.len() {
                if let Some(f) = self.objs[o].fields[i].clone() {
                    self.unthreaded(&f);
                }
            }
        }
    }

    /// Whether cell `c` holds a static: its name's address, which no other cell's has.
    pub(super) fn is_static(&self, c: Id) -> bool {
        std::ptr::eq(self.cells[c].name, STATIC_CELL)
    }

    /// The raw allocation that is array `o`'s view, made at its first `array_view`: its slots
    /// are the array's elements (`RawAlloc::elems`), its slot layout the element's. One per
    /// array, so every view of it names the same slots, as a `Buf`'s views name its one
    /// allocation; it lives as long as the array, which `raw_live` checks.
    pub(super) fn array_view_alloc(&mut self, o: Id) -> Id {
        if let Some(&a) = self.array_views.get(&o) {
            return a;
        }
        let ObjKind::Array(elem, align, _) = self.objs[o].kind else {
            unreachable!("`array_arg` found an array");
        };
        let a = self.raw.push(RawAlloc::view(
            self.objs[o].region.unwrap_or(HEAP_REGION),
            self.objs[o].arity(),
            elem,
            align.max(1),
            o,
        ));
        self.array_views.insert(o, a);
        a
    }
}
