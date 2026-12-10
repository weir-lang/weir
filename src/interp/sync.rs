//! `Atomic[T]` cells with memory orderings and `Mutex[T]` under the root `Lock` (systems.md §4,
//! §5): their values and the happens-before edges their operations make.

use std::sync::Arc as Rc;

use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    fn atomic_of(&mut self, v: Value<'p>) -> R<Id> {
        self.follow(v, "an `Atomic`", |_, v| match *v {
            Value::Atomic(a) => Some(a),
            _ => None,
        })
    }

    fn mutex_of(&mut self, v: Value<'p>) -> R<Id> {
        self.follow(v, "a `Mutex`", |m, v| match *v {
            Value::Mutex(id) if !m.mutexes[id].destroyed => Some(id),
            _ => None,
        })
    }

    fn ord_of(&self, v: Value<'p>) -> R<AtomicOrd> {
        let Value::Obj(o) = v else {
            return ill("an atomic ordering operand is not an `Ordering`");
        };
        let ObjKind::Variant(_, v) = self.objs[o].kind else {
            return ill("an atomic ordering operand is not an `Ordering`");
        };
        match self.prep.ordering(v) {
            Some(o) => Ok(o),
            None => ill(format!("`{}` is not an `Ordering`", v.name)),
        }
    }

    /// `v` as a value of an `Atomic` cell holding `elem` (any, for a new cell of a type that is
    /// not fixed-width): an unsuffixed operand takes a fixed-width cell's type.
    fn to_atomic_val(v: Value<'p>, elem: Option<AtomicElem>) -> R<AtomicVal> {
        match (v, elem) {
            (Value::Int(n), Some(AtomicElem::Fixed(it))) => {
                Ok(AtomicVal::Fixed(it, it.wrap(n as i128)))
            }
            (Value::Int(n), None | Some(AtomicElem::Int)) => Ok(AtomicVal::Int(n)),
            (Value::Fixed(it, n), None | Some(AtomicElem::Fixed(_))) => Ok(AtomicVal::Fixed(it, n)),
            (Value::Bool(b), None | Some(AtomicElem::Bool)) => Ok(AtomicVal::Bool(b)),
            (
                Value::Ptr {
                    alloc, index, tag, ..
                },
                None | Some(AtomicElem::Ptr),
            ) => Ok(AtomicVal::Ptr(alloc, index, tag)),
            _ => ill("an `Atomic` operand does not match the cell's element type"),
        }
    }

    fn from_atomic_val(av: AtomicVal) -> Value<'p> {
        match av {
            AtomicVal::Int(n) => Value::Int(n),
            AtomicVal::Fixed(it, n) => Value::Fixed(it, n),
            AtomicVal::Bool(b) => Value::Bool(b),
            // An `Atomic` cell is shared storage every holder may write through: a pointer
            // loaded from one leads past a handle, and is based on no `noalias` parameter.
            AtomicVal::Ptr(alloc, index, tag) => Value::Ptr {
                alloc,
                index,
                tag,
                past: true,
                via: super::alias::UNKNOWN,
            },
        }
    }

    /// `Atomic[T]` built-ins with memory orderings (systems.md §4.2, §4.5):
    /// `Acquire`/`AcqRel`/`SeqCst` loads and RMWs acquire from the cell's clock;
    /// `Release`/`AcqRel`/`SeqCst` stores and RMWs release into it; `Relaxed` does neither, but
    /// a read that does not acquire is heard by the strand's next acquire fence, and a write that
    /// does not release releases what its last release fence did (`Hb::fence`).
    pub(super) fn atomic_op(
        &mut self,
        op: AtomicOp,
        targs: &'p [(Ty, Span)],
        mut vals: Vec<Value<'p>>,
        env: &Env<'_>,
    ) -> R<Mode<'p>> {
        let v = match op {
            AtomicOp::New => {
                let elem = (targs.first()).and_then(|(t, _)| match *subst_ty_env(t, env) {
                    Ty::Fixed(it) => Some(AtomicElem::Fixed(it)),
                    _ => None,
                });
                let raw = vals.pop().expect("v");
                let av = Self::to_atomic_val(raw, elem)?;
                let a = self.atomics.push((av, Vec::new()));
                return Ok(Mode::Ret(Value::Atomic(a)));
            }
            // The cell is owned, so no other thread reaches it: no ordering, no scheduling point.
            AtomicOp::IntoInner => {
                let Some(Value::Atomic(a)) = vals.pop() else {
                    return ill("`atomic_into_inner` takes an owned `Atomic`");
                };
                return Ok(Mode::Ret(Self::from_atomic_val(self.atomics[a].0)));
            }
            AtomicOp::Load => {
                let ord = self.ord_of(vals.pop().expect("ord"))?;
                if matches!(ord, AtomicOrd::Release | AtomicOrd::AcqRel) {
                    return ill(format!("`atomic_load` does not admit ordering `{ord}`"));
                }
                let a = self.atomic_of(vals.pop().expect("a"))?;
                if ord.acquires() {
                    let l = self.atomics[a].1.clone();
                    self.hb.acquire(&l);
                } else {
                    self.hb.read_unacquired(&self.atomics[a].1);
                }
                Self::from_atomic_val(self.atomics[a].0)
            }
            AtomicOp::Store => {
                let ord = self.ord_of(vals.pop().expect("ord"))?;
                if matches!(ord, AtomicOrd::Acquire | AtomicOrd::AcqRel) {
                    return ill(format!("`atomic_store` does not admit ordering `{ord}`"));
                }
                let raw = vals.pop().expect("v");
                let a = self.atomic_of(vals.pop().expect("a"))?;
                let av = Self::to_atomic_val(raw, Some(self.atomics[a].0.elem()))?;
                let mut l = std::mem::take(&mut self.atomics[a].1);
                if ord.releases() {
                    self.hb.release(&mut l);
                } else {
                    self.hb.write_unreleased(&mut l);
                }
                self.atomics[a] = (av, l);
                Value::Unit
            }
            AtomicOp::Swap
            | AtomicOp::FetchAdd
            | AtomicOp::FetchSub
            | AtomicOp::FetchAnd
            | AtomicOp::FetchOr
            | AtomicOp::FetchXor
            | AtomicOp::FetchMax
            | AtomicOp::FetchMin => {
                let ord = self.ord_of(vals.pop().expect("ord"))?;
                let raw = vals.pop().expect("v");
                let a = self.atomic_of(vals.pop().expect("a"))?;
                let cur = self.atomics[a].0;
                let rhs = Self::to_atomic_val(raw, Some(cur.elem()))?;
                let mut l = std::mem::take(&mut self.atomics[a].1);
                if ord.acquires() {
                    self.hb.acquire(&l);
                } else {
                    self.hb.read_unacquired(&l);
                }
                let next = match (op, cur, rhs) {
                    (AtomicOp::Swap, _, v) => v,
                    (AtomicOp::FetchAdd, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c.wrapping_add(d))
                    }
                    (AtomicOp::FetchSub, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c.wrapping_sub(d))
                    }
                    (AtomicOp::FetchAdd, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, it.wrap(c + d))
                    }
                    (AtomicOp::FetchSub, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, it.wrap(c - d))
                    }
                    (AtomicOp::FetchAnd, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c & d)
                    }
                    (AtomicOp::FetchOr, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c | d)
                    }
                    (AtomicOp::FetchXor, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c ^ d)
                    }
                    (AtomicOp::FetchAnd, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, it.wrap(c & d))
                    }
                    (AtomicOp::FetchOr, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, it.wrap(c | d))
                    }
                    (AtomicOp::FetchXor, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, it.wrap(c ^ d))
                    }
                    (AtomicOp::FetchAnd, AtomicVal::Bool(c), AtomicVal::Bool(d)) => {
                        AtomicVal::Bool(c & d)
                    }
                    (AtomicOp::FetchOr, AtomicVal::Bool(c), AtomicVal::Bool(d)) => {
                        AtomicVal::Bool(c | d)
                    }
                    (AtomicOp::FetchXor, AtomicVal::Bool(c), AtomicVal::Bool(d)) => {
                        AtomicVal::Bool(c ^ d)
                    }
                    // A fixed-width value is held in its type's range, so comparing the held
                    // values compares as the type's signedness says.
                    (AtomicOp::FetchMax, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c.max(d))
                    }
                    (AtomicOp::FetchMin, AtomicVal::Int(c), AtomicVal::Int(d)) => {
                        AtomicVal::Int(c.min(d))
                    }
                    (AtomicOp::FetchMax, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, c.max(d))
                    }
                    (AtomicOp::FetchMin, AtomicVal::Fixed(it, c), AtomicVal::Fixed(_, d)) => {
                        AtomicVal::Fixed(it, c.min(d))
                    }
                    _ => return ill(format!("`{}` requires an integer atomic cell", op.name())),
                };
                if ord.releases() {
                    self.hb.release(&mut l);
                } else {
                    self.hb.write_unreleased(&mut l);
                }
                self.atomics[a] = (next, l);
                Self::from_atomic_val(cur)
            }
            // Never failing spuriously is one behaviour `compare_exchange_weak` allows.
            AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak => {
                let fail = self.ord_of(vals.pop().expect("fail"))?;
                let succ = self.ord_of(vals.pop().expect("succ"))?;
                if !fail.valid_fail_for(succ) {
                    return ill(format!(
                        "invalid `{}` orderings `{succ}` / `{fail}`",
                        op.name()
                    ));
                }
                let raw_new = vals.pop().expect("new");
                let raw_old = vals.pop().expect("old");
                let a = self.atomic_of(vals.pop().expect("a"))?;
                let cur = self.atomics[a].0;
                let old = Self::to_atomic_val(raw_old, Some(cur.elem()))?;
                let new = Self::to_atomic_val(raw_new, Some(cur.elem()))?;
                let mut l = std::mem::take(&mut self.atomics[a].1);
                let cur_val = Self::from_atomic_val(cur);
                if cur == old {
                    if succ.acquires() {
                        self.hb.acquire(&l);
                    } else {
                        self.hb.read_unacquired(&l);
                    }
                    if succ.releases() {
                        self.hb.release(&mut l);
                    } else {
                        self.hb.write_unreleased(&mut l);
                    }
                    self.atomics[a] = (new, l);
                    let t = cur.elem().ty();
                    self.result_val([t.clone(), t], Ok(cur_val))
                } else {
                    if fail.acquires() {
                        self.hb.acquire(&l);
                    } else {
                        self.hb.read_unacquired(&l);
                    }
                    self.atomics[a].1 = l;
                    let t = cur.elem().ty();
                    self.result_val([t.clone(), t], Err(cur_val))
                }
            }
        };
        let m = self.pause_point(v, self.cur_expr, After::Atomic(op))?;
        self.yield_point(m)
    }

    /// `fence(ord)` and `compiler_fence(ord)`. A fence is no scheduling point: what it does is
    /// its strand's own (`Hb::fence`), so it commutes with every other strand's step.
    /// `compiler_fence` makes no edge: it orders the compiler within the thread, and Weir has
    /// no signal handlers for it to order against.
    pub(super) fn fence_op(&mut self, b: Builtin, mut vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        let ord = self.ord_of(vals.pop().expect("ord"))?;
        if ord == AtomicOrd::Relaxed {
            return ill(format!("`{b}` does not admit ordering `Relaxed`"));
        }
        if b == Builtin::Fence {
            self.hb.fence(ord);
        }
        Ok(Mode::Ret(Value::Unit))
    }

    /// Root `Lock.with_lock(&m, f)`: acquires mutex `m` (blocking on contention or same-thread
    /// re-entry, which ends `inconclusive deadlock` when no other simulated thread can run),
    /// runs `f(&mut inner)` under `K::LockRelease` so normal return, unwind and structured exit
    /// all release the lock and advance its happens-before clock (systems.md §5.3).
    pub(super) fn lock_op(
        &mut self,
        op: &'p str,
        mut args: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        if op != "with_lock" {
            return ill(format!("`Lock` has no op `{op}`"));
        }
        if args.len() != 2 {
            return ill(format!(
                "`with_lock` takes 2 arguments, given {}",
                args.len()
            ));
        }
        let Some(Value::Closure(f)) = args.pop() else {
            return ill("`with_lock` expects a closure as its second argument");
        };
        let m_val = args.pop().expect("m");
        let m = self.mutex_of(m_val)?;
        if self.mutexes[m].holder.is_some() {
            return self.block_on(SimState::MutexWait(m), env);
        }
        self.hb.acquire(self.mutexes[m].lock(self.thread));
        self.k.push(K::LockRelease {
            mutex: m,
            site: self.point,
        });
        let cell = self.mutexes[m].cell;
        let arg = Value::Ref(
            Rc::new(Place::at(Root::Cell(cell))),
            Access::unstamped(true),
        );
        // A closure written where the lock is taken runs as that code (the check runs its body
        // there).
        let inline = self.point.is_some_and(|p| p.id.item == f.body.id.item);
        let mode = self.call_closure(&f, Ids::NONE, Vals::one(arg), inline)?;
        self.yield_point(mode)
    }

    /// Releases mutex `m`, which the running simulated thread must hold: a thread lock is
    /// never held across a suspension, so the frames holding it never move to another thread
    /// (R-LockEnvelope, `lock-thread`; the native lock word names the strand that took it).
    pub(super) fn release_mutex(&mut self, m: Id) -> R<()> {
        if let Some(t) = self.mutexes[m].holder
            && t != self.thread
        {
            return viol(
                Monitor::LockThread,
                format!(
                    "a mutex locked on thread {t} is released on thread {}",
                    self.thread
                ),
            );
        }
        self.hb.release(self.mutexes[m].unlock());
        Ok(())
    }
}
