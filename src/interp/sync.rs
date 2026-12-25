//! `Atomic[T]` cells with memory orderings and `Mutex[T]` under the root `Lock` (systems.md §4,
//! §5): their values and the happens-before edges their operations make.

use std::sync::Arc as Rc;

use super::weak::{HISTORY, Store};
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

    /// A new cell holding `v`, an `elem`.
    pub(super) fn new_atomic(&mut self, v: Value<'p>, elem: &Ty) -> R<Value<'p>> {
        let elem = match elem {
            Ty::Fixed(it) => Some(AtomicElem::Fixed(*it)),
            _ => None,
        };
        let v = Self::to_atomic_val(v, elem)?;
        let me = self.hb.epoch();
        Ok(Value::Atomic(self.atomics.push(AtomicCell::new(v, me))))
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

    /// Whether the path may still take a weak-memory choice (`Rare::Weak`): else every load
    /// reads and every store goes last, as in the sequentially consistent interleavings, and
    /// what strands know of a cell's stores no longer matters for the rest of the path.
    fn weak(&self) -> bool {
        self.left.per_path[Rare::Weak as usize] > 0
    }

    /// Whether a weak-memory deviation now spends the path's last unit: after it every load
    /// reads a cell's latest store and every store goes last, so only the latest store of each
    /// cell is read again and what a strand knows of the others no longer matters. Then an
    /// answer is told apart from another only by what the latest stores hold and carry, and
    /// one that leaves them alike is no deviation worth a path.
    fn last_weak(&self) -> bool {
        self.left.per_path[Rare::Weak as usize] == 1
    }

    /// The stores cell `a` keeps: `weak::HISTORY` while a load may read an older one, once the
    /// data-race monitor records (before, the one strand running knows the latest), else the
    /// latest alone.
    fn keep(&self) -> usize {
        if self.weak() && self.hb.recording() {
            HISTORY
        } else {
            1
        }
    }

    /// One of `n` options past the default, 0, as a weak-memory choice `what`: its first `true`
    /// spends the path's `Rare::Weak` budget, each later one of the chain moves one option
    /// further for free (`Choice::Older`, `chained`), so the choice deviates once. No choice
    /// point is offered once the budget is spent.
    fn weak_pick(&mut self, what: Choice, n: usize) -> usize {
        if n == 0 || !self.can_choose(what) || !self.choose(what) {
            return 0;
        }
        let mut k = 1;
        while k < n {
            self.chained.push(self.made.len());
            if !self.choose(Choice::Older) {
                break;
            }
            k += 1;
        }
        k
    }

    /// The store of cell `a` a load reads: the latest, unless a `stale-read` choice takes one
    /// of the older stores its strand does not know to be overwritten (no older than the latest
    /// it knows, nor than the cell's `SeqCst` store for a `SeqCst` load: `AtomicCell::floor`).
    /// Spending the last unit, it offers only the stores whose value or clock the strand could
    /// tell from the latest's and from each later one offered (`AtomicCell::told_apart`).
    /// The strand knows the store it read from then on. That is no recorded write: a store, an
    /// RMW or a `SeqCst` fence writes the cell, and another strand's load reads only what its
    /// clock knows, which is not the epoch the reading strand is at (core.md §4 *Weak memory*).
    fn weak_load(&mut self, a: Id, sc: bool) -> usize {
        let hb = &self.hb;
        let cell = &self.atomics[a];
        let last = cell.len() - 1;
        if !self.weak() {
            return last;
        }
        let floor = cell.floor(|s, t| hb.knows(s, t), sc);
        let i = if self.last_weak() {
            let (older, n) = cell.told_apart(floor, |x, y| hb.acquires_alike(x, y));
            match self.weak_pick(Choice::StaleRead, n) {
                0 => last,
                k => older[k - 1],
            }
        } else {
            last - self.weak_pick(Choice::StaleRead, last - floor)
        };
        if i < last {
            self.note_back(last - i);
        }
        let me = self.hb.epoch();
        self.atomics.raw_mut(a).see(i, me);
        i
    }

    /// Stores `val` into cell `a` with ordering `ord`, last in its modification order unless a
    /// `store-order` choice puts it before later stores its strand does not know (never a
    /// `SeqCst` store, which goes last in the cell's and the `SeqCst` order). Spending the last
    /// unit, every such place leaves the latest store the latest, so it offers one, and none
    /// when the latest holds `val` and carries this store's clock (`AtomicCell::latest_alike`).
    /// The store carries the strand's clock when it releases, else what its last release fence
    /// knew.
    fn weak_store(&mut self, a: Id, val: AtomicVal, ord: AtomicOrd) {
        let sc = ord == AtomicOrd::SeqCst;
        let keep = self.keep();
        if keep == 1 {
            let hb = &mut self.hb;
            self.atomics[a].store_only(val, false, sc, |l| hb.atomic_write(ord, l));
            return;
        }
        let me = self.hb.epoch();
        let hb = &self.hb;
        let cell = &self.atomics[a];
        let len = cell.len();
        let mut places = match sc {
            true => Vec::new(),
            false => cell.earlier_places(cell.floor(|s, t| hb.knows(s, t), false)),
        };
        let mut sync = Clock::new();
        self.hb.atomic_write(ord, &mut sync);
        if self.last_weak() {
            match self.atomics.peek(a).latest_alike(val, &sync) {
                true => places.clear(),
                false => places.truncate(1),
            }
        }
        let at = match self.weak_pick(Choice::StoreOrder, places.len()) {
            0 => len,
            k => places[k - 1],
        };
        if at < len {
            self.note_back(len - at);
        }
        self.atomics[a].store(at, Store::new(val, sync, me, false), sc, keep);
    }

    /// The store of cell `a` an RMW with ordering `ord` reads, which it goes right after
    /// (C++20 [atomics.order] p10), and the stores the cell keeps (`keep`, fixed before the
    /// choice spends the budget): the latest, unless a `store-order` choice puts it before later
    /// stores its strand does not know, right after an older store whose value `admits` (a
    /// `compare_exchange` that succeeds reading it). Never between an RMW and the store it
    /// read (`AtomicCell::earlier_places`), and never for a `SeqCst` RMW, which reads and
    /// becomes the cell's `SeqCst` store. Spending the last unit, of places whose stores read
    /// alike only the latest is offered (`AtomicCell::reads_apart`): either leaves the latest
    /// store the latest.
    fn rmw_place(
        &mut self,
        a: Id,
        ord: AtomicOrd,
        admits: impl Fn(AtomicVal) -> bool,
    ) -> (usize, usize) {
        let keep = self.keep();
        let hb = &self.hb;
        let cell = &self.atomics[a];
        let len = cell.len();
        if keep == 1 || ord == AtomicOrd::SeqCst {
            return (len - 1, keep);
        }
        let mut places = cell.earlier_places(cell.floor(|s, t| hb.knows(s, t), false));
        places.retain(|&p| admits(cell.get(p - 1).val));
        if self.last_weak() {
            cell.reads_apart(&mut places, |x, y| hb.acquires_alike(x, y));
        }
        match self.weak_pick(Choice::StoreOrder, places.len()) {
            0 => (len - 1, keep),
            k => {
                self.note_back(len - places[k - 1]);
                (places[k - 1] - 1, keep)
            }
        }
    }

    /// An RMW's store of `val` into cell `a` right after store `r`, which it read and whose
    /// clock it carries on (its release sequence), with the strand's clock when `ord` releases,
    /// else what its last release fence knew; the cell keeps `keep` (`rmw_place`).
    fn rmw_store(&mut self, a: Id, (r, keep): (usize, usize), val: AtomicVal, ord: AtomicOrd) {
        let sc = ord == AtomicOrd::SeqCst;
        if keep == 1 {
            let hb = &mut self.hb;
            self.atomics[a].store_only(val, true, sc, |l| hb.atomic_write(ord, l));
            return;
        }
        let me = self.hb.epoch();
        let mut sync = self.atomics.peek(a).get(r).sync.clone();
        self.hb.atomic_write(ord, &mut sync);
        let st = Store::new(val, sync, me, true);
        self.atomics[a].store(r + 1, st, sc, keep);
    }

    /// An atomic read with ordering `ord` of cell `a`'s store `i`, whose access its caller
    /// recorded: an acquiring one acquires the clock the store carries, another's is heard by
    /// the strand's next acquire fence (`Hb::fence`).
    fn read_store(&mut self, a: Id, i: usize, ord: AtomicOrd) {
        let sync = &self.atomics.peek(a).get(i).sync;
        if ord.acquires() {
            self.hb.acquire(sync);
        } else {
            self.hb.read_unacquired(sync);
        }
    }

    /// `Atomic[T]` built-ins with memory orderings (systems.md §4.2, §4.5): each cell keeps its
    /// latest stores (`weak::AtomicCell`). A load reads one its strand may still read
    /// (`weak_load`); an RMW reads the store it goes right after (`rmw_place`), and a failed
    /// `compare_exchange` the latest. `Acquire`/`AcqRel`/`SeqCst` loads and RMWs
    /// acquire what the store they read carries; `Release`/`AcqRel`/`SeqCst` stores and RMWs
    /// carry the strand's clock; `Relaxed` does neither, but a read that does not acquire is
    /// heard by the strand's next acquire fence, and a write that does not release carries what
    /// its last release fence knew (`Hb::fence`).
    pub(super) fn atomic_op(
        &mut self,
        op: AtomicOp,
        targs: &'p [(Ty, Span)],
        mut vals: Vec<Value<'p>>,
        env: &Env<'_>,
    ) -> R<Mode<'p>> {
        let v = match op {
            AtomicOp::New => {
                let elem = targs.first().map(|(t, _)| subst_ty_env(t, env));
                let v = vals.pop().expect("v");
                let elem = elem.as_deref().unwrap_or(&Ty::Error);
                return Ok(Mode::Ret(self.new_atomic(v, elem)?));
            }
            // The cell is owned, so no other thread reaches it: no ordering, no scheduling point,
            // and its owner knows every store.
            AtomicOp::IntoInner => {
                let Some(Value::Atomic(a)) = vals.pop() else {
                    return ill("`atomic_into_inner` takes an owned `Atomic`");
                };
                return Ok(Mode::Ret(Self::from_atomic_val(
                    self.atomics[a].latest().val,
                )));
            }
            AtomicOp::Load => {
                let ord = self.ord_of(vals.pop().expect("ord"))?;
                if matches!(ord, AtomicOrd::Release | AtomicOrd::AcqRel) {
                    return ill(format!("`atomic_load` does not admit ordering `{ord}`"));
                }
                let a = self.atomic_of(vals.pop().expect("a"))?;
                let i = self.weak_load(a, ord == AtomicOrd::SeqCst);
                let val = self.atomics.peek(a).get(i).val;
                self.read_store(a, i, ord);
                Self::from_atomic_val(val)
            }
            AtomicOp::Store => {
                let ord = self.ord_of(vals.pop().expect("ord"))?;
                if matches!(ord, AtomicOrd::Acquire | AtomicOrd::AcqRel) {
                    return ill(format!("`atomic_store` does not admit ordering `{ord}`"));
                }
                let raw = vals.pop().expect("v");
                let a = self.atomic_of(vals.pop().expect("a"))?;
                let av = Self::to_atomic_val(raw, Some(self.atomics[a].latest().val.elem()))?;
                self.weak_store(a, av, ord);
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
                let at = self.rmw_place(a, ord, |_| true);
                let cur = self.atomics[a].get(at.0).val;
                let rhs = Self::to_atomic_val(raw, Some(cur.elem()))?;
                self.read_store(a, at.0, ord);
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
                self.rmw_store(a, at, next, ord);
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
                let elem = self.atomics[a].latest().val.elem();
                let old = Self::to_atomic_val(raw_old, Some(elem))?;
                let new = Self::to_atomic_val(raw_new, Some(elem))?;
                // A successful exchange may read an older store holding `old` (`rmw_place`);
                // else it reads the latest, as a failed one does.
                let at = self.rmw_place(a, succ, |v| v == old);
                let cur = self.atomics[a].get(at.0).val;
                let cur_val = Self::from_atomic_val(cur);
                let t = elem.ty();
                if cur == old {
                    self.read_store(a, at.0, succ);
                    self.rmw_store(a, at, new, succ);
                    self.result_val([t.clone(), t], Ok(cur_val))
                } else {
                    // A failed exchange reads the latest store: the strand knows it from then
                    // on, while a load may still read an older one.
                    let last = at.0;
                    self.read_store(a, last, fail);
                    if self.weak() {
                        let me = self.hb.epoch();
                        self.atomics[a].see(last, me);
                    }
                    self.result_val([t.clone(), t], Err(cur_val))
                }
            }
        };
        let m = self.pause_point(v, self.cur_expr, After::Atomic(op))?;
        self.yield_point(m)
    }

    /// `fence(ord)` and `compiler_fence(ord)`. A fence is no scheduling point: what it does is
    /// its strand's own (`Hb::fence`), but for a `SeqCst` fence's place in the `SeqCst` order,
    /// which the next atomic operation's scheduling point bounds: between its acquiring and its
    /// releasing half, its strand learns and publishes every cell's `SeqCst` store
    /// (`AtomicCell::sc_fence`), a write of each cell. `compiler_fence` makes no edge: it orders
    /// the compiler within the thread, and Weir has no signal handlers for it to order against.
    pub(super) fn fence_op(&mut self, b: Builtin, mut vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        let ord = self.ord_of(vals.pop().expect("ord"))?;
        if ord == AtomicOrd::Relaxed {
            return ill(format!("`{b}` does not admit ordering `Relaxed`"));
        }
        match b {
            Builtin::Fence if ord == AtomicOrd::SeqCst && self.weak() => {
                self.hb.fence(AtomicOrd::Acquire);
                let me = self.hb.epoch();
                for a in 0..self.atomics.len() {
                    let hb = &self.hb;
                    self.atomics[a].sc_fence(me, |s, t| hb.knows(s, t));
                }
                self.hb.fence(AtomicOrd::Release);
            }
            Builtin::Fence => self.hb.fence(ord),
            _ => {}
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
