// corpus.md §5.W.17 A-override-cells-in-tasks ✅ R-Override: a function counts in an `Atomic` and under a `Mutex` of the type it runs at, through a shared borrow, in two tasks at once

// What no code sees in a `Self`, a synchronised cell, is no storage a caller takes for its own: it writes none plainly (R-Spawn clause 14) and no fact names it. `Same__run` says it may wait for a lock. Value 6.
// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            par[th] i in 0..2 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            };
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
// --- case ---
//~ OUTCOME value 6
struct V: forget { n: Atomic[Int], m: Mutex[Int] }
handler Same__V for Same<V> shared { tail same(__self: &V, o: &V) { true } }
fn Same__run<Self_>[Same: Same<Self_> row {diverge}, l: Lock](x: &Self_) -> Unit { let k = mutex(1); l.with_lock(&k, |p: &mut Int| -> Unit { *p = 2 }) }
fn Same__V__run[Same: Same<V> row {diverge}, l: Lock](x: &V) -> Unit { let _ = fetch_add(&x.n, 1, SeqCst); l.with_lock(&x.m, |p: &mut Int| -> Unit { *p = *p +% 1 }) }
canon Same<V> = Same__V { Same__run = Same__V__run };
fn main[th: Threads, al: Alloc, l: Lock portable]() -> Int {
    let v = V { n: atomic(0), m: mutex(0) };
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { with h = canon Same<V> { Same__run<V>[h, l](&v) } });
            s.fork(|| -> Unit { with h = canon Same<V> { Same__run<V>[h, l](&v) } });
            with h = canon Same<V> { Same__run<V>[h, l](&v) }
        }
    };
    atomic_load(&v.n, SeqCst) +% l.with_lock(&v.m, |p: &mut Int| -> Int { *p })
}
