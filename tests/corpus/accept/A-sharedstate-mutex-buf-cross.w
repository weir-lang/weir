// corpus.md §5.R.4 A-sharedstate-mutex-buf-cross ✅ As A-shared-mutex-cross with `q: Mutex[Buf<Int>[s]]`: a `Buf`'s storage is its own (U3), no handle into a region, so `H` writes its state only through the `Mutex` and its token is portable (decision 1330)

use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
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
// --- case ---
// R-SharedState clause 4 reads an `unsafe portable` struct by its type arguments, as R-ShareCap does (std gap G14, `spikes/stdlib/gaps/mutex_buf_state.weir`): the forked task's `ping` and its parent task's push under the lock, and every path ends with two elements. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 2
//~ EVERY value 2
effect E { tail op ping() -> Unit; tail op get() -> usize; }
effect L { tail op log() -> Unit; }
handler H<s: region>[lk: Lock, al: Alloc[s], f: Free[s]](q: Mutex[Buf<Int>[s]]) for E shared {
    tail ping() { lk.with_lock(&self.q, |b: &mut Buf<Int>[s]| -> Unit { buf_push<Int>[al](b, 1) }) }
    tail get() { lk.with_lock(&self.q, |b: &mut Buf<Int>[s]| -> usize { b.len }) }
    finally { let q = self.q; destroy[f] q }
}
handler Relay[e: E] for L shared { tail log() { e.ping() } }
fn main[lk: Lock, th: Threads, al: Alloc, f: Free]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let v = buf_with_capacity<Int>[al](0usize);
            let m = mutex(v);
            with h = H[lk, al, f](m) {
                with l = Relay[h] {
                    with s = Scope[t](t.open()) { s.fork(|| -> Unit { l.log() }); h.ping() }
                };
                if h.get() == 2usize { atomic_store(&out, 2, SeqCst) } else { () }
            }
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
