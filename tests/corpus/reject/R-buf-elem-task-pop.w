// corpus.md §5.W.4 R-buf-elem-task-pop ❌ R-Escape, R-Spawn: a forked task holds an element borrow across the parent's `buf_pop`
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref_checked as buf_ref_checked};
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
// The task captured `x`, which the pop retires while the task may still run (R-ShapeStable clause 5): it may run after the pop, so holding it to the scope's end is R-Escape. Run unchecked, the scope's body pops before the task runs (`Exec` runs its body first), and the task reads the moved-out slot.
//~ ERROR R-Spawn @71
//~ ERROR R-Escape @73
//~ UNCHECKED violation raw
struct P: forget { n: Int }
fn main[th: Threads, a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[a](1usize);
    buf_push<P>[a](&mut v, P { n: 10 });
    with t = Exec[th](slots[a]()) {
        with ns = Scope[t](t.open()) {
            let x = buf_ref_checked<P>[p](&v, 0usize);
            ns.fork(|| -> Unit { if x.n == 10 { event("ten") } else { event("other") } });
            let o = buf_pop<P>(&mut v);
            ()
        }
    };
    destroy[f] v;
    0
}
