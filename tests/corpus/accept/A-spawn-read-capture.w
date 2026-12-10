// corpus.md §5.L.7 A-spawn-read-capture ✅ Tasks on other threads may read what they capture by reference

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
// `x` is a struct, so each task captures it by reference (R-Held clause 4). Ported from `NurseryOn` children (the `Spawn` stack is gone).
//~ OUTCOME value 3
//~ EVERY value 3
struct X: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = X { v: 3 };
    with t = Exec[th](slots[al]()) {
        with n = Scope[t](t.open()) {
            n.fork(|| -> Unit { let y = x.v; event("a") });
            n.fork(|| -> Unit { let z = x.v; event("b") })
        }
    };
    x.v
}
//| use std::task::{Pool, Scope};
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let x = 3;
//|     with Pool(slots(), 2, atomic(false)) {
//|         with Scope(open()) {
//|             fork(|| { let y = x; event("a") });
//|             fork(|| { let z = x; event("b") })
//|         }
//|     };
//|     x
//| }
