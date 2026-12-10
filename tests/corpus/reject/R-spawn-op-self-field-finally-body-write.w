// corpus.md §5.L.11 R-spawn-op-self-field-finally-body-write ❌ R-Loan, R-Spawn
// `H`'s `finally` forks a task that reads `*q`, `q = self.r`, which borrows `n.v`, into a scope over the executor `H` is given, and resumes the parked body inside the scope's block, before the task is joined; the body writes `n.v` after its perform. The executor's body suspended on the executor first, so `H` runs on one worker and the task on the other. The write ends `e`'s loan of `n.v` (R-Loan) and is R-Spawn beside the task, a live cross-thread child, as the `NurseryOn` child's was (R-Spawn clause 21, decisions 617, 13231). Data-race monitor.
//~ ERROR R-Loan @83
//~ ERROR R-Spawn @85
//~ UNCHECKED violation data-race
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
struct S: forget { v: Int }
effect E { once op wait() -> Unit; }
handler H[t: Tasks portable migrates cross](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let q = self.r;
        with g = Scope[t](t.open()) {
            g.fork(|| -> Unit { let x = *q; if x == 5 { event("saw5") } else { event("saw0") } });
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with e = H[t](slots[al](), &n.v) {
            e.wait();
            n.v = 5
        }
    };
    n.v
}
//| use std::task::{Pool, Scope, Tasks};
//|
//| effect E {
//|     once fn wait();
//| }
//|
//| handler H(s: Slots<Unit, once>, r: &Int): shared strict cross for E with Tasks portable migrates cross {
//|     once fn wait() cont k {
//|         slot_push_ready(self.s, k)
//|     }
//|     finally {
//|         let q = self.r;
//|         with Scope(open()) {
//|             fork(|| { let x = *q; });
//|             if slot_next(self.s) {
//|                 let k = slot_take(self.s);
//|                 resume k(());
//|                 slot_done(self.s)
//|             }
//|         }
//|         slot_drop(self.s)
//|     }
//| }
//|
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let n = 0;
//|     with Pool(slots(), 2, atomic(false)) {
//|         with H(slots(), &n) {
//|             wait();
//|             n = 5;
//|         }
//|     };
//|     n
//| }
