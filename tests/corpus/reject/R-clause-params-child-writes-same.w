// corpus.md §5.L.4 R-clause-params-child-writes-same ❌ R-Spawn: as A-clause-params-child-writes-other, but the clause reads `*a`, which a task it forks writes until its scope's `with` ends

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
// Pins decision 497's boundary for uses beside a task: only the `Frame` node stopped counting as storage. The clause runs in a task of `Exec`, so its read of `*a` runs beside the forked write on the other worker; the capture of `a`, which later code names, is R-Spawn too. Unchecked: `data-race`.
//~ ERROR R-Spawn @67
//~ UNCHECKED violation data-race
effect E { once op f(a: &mut Int, b: &Int) -> Int; }
handler H[t: Tasks portable migrates cross] for E shared cross {
    once f(a: &mut Int, b: &Int) cont k {
        let v = with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { *a = 5; });
            *a
        };
        resume k(v)
    }
}
struct C: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = C { v: 1 };
    let y = 2;
    with t = Exec[th](slots[al]()) {
        let rx = &mut x.v;
        t.spawn(move(rx) || -> Unit { with h = H[t] { let r = h.f(rx, &y); () } });
        ()
    };
    x.v
}
//| use std::task::{Pool, Scope};
//| effect E { fn f(a: &mut Int, b: &Int) -> Int; }
//| handler H: shared cross for E with t: Tasks portable migrates cross {
//|     fn f(a: &mut Int, b: &Int) {
//|         with Scope(open()) {
//|             fork(|| { *a = 5; });
//|             *a
//|         }
//|     }
//| }
//| struct C: forget { v: Int }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let x = C { v: 1 };
//|     let y = 2;
//|     with Pool(slots(), 2, atomic(false)) {
//|         let rx = &mut x.v;
//|         spawn(move(rx) || { with H { let r = f(rx, &y); } })
//|     };
//|     x.v
//| }
