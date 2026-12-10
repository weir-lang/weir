// corpus.md §5.S.2 R-handle-mut-region-mut-before-spawn ❌ W-Type: `m = &mut d.v` is made past a `Ref` before a forked task that reads the node through another copy runs; `*m = 5` runs beside it (WriteHunt finding 2)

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
// No `&mut` is made into storage a `Ref` or `Rc` reaches (decision 82, K2; decision 7713): `&mut d.v` is W-Type. R-Spawn had no region write to see, the write going through an `&mut Int` whose type names no region. Unchecked, data-race reports the write after the scope's yield. Neighbour: A-handle-mut-region-assign-after-nursery.
//~ ERROR W-Type @67
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Node { v: 1 });
    let d = c;
    let m = &mut d.v;
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { let y = c.v; () }); t.yield_now(); *m = 5 }
    };
    0
}
