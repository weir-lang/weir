// corpus.md §5.D.1 R-region-write-alloc-race ❌ R-Spawn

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
// Allocating is a write of the region's allocator: two tasks forked into one scope may not both `gen_new` into one pool, nor `alloc_ref` into one arena (decision 233).
//~ ERROR R-Spawn @69
//~ ERROR R-Spawn @70
//~ ERROR R-Spawn @78
//~ ERROR R-Spawn @79
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn pooled[t: Tasks portable migrates cross, al: Alloc]() -> Unit {
    let p = pool[al]();
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { let g = gen_new(p, Node { v: 1 }); () });
        s.fork(|| -> Unit { let h = gen_new(p, Node { v: 2 }); () });
        ()
    };
    destroy p
}
fn arenaed[t: Tasks portable migrates cross, al: Alloc]() -> Unit {
    let a = arena[al]();
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { let r = alloc_ref(a, Node { v: 1 }); () });
        s.fork(|| -> Unit { let q = alloc_ref(a, Node { v: 2 }); () });
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) { pooled[t, al](); arenaed[t, al]() }
}
