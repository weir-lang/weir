// corpus.md §5.D.1 R-region-write-pool-race ❌ R-Spawn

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
// A task and the scope's body both `gen_set` one pool node through copies of `g`. A `Gen[r]` handle is copy, so no one local stands for the node: a write to region `p`'s storage counts against every local reaching `p` (its owner, every handle), on both sides of the fork (decision 233).
//~ ERROR R-Spawn @69
//~ ERROR R-Spawn @71
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn main[th: Threads, al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { let o = gen_set[pn](g, Node { v: 2 }); () });
            t.yield_now();
            let o = gen_set[pn](g, Node { v: 3 });
            ()
        }
    };
    let r = gen_get[pn](g).v;
    destroy p;
    r
}
