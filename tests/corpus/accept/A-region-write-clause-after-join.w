// corpus.md §5.D.1 A-region-write-clause-after-join ✅ R-Spawn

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
// Neighbour of R-region-write-clause: the writing perform runs after the scope has joined the task (decision 309). Ported from A-region-write-clause-after-nursery (the `Spawn` stack is gone): the parent is a task owning the arena, the reader a task of its scope; `H` is installed after the join, since an exclusive instance held across a join may not migrate (decision 12713).
//~ OUTCOME value 5
//~ EVERY value 5
struct Node: forget copy { v: Int }
effect E { tail op get() -> Int; }
handler H<q: region>(mut n: Ref[q] Node) for E { tail get() { self.n.v = 5; 0 } }
handler R<q: region>(n: Ref[q] Node) for E { tail get() { self.n.v } }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let a = arena[al]();
            let r = alloc_ref(a, Node { v: 1 });
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit { let x = r.v; () });
                ()
            };
            with h = H(r) { let k = h.get(); () };
            atomic_store(&out, r.v, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
