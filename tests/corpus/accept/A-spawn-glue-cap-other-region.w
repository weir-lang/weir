// corpus.md §5.S.1 A-spawn-glue-cap-other-region ✅ R-spawn-glue-cap-clause-write's neighbour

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
// The clause the glue's capability runs writes region `b`, and the forked task reads region `a`: the destruction writes nothing the task reaches (decision 10270). Value 6. Ported from a `NurseryOn` child (the `Spawn` stack is gone): the parent is a task owning both arenas.
//~ OUTCOME value 6
//~ EVERY value 6
struct Node: forget copy { v: Int }
effect Set { tail op set(v: Int) -> Unit; }
handler Cell<r: region>(mut h: Ref[r] Node) for Set { tail set(v: Int) { self.h.v = v } }
struct W: destruct { k: Int } drop[c: Set] { c.set(5) }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let a = arena[al]();
            let b = arena[al]();
            let r = alloc_ref(a, Node { v: 1 });
            let s = alloc_ref(b, Node { v: 1 });
            with c = Cell(s) {
                with n = Scope[t](t.open()) {
                    let v = W { k: 1 };
                    n.fork(|| -> Unit { let z = r.v; () });
                    destroy v
                }
            };
            atomic_store(&out, r.v +% s.v, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
