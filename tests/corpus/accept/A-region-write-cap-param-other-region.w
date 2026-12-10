// corpus.md §5.D.1 A-region-write-cap-param-other-region ✅ R-Spawn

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
// Neighbour of R-region-write-cap-param: the instance handed to `f` writes another arena than the one `x` reaches (decision 309). `f` runs in a task owning both arenas and forks into its caller's scope, so the forked task runs beside the write. Ported from a `NurseryOn` child (the `Spawn` stack is gone). `x` borrows the caller's handle, which `f`'s inferred bound names `inside(x)`: a task handed to the caller's executor may not hold a copy of a handle into a region parameter (R-Held clause 10, decision 13230; this is decision 13232's written form).
//~ OUTCOME value 5
//~ EVERY value 5
struct Node: forget copy { v: Int }
effect E { tail op get() -> Int; }
handler H<q: region>(mut n: Ref[q] Node) for E { tail get() { self.n.v = 5; 0 } }
handler R<q: region>(n: Ref[q] Node) for E { tail get() { self.n.v } }
fn f<q: region>[e: E, s: Fork portable cross](x: &Ref[q] Node) -> Int {
    s.fork(|| -> Unit { let y = (*x).v; () });
    e.get()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let a = arena[al]();
            let r = alloc_ref(a, Node { v: 1 });
            let b = arena[al]();
            let s2 = alloc_ref(b, Node { v: 1 });
            with h = H(r) { with s = Scope[t](t.open()) { let z = f[h, s](&s2); () } };
            atomic_store(&out, r.v, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
