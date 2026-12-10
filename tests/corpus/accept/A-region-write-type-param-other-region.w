// corpus.md §5.D.1 A-region-write-type-param-other-region ✅ R-region-write-closure-type-param's neighbour: the task reads a handle into another region, so the storage behind `T` (region `a` here) and `x`'s region `b` are distinct, as `f` assumes (decision 330)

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
// `f` forks into its caller's scope, a task's, so the forked reader runs beside the rest of `f`. Ported from a `NurseryOn` child (the `Spawn` stack is gone). `x` borrows the caller's handle, which `f`'s inferred bound names `inside(x)`: a task handed to the caller's executor may not hold a copy of a handle into a region parameter (R-Held clause 10, decision 13230; this is decision 13232's written form).
//~ OUTCOME value 7
//~ EVERY value 7
struct Node: forget copy { v: Int }
fn f<T, q: region>[s: Fork portable cross](g: fn(T) -> Unit, t: T, x: &Ref[q] Node) -> Unit {
    s.fork(|| -> Unit { let y = (*x).v; () });
    g(t)
}
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with ex = Exec[th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let a = arena[al]();
            let b = arena[al]();
            let r = alloc_ref(a, Node { v: 1 });
            let s = alloc_ref(b, Node { v: 2 });
            with sc = Scope[ex](ex.open()) { f<Ref[a] Node>[sc](|z: Ref[a] Node| -> Unit { z.v = 5; () }, r, &s) };
            atomic_store(&out, r.v +% s.v, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
