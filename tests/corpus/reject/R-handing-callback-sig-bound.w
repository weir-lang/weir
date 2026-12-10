// corpus.md §5.V R-handing-callback-sig-bound ❌ R-Spawn: a region-polymorphic callback's own region `q` is not the callee's `q`: its signature names none of the callee's regions, so `find` sees the callback, which reads `a` through `r`, as distinct from `x` in `a`, writes `x` and runs the callback in a forked task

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
// (found by mutation, decision 7289) `ref_regions_in` renames the regions a callback's signature binds (`for<q: region>`) before it walks the signature, and drops them; a callback's free regions stay (A-handing-callback-sig-free). Read as the callee's `q`, the binder would make `eq` name the region `find` writes, and the call's check (`write_puts`) would see them shared. `find` yields after forking, so its write runs beside the task. Unchecked: `data-race`.
//~ ERROR R-Spawn @78
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn find<q: region>[al: Alloc, t: Tasks portable migrates cross](x: Ref[q] Node, eq: for<q: region> fn(Ref[q] Node) -> Int portable) -> Int {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit {
            let ar = arena[al]();
            let z = eq(alloc_ref(ar, Node { v: 0 }));
        });
        t.yield_now();
        x.v = 5;
        0
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        let b = find[al, t](r, for<s: region> |o: Ref[s] Node| -> Int { r.v });
        ()
    };
    r.v
}
