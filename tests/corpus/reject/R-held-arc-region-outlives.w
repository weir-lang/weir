// corpus.md §5.V R-held-arc-region-outlives ❌ R-Bound: a helper hands its caller's executor a task that moves in an `Arc[_] C`, holding it through the `Free` that serves `_` (`inside(f)`), and the caller supplies an arena's `Free` for an arena it releases inside the executor's `with`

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
// The `Arc` form of R-held-box-region-outlives (decision 13241): an `Arc`'s count keeps its value, not the region its cell lies in. The `Free` capability serving `_` holds the region, so `hand`'s inferred bound is `inside(f)`, and a capability's instance must depend on nothing `main` bound inside the executor's `with` (R-Bound's lifetime row). Unchecked: `region-liveness`.
//~ ERROR R-Bound @70
//~ UNCHECKED violation region-liveness
struct Node: forget copy { v: Int }
struct C: forget { n: Int }
fn hand[t: Tasks portable migrates cross, f: Free](b: Arc[_] C) -> Unit {
    t.spawn(move(b on_abort { destroy[f] b }) || -> Unit { let k = b.n; destroy[f] b })
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    with t = Exec[th](slots[al]()) {
        let a = arena[al]();
        with a { let b = arc[a.alloc](C { n: 1 }); hand[t, a.free](b) };
        destroy[fr] a
    };
    0
}
