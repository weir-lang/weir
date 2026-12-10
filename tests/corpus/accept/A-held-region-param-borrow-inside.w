// corpus.md §5.V A-held-region-param-borrow-inside ✅ R-Held: a helper hands its caller's executor a task capturing `y: &Ref[q] Node`, a borrow of the caller's handle, which its bound names `inside(y)`, while it writes the node of `z` in another region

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
// R-held-region-param-handle-escape's written form (decision 13232): a task may not hold a copy of a handle into a region parameter where its executor's `with` is the caller's, but it may hold a borrow of the caller's handle, which `go`'s inferred bound `inside(y)` names (R-Held clause 10), so `main` holds the task over `r` until the `with` ends. The task reads 1 on every path.
//~ OUTCOME value 3
//~ EVERY value 3
struct Node: forget copy { v: Int }
fn go<q: region, p: region>[t: Tasks portable migrates cross](y: &Ref[q] Node, z: Ref[p] Node) -> Unit {
    t.spawn(|| -> Unit { let k = (*y).v; if k == 1 { event("saw1") } else { event("saw2") } });
    t.yield_now();
    z.v = 2
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = alloc_ref(b, Node { v: 1 });
    with t = Exec[th](slots[al]()) { go[t](&r, r2) };
    r.v +% r2.v
}
