// corpus.md §5.V R-held-owner-param-handle-write ❌ R-Spawn: a task handed to the caller's executor holds a copy of `y: Ref[a] Node`, `a` an arena received by borrow, and `go` writes the node beside it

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
// A region whose owner the code received by borrow is held by what the borrow points to (decision 13230): the task depends on `*a`, so `go`'s bound is inferred `inside(a)` and the caller holds the task over its arena, while `go`'s own write of `a`'s storage meets the task's copy of `y`; `main`'s call holds the task from the call on, beside the callee's writes of `a` (R-Spawn clause 13), and is refused too. Unchecked: `data-race`.
//~ ERROR R-Spawn @67
//~ ERROR R-Spawn @72
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn go[t: Tasks portable migrates cross](a: &Arena, y: Ref[a] Node) -> Unit {
    t.spawn(|| -> Unit { let k = y.v; });
    t.yield_now();
    y.v = 2
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) { go[t](&a, r) };
    r.v
}
