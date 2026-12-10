// corpus.md §5.V R-held-clause-region-param-handle ❌ R-Escape: a handler's `tail` clause hands its executor a task holding a copy of a handle into the handler's region parameter, and the code beside it writes the node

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
// Decision 13230 (the first review's p5): the clause cannot hold `q` until the executor's `with` ends, nor install a scope; the diagnostic names the handler's `finally` with a scope over the executor. Unchecked: `data-race`.
//~ ERROR R-Escape @64
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect E { tail op put() -> Unit; }
handler HC<q: region>[t: Tasks portable migrates cross](n: Ref[q] Node) for E { tail put() { let p = self.n; t.spawn(|| -> Unit { let k = p.v; }) } }
fn go<q: region>[t: Tasks portable migrates cross](y: Ref[q] Node) -> Unit {
    with e = HC[t](y) { e.put(); t.yield_now(); y.v = 2 }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) { go[t](r) };
    r.v
}
