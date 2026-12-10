// corpus.md §5.D.1 R-region-write-shared-handler ❌ R-Spawn, R-Migrate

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
// A `shared` handler whose state holds a handle into a region is not portable (R-SharedState): its clauses may write the region's storage through a copy of the handle or a callee (`poke`), which no syntax at a clause shows, and every copy reaches the same node (R-Spawn clause 12, decision 233). The body holds `e` across its `t.yield_now()`, where the migrating executor may move it: R-Migrate there too.
//~ ERROR R-Migrate @74
//~ ERROR R-Spawn @74
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn poke<q: region>(r: Ref[q] Node) -> Unit { r.v = 5 }
effect E { tail op bump() -> Unit; }
handler H<r: region>(n: Ref[r] Node) for E shared {
    tail bump() { poke(self.n) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let n = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with e = H(n) {
            with s = Scope[t](t.open()) { s.fork(|| -> Unit { e.bump() }); t.yield_now(); e.bump() }
        }
    };
    n.v
}
