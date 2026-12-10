// corpus.md §5.D.1 R-region-write-delta-inst ❌ R-Spawn, R-Migrate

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
// `G`'s clause performs on its Δ_inst capability `h`, whose clause writes the node: an instance's footprint includes its Δ_inst's (R-Spawn clause 13, decision 309). The body holds `g`, given the exclusive `h`, across its `t.yield_now()`, where the migrating executor may move it: R-Migrate there too.
//~ ERROR R-Migrate @76
//~ ERROR R-Spawn @77
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect E { tail op get() -> Int; }
handler H<q: region>(mut n: Ref[q] Node) for E { tail get() { self.n.v = 5; 0 } }
effect F { tail op go() -> Int; }
handler G[e: E] for F { tail go() { e.get() } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with h = H(r) {
            with g = G[h] {
                with s = Scope[t](t.open()) {
                    s.fork(|| -> Unit { let x = r.v; () });
                    t.yield_now();
                    let k = g.go();
                ()
                }
            }
        }
    };
    r.v
}
