// corpus.md §5.V R-handing-callback-sig-unnamed ❌ R-Spawn, R-Migrate: A-handing-callback-sig-trait-op's neighbour: the callback's closure writes a region its signature does not name, beside a handle into that region for a parameter of the callee's own region, so the callee sees them as distinct and reads the region in a forked task while calling the callback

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
// Decision 3830: only a region both parameters' types name, a callback's signature included, is shared in the callee's sight. `find`'s `eq` names `&Int`, and its `x` names `q`, which `main` instantiates at `a`, the region the closure writes through `e`: `find` reads `x.v` in a forked task while `eq` writes it, after a yield. `find` holds `eq` across that yield on a migrating executor, and `eq` now holds what its closure captures, the non-portable `e`: R-Migrate at the call (decision 13070). Unchecked: `data-race`.
//~ ERROR R-Migrate @73
//~ ERROR R-Spawn @73
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect Wr<S> { tail op wr(x: &S) -> Bool; }
handler WrRef<q: region>(anchor: Ref[q] Node) for Wr<Ref[q] Node> shared { tail wr(x: &Ref[q] Node) { (*x).v = 5; true } }
fn find<K: portable, q: region>[t: Tasks portable migrates cross](k: &K, x: Ref[q] Node, eq: fn(&K, &K) -> Bool portable) -> Bool {
    with s = Scope[t](t.open()) { s.fork(|| -> Unit { let z = x.v; }); t.yield_now(); eq(k, k) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let k = 3;
    with t = Exec[th](slots[al]()) { let b = with e = WrRef(r) { find<Int>[t](&k, r, |p: &Int, o: &Int| -> Bool { e.wr(&r) }) }; () };
    r.v
}
