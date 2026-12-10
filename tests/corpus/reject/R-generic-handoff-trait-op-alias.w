// corpus.md §5.V R-generic-handoff-trait-op-alias ❌ R-Spawn, R-Bound: as A-generic-handoff-trait-op, but the helper's other argument reaches the region its trait op writes as it is handed on: a forked task reads `x.v` while `eq` writes it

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
// The boundary of decision 910 at hand-off: `place` writes the storage behind its `V`, which `main` instantiates at `Ref[a] Node`, and `x` reaches `a` when it is handed on (R-Spawn clause 15). `place` yields after forking, so `eq` runs beside the task on the other worker; `EqRef`'s clause writes its region plainly, so its token may not cross that yield's migration (R-Bound at the call). Unchecked: `data-race`.
//~ ERROR R-Bound @72
//~ ERROR R-Spawn @72
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
handler EqRef<q: region>(anchor: Ref[q] Node) for Eq<Ref[q] Node> shared { tail eq(x: &Ref[q] Node, o: &Ref[q] Node) { (*x).v = 5; true } }
fn place<V: portable, q: region>[e: Eq<V>, t: Tasks portable migrates cross](x: Ref[q] Node, v: V) -> Bool {
    with s = Scope[t](t.open()) { s.fork(|| -> Unit { let z = x.v; }); t.yield_now() on_abort { destroy v }; let b = e.eq(&v, &v); destroy v; b }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) { let b = with h = EqRef(r) { place<Ref[a] Node>[h, t](r, r) }; () };
    r.v
}
