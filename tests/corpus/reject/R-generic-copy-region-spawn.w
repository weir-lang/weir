// corpus.md §5.V R-generic-copy-region-spawn ❌ R-TypeBound, R-Spawn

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
// A write to region storage counts as a write of every local whose type reaches the region (`ref_regions`, R-Spawn clause 12), and an abstract `T` reaches none. Before decision 254 R-TypeBound admitted `T = Ref[a] Node` for `T: copy`, so `par`'s task read the node through `x` while `par` wrote it through `y`. Since decision 309 the call is R-Spawn too: `par` writes its region `q` and sees `x: T` as distinct from it, but the argument for `x` reaches `a`, where `q` is instantiated (R-Spawn clause 15). `par` yields after forking, so its write runs beside the task on the other worker. Unchecked: `data-race`.
//~ ERROR R-Spawn @75
//~ ERROR R-TypeBound @75
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn par<T: copy portable, q: region>[t: Tasks portable migrates cross](x: T, y: Ref[q] Node, f: fn(T) -> Int portable) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { let k = f(x); () });
        t.yield_now();
        y.v = 3
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        par<Ref[a] Node>[t](r, r, |p: Ref[a] Node| -> Int { p.v })
    };
    r.v
}
