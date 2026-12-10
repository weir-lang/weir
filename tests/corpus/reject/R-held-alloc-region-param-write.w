// corpus.md §5.V R-held-alloc-region-param-write ❌ R-Spawn: the brief's region-parameter form with an `Alloc[q]` serving `q`: the helper may hand over a task holding `Ref[q] Node`, and the caller's write to the node beside it meets the arena behind `a.alloc`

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
// Decision 13242 (ReviewRegion2's f4): R-held-region-param-handle-write is refused at the hand-over, since its `go` holds nothing for `q`; here `al: Alloc[q]` holds it, and the caller holds the task beside `a`. Unchecked: `data-race`.
//~ ERROR R-Spawn @72
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
struct C: forget { n: Int }
fn hand<q: region>[t: Tasks portable migrates cross, al: Alloc[q]](y: Ref[q] Node) -> Unit {
    let z = new[al] C { n: 0 }; forget z;
    t.spawn(|| -> Unit { let k = y.v; })
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with a { hand[t, a.alloc](r) }; t.yield_now(); r.v = 2
    };
    destroy[fr] a;
    0
}
