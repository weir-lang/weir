// corpus.md §5.V R-held-region-param-handle-outlives ❌ R-Escape: a helper hands the caller's executor a task holding a copy of a handle into its region parameter, and the caller releases the arena while the task may still read it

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
// The lifetime half of decision 13230: `hand` cannot say that `q` outlives the executor's `with` (no `inside` names a region), so at the base the task's record held nothing for `q` and `main` destroyed the arena under it. Refused at the hand-over in `hand`. Unchecked: `region-liveness`.
//~ ERROR R-Escape @64
//~ UNCHECKED violation region-liveness
struct Node: forget copy { v: Int }
fn hand<q: region>[t: Tasks portable migrates cross](y: Ref[q] Node) -> Unit {
    t.spawn(|| -> Unit { t.yield_now(); let k = y.v; })
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    with t = Exec[th](slots[al]()) {
        let a = arena[al]();
        let r = alloc_ref(a, Node { v: 1 });
        hand[t](r);
        destroy[fr] a
    };
    0
}
