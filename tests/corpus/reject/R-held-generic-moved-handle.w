// corpus.md §5.V R-held-generic-moved-handle ❌ R-Escape: a generic helper hands its caller's executor a task that moves in an `x: T`, and the caller instantiates `T` at `Ref[a] Node` and writes the node beside the task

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
// Decision 13240 (found by review of RegionTask, round r13000, decision 13440): a value of a type parameter not bounded `copy` may hold a handle into a region the helper cannot name, so a task holding one may not outlive the helper's view of it (R-Held clause 10); the written form forks into a scope in `hand` (`x12` of the review). Unchecked: `data-race`.
//~ ERROR R-Escape @64
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn hand<T: forget portable owned>[t: Tasks portable migrates cross](x: T, f: fn(T) -> Unit portable) -> Unit {
    t.spawn(move(x on_abort { forget x }) || -> Unit { f(x) });
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        hand<Ref[a] Node>[t](r, |z: Ref[a] Node| -> Unit { let k = z.v; });
        t.yield_now();
        r.v = 2
    };
    r.v
}
