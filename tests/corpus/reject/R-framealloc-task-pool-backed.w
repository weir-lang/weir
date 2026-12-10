// corpus.md §5.X.5 R-framealloc-task-pool-backed ❌ R-FrameAlloc: a `cross` executor's table over a pool's `alloc`, whose token is not portable, refused although its one task never suspends
// The task port of A-framealloc-spawn-pool-backed, whose nursery child took its frame from `Nursery[p.alloc]`, a pool over an arena (decision 1781). A `Slots` table allocates its tasks' frames through its backing in clauses that may run on any thread, and a pool's `alloc` writes its state plainly, so the table is refused at `slots[p.alloc]()` (R-FrameAlloc, R-ShareCap): two workers may spawn at once. With one spawner, as here, every path is clean: a verdict change of the `Spawn` stack's deletion (decision 13114, found by the review of round r13000's PortAccA, probe f02b).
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
//~ ERROR R-FrameAlloc @64
fn main[th: Threads, al: Alloc]() -> Int {
    let ar = arena[al]();
    with ar {
        let p = pool[ar.alloc]();
        with p { with t = Exec[th](slots[p.alloc]()) { t.spawn(|| -> Unit { () }) } };
        destroy p
    };
    0
}
