// corpus.md §5.V R-spawn-portable-callback-mut-capture ❌ R-Spawn: a `portable` callback that writes through a captured `&mut` races with itself: `serve` calls it in a task it forks and on its own thread
// R-Spawn exempted a captured exclusive borrow that later code never names, which is right for a task (one run beside the code that handed it over) but not for a `portable` callback, which its holder may call on several threads at once (decision 723; found by the mutation fuzzer in S3's gate, WEIR_MUT_SEED=9 mutant 503593 on A-portable-callback-spawn; accepted at d22c4ec2). `serve` runs as the executor's body after it suspended on the executor, so the task runs on the other worker. Data-race monitor.
//~ ERROR R-Spawn @78
//~ UNCHECKED violation data-race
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
pub fn serve[n: Tasks portable migrates cross](route: fn(Int) -> Int within edges {A} portable) -> Int {
    with g = Scope[n](n.open()) {
        g.fork(|| -> Unit {
            let r = route(1);
            event("child")
        });
        let r = route(0);
        ()
    };
    0
}
struct K: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let k = K { v: 1 };
    let m = &mut k.v;
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        let x = serve[t](|x: Int| -> Int {
            *m = x;
            x
        });
        ()
    };
    k.v
}
