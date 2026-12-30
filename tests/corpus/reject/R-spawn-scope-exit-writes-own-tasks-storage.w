// corpus.md §5.S.1 R-spawn-scope-exit-writes-own-tasks-storage ❌ R-Spawn: a scope's `finally` writes the node that a task forked into it reads on another thread, before it joins it
// A `with`'s exit runs beside the tasks its body handed over: they end with it (R-Spawn clause 28).
//~ ERROR R-Spawn @71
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
// --- case ---
struct Node: forget copy { v: Int }
handler Sc<r: region>[t: Tasks portable migrates cross](g: Group, y: Ref[r] Node) for Fork shared cross {
    tail fork(g: fn() -> Unit) { t.spawn_in(&self.g, g) }
    finally {
        let y = self.y;
        y.v = 9;
        t.join(&self.g);
        t.close(self.g)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with s = Sc[t](t.open(), y) {
            s.fork(|| -> Unit { let n = y.v; () });
            t.yield_now()
        }
    };
    y.v
}
