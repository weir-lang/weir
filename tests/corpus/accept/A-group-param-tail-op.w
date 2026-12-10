// corpus.md §5.R.9 A-group-param-tail-op ✅ R-Held clause 8: a function installs a scope over its executor parameter `t`; its task yields on `t` and performs a `tail` op of its parameter `p`, installed inside `t`'s `with`: a `tail` op takes no edge, so nothing ties `p` to `t`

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
// What the task reads through `p` is held until the scope's `with` ends; only S and A edges are judged as the executor's task's. Value 1 on every path at two workers.
//~ OUTCOME value 1
//~ EVERY value 1
effect Poke {
    tail op poke() -> Unit;
}
handler Pk for Poke {
    tail poke() { () }
}
fn f[t: Tasks portable migrates cross, p: Poke](out: &Atomic[Int]) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { t.yield_now(); p.poke(); let o = fetch_add(out, 1, SeqCst); () });
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with p = Pk {
            f[t, p](&out);
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
