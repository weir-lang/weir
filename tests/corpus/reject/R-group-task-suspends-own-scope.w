// corpus.md §5.R.9 R-group-task-suspends-own-scope ❌ R-Escape, R-Held: a task forked into a scope performs the scope's `linear` op `settle`; it runs under its executor's delimiter, where no frame of the scope's `with` is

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
    linear op settle() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group, h: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    linear settle() cont k { t.join(&self.h); resume k(()) }
    finally { t.join(&self.g); t.close(self.g); t.join(&self.h); t.close(self.h) }
}
// --- case ---
// A forwarded task's S and A edges are judged as a task of its executor would be (R-Held clause 8): held until `Exec`'s `with` ends, it may not depend for them on the scope, whose `with` ends first (R-Escape); a forwarding handler's clauses are `tail` and take no edge (R-Held). Unchecked, `settle` suspends outside its handler's body (`ambient`).
//~ ERROR R-Held @57
//~ ERROR R-Escape @71
//~ ERROR R-Held @71
//~ ERROR R-Escape @75
//~ UNCHECKED violation ambient
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open(), t.open()) {
            s.fork(|| -> Unit { s.settle(); let o = fetch_add(&out, 1, SeqCst); () });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
