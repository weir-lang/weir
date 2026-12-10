// corpus.md §5.W.19 A-oncecell-task-sets ✅ R-Spawn: a task sets a `OnceCell` through `&` while its parent, a task beside it, may read it; `once_set` writes the slot only behind the state word, so neither side's access is a plain write the other races with

use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set, OnceCell::get as once_get};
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
// The parent is a task, so its `get` before the join runs beside the forked task and sees None or 5; after the join, 5. Outcomes: 5 (None first) and 10 (set first). Ported from A-oncecell-elsewhere-child-sets (`NurseryOn` is gone).
//~ OUTCOMES value 5 | value 10
fn main[th: Threads, al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Int>[al]();
    let early = atomic(0);
    let late = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit { once_set<Int>[p](&c, 5) });
                match once_get<Int>(&c) { Some(x) => atomic_store(&early, *x, SeqCst), None => () }
            };
            match once_get<Int>(&c) { Some(x) => atomic_store(&late, *x, SeqCst), None => atomic_store(&late, 100, SeqCst) }
        });
        ()
    };
    destroy[f] c;
    atomic_load(&late, SeqCst) +% atomic_load(&early, SeqCst)
}
