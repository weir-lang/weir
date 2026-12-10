// corpus.md §5.W.19 R-oncecell-rc-task ❌ R-Spawn: as R-oncecell-rc-par with a task reading the cell `main` set: the task would clone, on a worker's thread, an `Rc` `main`'s thread counts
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
// Unchecked, the migration monitor reports the task's access to `main`'s `Rc`.
//~ ERROR R-Spawn @67
//~ UNCHECKED violation migration
fn main[th: Threads, al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Rc[heap] Int>[al]();
    once_set<Rc[heap] Int>[p](&c, rc[al](4));
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { match once_get<Rc[heap] Int>(&c) { Some(x) => { let y = rc_clone(x); destroy y }, None => () } })
    };
    destroy[f] c;
    0
}
