// corpus.md §5.K.14 A-spawn-closure-own-local ✅ A task that writes only its own local writes no capture (R-Spawn)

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
// --- case ---
// (kills `src/check/expr.rs:924:23: replace && with || in Checker<'p>::write_access`) Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 3
//~ TRACE child
//~ EVERY value 3
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 3;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let t = x; t = t +% 1; event("child"); () })
    };
    x
}
//| use std::task::{Pool, Scope};
//| fn main() -> Int with Panic, Alloc, Reactor, Sys, Threads {
//|     let x = 3;
//|     with Pool(slots(), 2, atomic(false)) {
//|         with Scope(open()) {
//|             fork(|| { let t = x; t += 1; event("child") })
//|         }
//|     };
//|     x
//| }
