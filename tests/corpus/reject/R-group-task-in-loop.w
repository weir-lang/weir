// corpus.md §5.R.9 R-group-task-in-loop ❌ W-Move: `task_in(g, f)` at the head of a loop that runs twice makes the task twice, of an argument its perform site checked as a task that runs once, with its moved `&mut`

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
    tail spawn_in(g: &Group, f: fn() -> Unit) {
        let c = 0;
        loop { slot_push_ready(self.s, task_in(g, f)); if c == 1 { break } else { () }; c = c +% 1 }
    }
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
// Stream HeldPar's loop check (decision 12800, `loop_head_owned`) for `task_in`: the back edge has spent `f`, which the entry owns. Unchecked, the second task calls the closure after its moved capture was spent (`object-liveness`).
//~ ERROR W-Move @19
//~ UNCHECKED violation object-liveness
fn main[th: Threads, al: Alloc]() -> Int {
    let a = 0;
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            let ra = &mut a;
            s.fork(move(ra) || -> Unit { *ra = *ra +% 1 });
            ()
        };
        ()
    };
    a
}
