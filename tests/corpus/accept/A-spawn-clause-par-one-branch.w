// corpus.md §5.L A-spawn-clause-par-one-branch ✅ a `cross` executor's `spawn` clause makes its `held` argument a task in a `par` over one branch (value 1)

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
    tail spawn(f: fn() -> Unit) { par[th] i in 0..1 { slot_push_ready(self.s, task(f)) } }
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
// Decision 6412's neighbour: the `spawn` clause runs its argument once beside the code that started it, which its perform site assumed (R-Held clause 1: a `par` the facts hold to one branch may take it; R-Spawn clause 19). Ported from a user `Spawn` handler's clause (the `Spawn` stack is gone).
//~ OUTCOME value 1
//~ EVERY value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let b = 0;
    let p = &mut b;
    with m = Exec[th](slots[al]()) {
        m.spawn(move(p) || -> Unit { *p = *p +% 1 })
    };
    b
}
