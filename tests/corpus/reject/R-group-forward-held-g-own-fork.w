// corpus.md §5.R.9 R-group-forward-held-g-own-fork ❌ R-Held, R-Envelope: R-group-forward-held-g with a task that forks into its own scope after a yield: the scope's `with` may have ended when the task performs `s.fork`

// --- shared setup ---
struct S: forget { v: Int }
effect Fl {
    fallible op fail() -> Unit;
}
handler F for Fl {
    fallible fail() { abort(7) }
}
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
effect Hand {
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
}
handler Mid[t: Tasks portable migrates cross](g: Group) for Hand shared cross {
    tail spawn_in(g: &Group, f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
handler Scope[t: Tasks portable migrates cross, m: Hand portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { m.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// Hunt 74 of the review's second hunt. Unchecked, the inner `s.fork` runs after `Scope`'s `with` ended (`ambient`).
//~ ERROR R-Envelope @65
//~ ERROR R-Held @65
//~ ERROR R-Held @86
//~ UNCHECKED violation ambient
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    let x = S { v: 1 };
    let a = 0;
    with t = Exec[th](slots[al]()) {
        let y = S { v: 2 };
        with mid = Mid[t](t.open()) {
        with s = Scope[t, mid](t.open()) {
            s.fork(|| -> Unit { t.yield_now(); s.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () }); () });
            ()
        };
        ()
        };
        ()
    };
    fetch_add(&out, a, SeqCst) +% atomic_load(&out, SeqCst)
}
