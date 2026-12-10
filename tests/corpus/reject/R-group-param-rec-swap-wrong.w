// corpus.md §5.R.9 R-group-param-rec-swap-wrong ❌ R-Bound, R-Held: a recursive function installs a scope over its executor parameter, forks a task performing a `linear` op on `p`, and recurses with `p` and `q` swapped; `main` installs `q` inside the executor's `with`, and the swapped call needs `t: inside(q)`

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
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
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
            {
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
// The third reading's `k_rec_swap_wrong`. Its own refusal is the R-Bound at the call; the R-Bound at `r` is the swap's missing fixpoint (decision 12860), not a property this case protects. Unchecked, the second level's task suspends through `q` outside its handler's body (`ambient`).
//~ ERROR R-Held @74
//~ ERROR R-Bound @85
//~ UNCHECKED violation ambient
effect Op {
    linear op go() -> Unit;
}
handler H for Op {
    linear go() cont k { resume k(()) }
}
fn g1[c: Op]() -> Unit { c.go() }
fn g2[c: Op]() -> Unit { g1[c]() }
fn r[al: Alloc, t: Tasks portable migrates cross, p: Op, q: Op](d: Int, out: &Atomic[Int]) -> Unit {
    if d == 0 { () } else {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { p.go(); let o = fetch_add(out, 1, SeqCst); () });
            ()
        };
        r[al, t, q, p](d -% 1, out)
    }
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = H {
        with t = Exec(slots[al]()) {
            with q = H {
                r[al, t, p, q](3, &out);
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
