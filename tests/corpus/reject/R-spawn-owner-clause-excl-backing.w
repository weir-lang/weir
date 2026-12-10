// corpus.md §5.F R-spawn-owner-clause-excl-backing ❌ R-Bound, R-Spawn, R-Loan: a clause forks a task capturing an arena over its Δ_inst `a`, so `a` must be portable, and the exclusive `Trace` supplied for it is not
// In a clause each Δ_inst capability has its own instance node, which an owner it backs depends on (decision 660): R-Spawn in the clause is blamed on `a`'s bound, and the `with` supplying `Trace` fails it. Migration monitor. The task's `alloc_raw[s.alloc]` writes the arena's allocator state, a capture, which is R-Spawn whatever the backing (decision 774). The scope's join in the clause takes an S edge of `sp` while the clause holds the arena's loan (R-Loan).
//~ ERROR R-Spawn @68
//~ ERROR R-Loan @68
//~ ERROR R-Bound @76
//~ UNCHECKED violation migration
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
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
effect E { once op go() -> Unit; }
handler V[a: Alloc, sp: Tasks portable migrates cross](tag: Int) for E {
    once go() cont k {
        let s = arena[a]();
        with g = Scope[sp](sp.open()) { g.fork(|| -> Unit { with s { let f = alloc_raw<Int>[s.alloc](140000usize); () } }) };
        destroy s;
        resume k(())
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        with x = Exec[th](slots[al]()) {
            with v = V[t, x](0) { v.go() }
        };
        1
    }
}
