// corpus.md §5.F R-spawn-owner-param-shared-backing ❌ R-Spawn, R-Loan: as R-spawn-owner-param-excl-backing with a `shared` portable `Trace`, which satisfies the inferred `a: shared`; and the clause form: each task's allocation through the arena it captures writes the arena's allocator state, a capture
// Decision 660: no R-Bound. Accepted before decision 774, which made the tasks' `alloc_raw[s.alloc]` the write `alloc_ref(s, …)` already was (R-Spawn clause 14). The clause's scope joins by an S edge of `sp` while the clause holds the arena's loan (R-Loan). No monitor fires: nothing else allocates through `s`.
//~ ERROR R-Loan @67
//~ ERROR R-Spawn @67
//~ ERROR R-Spawn @74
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
handler Trace[up: Alloc] for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
effect E { once op go() -> Unit; }
handler V[a: Alloc, sp: Tasks portable migrates cross] for E {
    once go() cont k {
        let s = arena[a]();
        with g = Scope[sp](sp.open()) { g.fork(|| -> Unit { with s { let f = alloc_raw<Int>[s.alloc](64usize); () } }) };
        destroy s;
        resume k(())
    }
}
fn f[a: Alloc, n: Tasks portable migrates cross]() -> Unit {
    let s = arena[a]();
    with g = Scope[n](n.open()) { g.fork(|| -> Unit { with s { let f = alloc_raw<Int>[s.alloc](140000usize); () }; }) };
    ()
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al] {
        with x = Exec[th](slots[al]()) { f[t, x](); with v = V[t, x] { v.go() } };
        1
    }
}
