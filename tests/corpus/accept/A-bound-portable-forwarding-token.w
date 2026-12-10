// corpus.md §5.K.18 A-bound-portable-forwarding-token ✅ R-ShareCap, R-Bound

// `Fwd[e]` is `shared` and writes nothing: its token is non-portable only through `e`, so `f` infers `e: portable`, which the atomic `H` satisfies; the task capturing `w` is forked on a `Scope` over `main`'s executor. Outcome value 2. (executor mutation pass; kills `CapInfo::cause`'s `w.writes` guard → `true` and `Portable` arm deleted, `sig_why`'s `&&` → `||`)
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
//~ OUTCOME value 2
//~ EVERY value 2
effect E { tail op ping() -> Unit; }
handler H(n: Atomic[Int]) for E shared { tail ping() { let o = fetch_add(&self.n, 1, SeqCst); () } }
handler Fwd[e: E] for E shared { tail ping() { e.ping() } }
fn f[e: E, t: Tasks portable migrates cross]() -> Unit {
    with w = Fwd[e] {
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { w.ping() }); w.ping() }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) { with h = H(atomic(0)) { f[h, t]() } };
    2
}
