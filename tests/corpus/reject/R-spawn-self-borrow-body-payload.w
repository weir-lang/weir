// corpus.md §5.L.7 R-spawn-self-borrow-body-payload ❌ R-Loan, R-Migrate
// As R-spawn-self-borrow-late-payload with `e = Bp(&b.v, &c.v)` inside the `with` body: the `finally` runs at the `with`'s exit, where what the field borrows reaches the non-portable `b`. What the clauses and `finally` hold of the fields' storage across a migration (`self_held`) is judged over every point where the body may enter the instance and every exit, not only at the `with` site (decision 332; R-Migrate at the `with` since decision 334). Unchecked, the task's read of `*self.r` meets `e` written while `q` borrows it first (frozen-referent monitor, R-Loan's), before the migration R-spawn-self-borrow-finally shows.
//~ ERROR R-Loan @81
//~ ERROR R-Migrate @81
//~ UNCHECKED violation frozen-referent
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
struct B: forget affine { v: Int }
struct C: forget { v: Int }
enum E: forget copy { Bp(&Int, &Int), I(Int) }
effect X { tail op x() -> Unit; }
handler G[t: Tasks portable migrates cross](r: &E) for X shared {
    tail x() { () }
    finally {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { match *self.r { Bp(x, y) => { let v = *x; () }, I(n) => () } });
            ()
        };
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Unit {
    let b = B { v: 1 };
    let e = I(0);
    let c = C { v: 2 };
    let q = &e;
    with t = Exec[th](slots[al]()) { with g = G[t](q) { e = Bp(&b.v, &c.v); () } }
}
