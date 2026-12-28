// corpus.md §5.K.34 R-closure-repoint-race ❌ R-Loan, W-ClosureBorrow: as R-closure-repoint-instance, the shared borrow read by a task while the instance writes
//~ ERROR R-Loan @65
//~ ERROR W-ClosureBorrow @66
// The instance's borrow is one of `b` too, ended where `q` is taken, so its use beside the task is the report, as where no closure is.
//~ UNCHECKED violation frozen-referent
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
effect E { tail op go() -> Unit; }
struct S: forget { m: &mut Int, s: &Int }
fn ap(f: fn() -> Unit) -> Unit { f() }
handler H(mut b: S) for E { tail go() { *self.b.m = 5; } }
fn main[th: Threads, al: Alloc]() -> Int { let a = 1; let b = 2; let r = &mut a;
    let f = || -> Unit { with h = H(S { m: &mut *r, s: &b }) { let q = &b; with t = Exec[th](slots[al]()) { with s = Scope[t](t.open()) { s.fork(|| -> Unit { let u = *q; () }); h.go() }; () } } };
    r = &mut b; ap(f); b }
