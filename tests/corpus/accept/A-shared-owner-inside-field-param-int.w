// corpus.md §5.K.45 A-shared-owner-inside-field-param-int ✅ R-shared-owner-inside-field-writes's neighbour: the generic handler `H<T>` instantiated at `T = Int`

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
// Decision 2941. The question is asked of the instantiated field type, and `Int` holds no owner, so `H<Int>`'s token stays portable and two forked tasks may read its state beside their parent task (value 2). Ported from `NurseryOn` children (the `Spawn` stack is gone).
//~ OUTCOME value 2
//~ EVERY value 2
effect Mk<Self_> { tail op mk(g: fn(&Self_) -> Int) -> Int; }
handler H<T: destruct>(t: T) for Mk<T> shared {
    tail mk(g: fn(&T) -> Int) { g(&self.t) }
    finally { let t = self.t; destroy t }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            with h = H<Int>(2) {
                with s = Scope[t](t.open()) {
                    s.fork(|| -> Unit { let v = h.mk(|x: &Int| -> Int { *x }); () });
                    s.fork(|| -> Unit { let v = h.mk(|x: &Int| -> Int { *x }); () });
                    ()
                };
                atomic_store(&out, h.mk(|x: &Int| -> Int { *x }), SeqCst)
            }
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
