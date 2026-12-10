// corpus.md §5.S.1 A-spawn-glue-mutex-payload ✅ R-spawn-glue-mut-field-destroy's neighbour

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
// The glue writes a `Mutex` payload under `with_lock` beside a forked task that reads it under the lock: a synchronised cell is no plain write (R-Spawn clause 21; decision 10270). Value 5. Ported from a `NurseryOn` child (the `Spawn` stack is gone). The parent is a task of `Exec`, so its write runs beside the forked task (an executor's body runs before every task).
//~ OUTCOME value 5
//~ EVERY value 5
struct W: destruct { m: &Mutex[Int] } drop[l: Lock] { l.with_lock(self.m, |p: &mut Int| -> Unit { *p = 5 }) }
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let mx = mutex<Int>(1);
            with n = Scope[t](t.open()) {
                let v = W { m: &mx };
                n.fork(|| -> Unit { let z = l.with_lock(&mx, |p: &mut Int| -> Int { *p }); () });
                destroy v
            };
            atomic_store(&out, l.with_lock(&mx, |p: &mut Int| -> Int { *p }), SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
