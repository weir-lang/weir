// corpus.md §5.K.22 R-spawn-cross-child-stores-borrow-into-mutex ❌ W-ClosureBorrow
// As A-spawn-cross-capture-mutex-shared-borrow, but the task stores `&b`, a borrow of `main`'s local, into the captured mutex: code handed on stores no borrow (W-ClosureBorrow clause 5), so the rejection is not R-Spawn's (decision 3795).
//~ ERROR W-ClosureBorrow @33
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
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
        slot_drop(self.s)
    }
}
// --- case ---
fn put[l: Lock](m: &Mutex[&Int], x: &Int) -> Unit { l.with_lock(m, |c: &mut &Int| -> Unit { *c = x }) }
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let a = 1; let b = 2;
    let m = mutex(&a);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { put[l](&m, &b) })
    };
    l.with_lock(&m, |c: &mut &Int| -> Int { **c })
}
