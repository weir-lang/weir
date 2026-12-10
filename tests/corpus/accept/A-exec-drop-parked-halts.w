// corpus.md §5.K.33 A-exec-drop-parked-halts ✅ A `finally` that drops its table while a task is still parked there halts
// (kills `src/interp/slots.rs:54:9: replace SlotTable<'_>::parked -> Option<(usize, Id)> with None`) The spawned task parks on a waker nobody wakes and the workers stop; with no `slot_take_parked` loop the table still holds that continuation at `slot_drop`, which halts.
//~ OUTCOME halt "`slot_drop` of a table holding continuations"
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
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
fn main[th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let w = ex.waker();
            let o = fetch_add(&hits, 1, SeqCst);
            ex.park(w);
            let p = fetch_add(&hits, 10, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&hits, SeqCst)
}
