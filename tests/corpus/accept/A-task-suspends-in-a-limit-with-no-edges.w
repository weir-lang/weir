// corpus.md §5.K.207 A-task-suspends-in-a-limit-with-no-edges ✅ R-Residual: a `within` block whose limit admits no edge hands an executor a task that parks: a task's edges are its executor's, only its names and ground the block's
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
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
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
limit na = names any ground {heap, block, halt, thread, diverge, foreign} edges {};
fn main[th: Threads, al: Alloc]() -> Int { with ex = Pool[th](slots[al]()) { within na { ex.spawn(|| -> Unit { let w = ex.waker(); ex.wake(w); ex.park(w) }) } }; 1 }
