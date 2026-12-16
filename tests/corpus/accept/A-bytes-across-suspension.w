// corpus.md §5.Z.1 A-bytes-across-suspension ✅ R-Bytes

// A `Array[4] u8` local is written before `ex.readable(1)` suspends the body and read after it resumes. `Pool` parks the continuation in its `Slots` table and resumes it from `finally`, so the buffer must survive the suspension in the step frame. Every path reads 7 back.

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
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
// --- case ---
//~ OUTCOME value 0
//~ EVERY value 0
//~ TRACE ok
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        let w = byte_put(array_view_mut(&mut b), 1, 7u8);
        ex.readable(1);
        if w { match byte_get(array_view(&b), 1) { Some(v) => { if v == 7u8 { event("ok") } else { event("bad") } }, None => event("bad") } } else { event("bad") }
    };
    0
}
