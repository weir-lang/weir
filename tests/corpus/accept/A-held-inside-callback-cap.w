// corpus.md §5.K.182 A-held-inside-callback-cap ✅ R-Held: `run` installs `Ticker` outside `Seq` and calls `body`, whose bound says `ex` is inside `c`; a task the literal spawns through `ex` ticks `c`
// Decision 1820 (systems.md §17.4): in a closure literal, the bound of its capability parameter names another one's instance.
//~ OUTCOME value 7
//~ TRACE tick
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Seq[rx: Reactor](s: Slots[Unit, once]) for Exec shared cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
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
effect Clk { tail op tick() -> Unit; }
handler Ticker for Clk shared { tail tick() { event("tick") } }
struct B: forget { v: Int }
fn run[rx: Reactor, al: Alloc](body: fn[ex: Exec any cross inside(c), c: Clk any portable]() -> Unit) -> Unit {
    with c = Ticker { with ex = Seq[rx](slots[al]()) { body[ex, c]() } }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    let b = B { v: 7 };
    run[rx, al](fn[ex: Exec any cross inside(c), c: Clk any portable] || -> Unit {
        ex.spawn(|| -> Unit { c.tick() })
    });
    b.v
}
