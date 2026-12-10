// corpus.md §5.K.182 A-held-inside-captures ✅ R-Held: A-held-inside-callback-cap with `inside(c, captures)`: the task also reads `b`, a local of `main` the literal captures, which outlives every `with` of `run`
// Decision 1820 (the G15 probe's shape, `std::sim::world`): `captures` names every node bound outside the literal.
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
fn run[rx: Reactor, al: Alloc](body: fn[ex: Exec any cross inside(c, captures), c: Clk any portable]() -> Unit) -> Unit {
    with c = Ticker { with ex = Seq[rx](slots[al]()) { body[ex, c]() } }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    let b = B { v: 7 };
    run[rx, al](fn[ex: Exec any cross inside(c, captures), c: Clk any portable] || -> Unit {
        ex.spawn(|| -> Unit { let v = b.v; c.tick() })
    });
    b.v
}
//| fn run(body: fn() with Exec any cross inside(Clk, captures), Clk any portable) with Alloc { … }
