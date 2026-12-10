// corpus.md §5.K.182 R-held-inside-names ❌ W-Name, W-Type, R-UnusedCap: an `inside` naming no capability or borrow parameter, `inside(captures)` on a function's parameter and `inside` on a handler's
//~ ERROR R-UnusedCap @52
//~ ERROR R-UnusedCap @53
//~ ERROR R-UnusedCap @54
//~ ERROR W-Name @52
//~ ERROR W-Name @54
//~ ERROR W-Type @53
//~ ERROR W-Type @55
// Decision 1820: `inside(x, …)` names another capability parameter or a borrow parameter of the same signature; `captures` only in a callback type.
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
effect Clk { tail op tick() -> Unit; }
handler Ticker for Clk shared { tail tick() { event("tick") } }
struct B: forget { v: Int }
fn f[ex: Exec inside(z)](n: Int) -> Unit { () }
fn g[ex: Exec inside(captures)]() -> Unit { () }
fn h[ex: Exec inside(n)](n: Int) -> Unit { () }
handler K[c: Clk inside(c)] for Clk { tail tick() { c.tick() } }
fn main() -> Int { 0 }
