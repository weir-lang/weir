// corpus.md §5.K.63 A-for-every-pass-aborts-with-exit ✅ R-With: every iteration of a counted `for` throws past `H`'s `with`, whose exit runs for that abort at the throw
// The abort stops at `H`'s `with` (`Flow::unwinding`, decision 727), and a bounded loop whose every pass leaves ends on its head with what the passes recorded leaving, the stopped paths among them, so `H`'s `finally` is checked on the throw's path (the control-conformance oracle's `Finally` edge; a loop that dropped them would leave that run unconformed). Trace `fin, caught`; value 2.
//~ OUTCOME value 2
//~ TRACE fin, caught
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
effect E { tail op e() -> Unit; }
handler H for E { tail e() { () } finally { event("fin") } }
fn main() -> Int {
    with c = Catch {
        with h = H { for i in 0..3 { h.e(); c.throw("x") } }
    };
    2
}
