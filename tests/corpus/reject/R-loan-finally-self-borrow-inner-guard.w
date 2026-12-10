// corpus.md §5.O.4 R-loan-finally-self-borrow-inner-guard ❌ R-Loan

// In `finally[c]`, `p = &self.n` is held by the outer guard, which reads `*p` after the inner guard ran; the inner guard's `c.bump()` enters the own instance while the hold lasts. `check₂` (model only) once killed every borrow an inner guard's view does not name, held or not, so it accepted this (hole, decision 682). Receiver-loan monitor.
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op bump() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { () } }
handler H[t: Throw](mut n: Int) for Rd {
    tail bump() { self.n = self.n +% 1 }
    finally[c] { let p = &self.n; ((t.throw("x") on_abort { c.bump() }) on_abort { let v = *p; () }); () }
}
fn main() -> Unit { with t = Catch { with h = H[t](1) { h.bump() } } }
