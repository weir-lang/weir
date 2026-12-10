// corpus.md §5.O.4 A-loan-finally-self-borrow-outer-guard ✅ R-Loan

// R-loan-finally-self-borrow-inner-guard's neighbour with the guards swapped: the inner guard reads `*p` and gives it up, so the outer guard's `c.bump()` enters the own instance after the borrow's last use. Value ().
//~ OUTCOME value ()
effect Rd { tail op bump() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { () } }
handler H[t: Throw](mut n: Int) for Rd {
    tail bump() { self.n = self.n +% 1 }
    finally[c] { let p = &self.n; ((t.throw("x") on_abort { let u = *p; () }) on_abort { c.bump() }); () }
}
fn main() -> Unit { with t = Catch { with h = H[t](1) { h.bump() } } }
