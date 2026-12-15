// corpus.md §5.K.22 A-loan-finally-self-across-transitive ✅ A-loan-finally-self-across-inst with `h` a wrapper `W[a]`: `p` borrows `V`'s own `self.m`, which no op result of `c` lends, so `h.bump()` entering `a` through `h` meets no loan (decision 305; value 0)
//~ OUTCOME value 0
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler W[g: Rd] for Rd { tail peek() { g.peek() } tail bump() { g.bump() } }
handler V[h: Rd](m: Int) for Rd {
    tail peek() { h.peek() }
    tail bump() { h.bump() }
    finally[c] { let p = &self.m; h.bump(); let v = *p; () }
}
fn main() -> Int { with a = H(1, 0) { with b = W[a] { with v = V[b](2) { 0 } } } }
