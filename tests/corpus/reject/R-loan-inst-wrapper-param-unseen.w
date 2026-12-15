// corpus.md §5.K.22 R-loan-inst-wrapper-param-unseen ❌ R-HandOut, R-Bound
// `go`'s `w = V[h]` forwards `peek` to the parameter `h`, whose state has no node in `go`: the loan `p` taken through `w` may be of `h`'s state, which `h.bump()` enters (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Bound @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn go[h: Rd]() -> Int { with w = V[h] { let p = w.peek(); h.bump(); *p } }
fn main() -> Int { with h = H(1) { go[h]() } }
