// corpus.md §5.K.15 A-loan-inst-caps-distinct-finally ✅ R-loan-inst-caps-alias-finally with distinct instances `Z[h, k]` (`site_loans`, decision 334)
// The `finally` loan of `h`'s state is not met by entering `k`. Value 0, trace `fin`.
//~ OUTCOME value 0
//~ TRACE fin
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { 0 } finally { let p = e.peek(); f.bump(); let v = *p; event("fin"); () } }
fn main() -> Int { with h = H(1, 0) { with k = H(2, 0) { with z = Z[h, k] { z.u() } } } }
