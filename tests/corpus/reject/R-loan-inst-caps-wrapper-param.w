// corpus.md §5.O.7 R-loan-inst-caps-wrapper-param ❌ R-HandOut, R-Loan

// R-loan-inst-caps-alias-param with `Z[w, f]` and `w = V[e]` installed in `go[e: Rd, f: Rd]`: the clause's loan of `w`'s state node may be a loan of `e`'s, met by `f`, a pair of `go`'s parameters that the `with`'s clause check sees only through `w`'s Δ_inst. It passed loans on only for capabilities bound in the clause's own scope, so `go`'s summary lost the pair, and `main` supplies `h` for both (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { let p = e.peek(); f.bump(); *p } }
fn go[e: Rd, f: Rd]() -> Int { with w = V[e] { with z = Z[w, f] { z.u() } } }
fn main() -> Int { with h = H(1) { go[h, h]() } }
