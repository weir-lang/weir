// corpus.md §5.K.15 R-loan-inst-caps-alias-param ❌ R-HandOut, R-Loan

// As R-loan-inst-caps-alias with `Z[e, f]` installed in `go[e: Rd, f: Rd]`, called as `go[h, h]`: the clause's loan on `e` met by `f` is a pair of `go`'s capability parameters, exported in its summary and reported at the call. Unchecked, receiver-loan. As R-loan-inst-caps-alias with `Z[e, f]` installed in `go[e, f]`: the clause's loan of `e` met by `f` is exported as a pair of `go`'s capability parameters, and `main` supplies `h` for both (R-Loan at the call).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { let p = e.peek(); f.bump(); *p } }
fn go[e: Rd, f: Rd]() -> Int { with z = Z[e, f] { z.u() } }
fn main() -> Int { with h = H(1) { go[h, h]() } }
