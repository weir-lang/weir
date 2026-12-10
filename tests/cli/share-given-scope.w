// R-Bound naming the token `H` is given (decision 6193): `c` of `Counter`, not `t`, a
// non-portable token in scope (outermost, so met first) that `H` is not given.
effect Log { tail op log(x: Int) -> Unit; }
handler Tally(n: Int) for Log { tail log(x: Int) { () } }
handler Counter(mut n: Int) for Log { tail log(x: Int) { self.n = self.n +% x } }
handler H[l: Log] for Log { tail log(x: Int) { l.log(x) } }
fn go[l: Log portable]() -> Unit { l.log(1); l.log(2) }
fn main() -> Int { with t = Tally(1) { with c = Counter(0) { with h = H[c] { go[h]() } } }; 1 }
