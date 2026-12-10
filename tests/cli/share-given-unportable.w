// R-Bound at a `portable` parameter supplied a stateless `H` given an exclusive `Counter` (decision 6180):
// the cause is the given token, named with its handler, and no `shared` is offered.
effect Log { tail op log(x: Int) -> Unit; }
handler Counter(mut n: Int) for Log { tail log(x: Int) { self.n = self.n +% x } }
fn go[l: Log portable]() -> Unit { l.log(1); l.log(2) }
effect W { tail op w() -> Unit; }
handler H[l: Log] for Log { tail log(x: Int) { l.log(x) } }
fn main() -> Int { with c = Counter(0) { with h = H[c] { go[h]() } }; 1 }
