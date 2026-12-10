// R-Bound at a `shared` parameter supplied `Fwd`, `shared` and given the stateless exclusive `Plain`
// (decision 6193): the cause is the token it is given, which is not `shared`.
effect Log { tail op log(x: Int) -> Unit; }
handler Plain for Log { tail log(x: Int) { () } }
handler Fwd[l: Log] for Log shared { tail log(x: Int) { l.log(x) } }
fn go[l: Log shared]() -> Unit { l.log(1) }
fn main() -> Int { with p = Plain { with h = Fwd[p] { go[h]() } }; 1 }
