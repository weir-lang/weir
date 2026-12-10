// corpus.md §5.J A-envelope-op-param-clause-omits-quiet ✅ R-Envelope: R-envelope-op-param-clause-omits's neighbour: the closure calls nothing (decision 7159)
// The closure's residual is empty, within the declared `ground {}`.
//~ OUTCOME value 2
extern "C" fn poke(a: Int) -> Int { a }
effect Run { tail op run(f: fn(Int) -> Int within ground {}) -> Int; }
handler R for Run { tail run(f: fn(Int) -> Int) { f(2) } }
fn main() -> Int { with r = R { r.run(|t: Int| -> Int { t }) } }
