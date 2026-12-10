// corpus.md §5.J A-bound-callback-cap-quiet ✅ a callback whose envelope is `names only {Log} ground {diverge}` is supplied, for its `Log` capability parameter, a quiet handler its helper installs
// The supplied handler's clause row is empty, within the envelope (R-BoundSupply at the callback's call), and the envelope's names admit the parameter's effect (R-Envelope). `diverge` is admitted because the closure's op on its capability may not return as far as the closure can tell. Value 1.
//~ OUTCOME value 1
effect Log { tail op log(x: Int) -> Unit; }
handler Quiet for Log { tail log(x: Int) { () } }
fn run(f: fn[c: Log]() -> Int within names only {Log} ground {diverge}) -> Int { with q = Quiet { f[q]() } }
fn main() -> Int { run(fn[c: Log] || -> Int { c.log(1); 1 }) }
