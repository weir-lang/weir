// corpus.md §5.J R-envelope-op-param-clause-omits ❌ R-Envelope: R-envelope-op-param-bound with a clause whose parameter omits the envelope the op declares (decision 7159)
// The perform cannot see the clause: the op's declaration alone types the closure's envelope, whatever the clause writes (R-Envelope clause 12, R-Perform). Unchecked, `effect-row` fires at the extern call inside the closure.
//~ ERROR R-Envelope @8
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
effect Run { tail op run(f: fn(Int) -> Int within ground {}) -> Int; }
handler R for Run { tail run(f: fn(Int) -> Int) { f(2) } }
fn main() -> Int { with r = R { r.run(|t: Int| -> Int { poke(t) }) } }
