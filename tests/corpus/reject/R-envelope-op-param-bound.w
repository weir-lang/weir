// corpus.md §5.J R-envelope-op-param-bound ❌ R-Envelope: a closure supplied for an op parameter typed `fn(Int) -> Int within ground {}` calls a row-less extern (decision 7159)
// The op's declared parameter type is the type the closure meets at the perform, so the closure is an extent entered there (R-Envelope clause 12, R-BoundSupply clause 1, R-Perform). Before, a perform entered no envelope and the closure was held to nothing. Unchecked, `effect-row` fires at the extern call inside the clause's call of the closure.
//~ ERROR R-Envelope @8
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
effect Run { tail op run(f: fn(Int) -> Int within ground {}) -> Int; }
handler R for Run { tail run(f: fn(Int) -> Int within ground {}) { f(2) } }
fn main() -> Int { with r = R { r.run(|t: Int| -> Int { poke(t) }) } }
//| extern "C" fn poke(a: Int) -> Int {
//|     a
//| }
//|
//| effect Run {
//|     fn run(f: fn(Int) -> Int within ground {}) -> Int;
//| }
//|
//| handler R for Run {
//|     fn run(f: fn(Int) -> Int within ground {}) {
//|         f(2)
//|     }
//| }
//|
//| fn main() -> Int {
//|     with r = R {
//|         r.run(|t: Int| -> Int { poke(t) })
//|     }
//| }
