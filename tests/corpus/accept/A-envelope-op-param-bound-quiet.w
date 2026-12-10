// corpus.md §5.J A-envelope-op-param-bound-quiet ✅ R-Envelope: R-envelope-op-param-bound's neighbour: the closure supplied for the op parameter calls nothing (decision 7159)
// The closure's residual is empty, within `ground {}`.
//~ OUTCOME value 2
extern "C" fn poke(a: Int) -> Int { a }
effect Run { tail op run(f: fn(Int) -> Int within ground {}) -> Int; }
handler R for Run { tail run(f: fn(Int) -> Int within ground {}) { f(2) } }
fn main() -> Int { with r = R { r.run(|t: Int| -> Int { t }) } }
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
//|         r.run(|t: Int| -> Int { t })
//|     }
//| }
