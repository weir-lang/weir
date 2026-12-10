// corpus.md §5.O.6 A-extern-row-atomic-terminal ✅ R-extern-row-diverge's neighbour: the extern's declared row is `{ Signal }`
// The declared row's atoms are the extern's ambient set (R-NoAmbient clause 1); none is `diverge`, and the body does not loop, so the `terminal` clause performs no `diverge` and ends in `pr.abort()`.
//~ OUTCOME halt "abort"
effect Die { terminal op die() -> !; }
extern "C" fn mix(a: Int, b: Int) -> Int with { Signal } { a +% b }
handler Fail[pr: Process] for Die { terminal die() { let x = mix(1, 2); pr.abort() } }
fn main[pr: Process]() -> Unit { with f = Fail[pr] { f.die() } }
