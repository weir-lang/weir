// corpus.md §5.K.72 R-extern-row-body-loops ❌ R-Conform: a `terminal` clause calls an extern whose declared row is `{ Signal }` and whose body calls a looping function: the row is trusted for what the body does, but for `diverge`
// Kills `src/check/index.rs:2370:72: replace == with != in call_graph`. A declared row is the extern's ambient atoms, and of what its body calls only `diverge` is followed, since the body is code too (R-NoAmbient clause 1, decision 750): `mix` may diverge, so the clause performs `diverge` (R-Conform clause 6). With `!=` the body's atoms but `diverge` were followed instead. No monitor watches termination: the unchecked run loops.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die() -> !; }
fn spin(n: Int) -> Int { loop {} }
extern "C" fn mix(a: Int, b: Int) -> Int with { Signal } { spin(a) }
handler Fail[pr: Process] for Die { terminal die() { let x = mix(1, 2); pr.abort() } }
fn main[pr: Process]() -> Unit { with f = Fail[pr] { f.die() } }
