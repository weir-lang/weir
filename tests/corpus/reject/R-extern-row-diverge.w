// corpus.md §5.O.6 R-extern-row-diverge ❌ R-Conform: a `terminal` clause calls an extern whose declared row names `diverge`
//~ ERROR R-Conform @7

// `diverge` is an ambient atom like the others (R-NoAmbient clause 1, decision 750): a declared row asserts it for the extern even though its body does not loop, and its call performs `diverge`, which the termination restriction excludes (R-Conform clause 6). Before decision 750 the row's `diverge` was an inert atom, which the clause's divergence did not read, so this was accepted. No monitor watches termination: the unchecked run halts.
effect Die { terminal op die() -> !; }
extern "C" fn mix(a: Int, b: Int) -> Int with { diverge } { a +% b }
handler Fail[pr: Process] for Die { terminal die() { let x = mix(1, 2); pr.abort() } }
fn main[pr: Process]() -> Unit { with f = Fail[pr] { f.die() } }
