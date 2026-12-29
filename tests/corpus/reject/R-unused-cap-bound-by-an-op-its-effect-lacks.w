// corpus.md §5.K.208 R-unused-cap-bound-by-an-op-its-effect-lacks ❌ R-UnusedCap: `c` is bound by a tier for an op that `Park` has not, and the capability is never used; the bound alone is no fault
// Found by breaking the self-hosted check: with a mutant of `stands` (formed.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-UnusedCap @6
//~ UNCHECKED outcome
effect Park { once op nope() -> Unit; }
fn g[c: Park { nope: tail }]() -> Unit { () }
fn main() -> Int { 1 }
