// corpus.md §5.K.208 R-overflow-fact-of-a-test-in-braces ❌ R-OverflowFact: `if { i <= n } { … }` tests what the block answers: `i <= n` keeps `i + 1` below nothing when `n` is the greatest `u32`
// Found by breaking the self-hosted check: with a mutant of `condition` (control.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @5
//~ UNCHECKED outcome
fn f(i: u32, n: u32) -> u32 { if { i <= n } { add_proved(i, 1u32) } else { 0 } }
fn main() -> u32 { f(1u32, 2u32) }
