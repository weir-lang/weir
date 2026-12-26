// corpus.md §5.K.208 R-overflow-fact-of-a-remainder-that-is-written-over ❌ R-OverflowFact: `i` was below `n` as a remainder, and then it was given 1, which may be `n`
// Found by breaking the self-hosted check: with a mutant of `remainder` (value.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED outcome
fn f(x: u32, n: u32) -> u32 {
    if 0u32 < n {
        let i = rem_proved(x, n);
        i = 1u32;
        sub_proved(sub_proved(n, 1u32), i)
    } else { 0 }
}
fn main() -> u32 { 0 }
