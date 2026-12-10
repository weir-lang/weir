// corpus.md §5.W.1 R-proved-divisor-unread ❌ R-OverflowFact
// Clause 13 reads a divisor as a value of the fragment and a shift amount by its bounds: a call's result is neither, and `rem_proved(i, 40)` bounds an amount only by 39, past `u32`'s 31. Unchecked, `z()` is `0` and the `fact` monitor fires at the remainder (decision 8780).
//~ ERROR R-OverflowFact @9
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
fn z() -> u32 { 0u32 }
fn main() -> u32 {
    let i = 35u32;
    let a = rem_proved(5u32, z());
    let b = shl_proved(1u32, rem_proved(i, 40u32));
    a +% b
}
