// corpus.md §5.W.1 R-rem-fact-divisor-written ❌ R-OverflowFact
// `i < n` holds of the remainder only while `n` keeps the value it divided by: `n = 1u32` forgets every fact naming `n` (R-OverflowFact clause 3), so `sub_proved(sub_proved(n, 1u32), i)` is refused. Unchecked, `i = 4 % 5 = 4` and `0 - 4` wraps below `u32`'s range: the `fact` monitor fires.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
fn f(x: u32, n: u32) -> u32 {
    if 0u32 < n {
        let i = rem_proved(x, n);
        n = 1u32;
        sub_proved(sub_proved(n, 1u32), i)
    } else { 0u32 }
}
fn main() -> u32 { f(4u32, 5u32) }
