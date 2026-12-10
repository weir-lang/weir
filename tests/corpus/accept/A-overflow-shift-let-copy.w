// corpus.md §5.K.27 A-overflow-shift-let-copy ✅ R-OverflowFact
// After `x = x − 1` under `1 < x`, `x` is still nonzero, so `div_proved(a, x)` is accepted: `shift` must keep the `0 < x` fact through the decrement; f(10, 5) divides by 4 and returns 2.
//~ OUTCOME value 2
fn f(a: u32, x0: u32) -> u32 {
    let x = x0;
    if 0u32 < x { if 1u32 == x { 0u32 } else { x = sub_proved(x, 1u32); div_proved(a, x) } } else { 0u32 }
}
fn main() -> u32 {
    f(10u32, 5u32)
}
