// corpus.md §5.W.1 A-div-unsigned-difference-divisor ✅ R-OverflowFact
// An unsigned division never overflows, so a divisor the facts keep only from `0` needs nothing of its dividend, even when, as `sub[p](x, 5u32)`, the facts alone do not keep it from `-1`; 21 / (8 - 5) is 7 (decision 8780).
//~ OUTCOME value 7
fn q[p: Panic](a: u32, x: u32) -> u32 {
    if x == 5u32 { 0u32 } else { div_proved(a, sub[p](x, 5u32)) }
}
fn main[p: Panic]() -> u32 {
    q[p](21u32, 8u32)
}
