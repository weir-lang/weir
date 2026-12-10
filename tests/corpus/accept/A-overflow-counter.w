// corpus.md §5.W.1 A-overflow-counter ✅ R-OverflowFact
// A `u32` loop counter bounded by `i < n` is incremented with `add_proved`; the `if` condition proves no overflow, so the sum of 0..5 is 10.
//~ OUTCOME value 10
fn sum(n: u32) -> u32 {
    let i = 0u32;
    let s = 0u32;
    loop {
        if i < n { s = s +% i; i = add_proved(i, 1u32) } else { break }
    };
    s
}
fn main() -> u32 {
    sum(5u32)
}
