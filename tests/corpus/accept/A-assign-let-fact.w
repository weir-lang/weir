// corpus.md §5.K.28 A-assign-let-fact ✅ R-OverflowFact
// An assignment `x = n` to a stable local pins `x` to `n`, so `n < 5` carries to `add_proved(x, 1u32)`; the result is 4.
//~ OUTCOME value 4
fn f(n: u32) -> u32 {
    let x = 0u32;
    if n < 5u32 {
        x = n;
        add_proved(x, 1u32)
    } else {
        0u32
    }
}
fn main() -> u32 {
    f(3u32)
}
