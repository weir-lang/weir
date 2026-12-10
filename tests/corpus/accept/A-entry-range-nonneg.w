// corpus.md §5.K.28 A-entry-range-nonneg ✅ R-EntryFact
// Every `u32` is at least `0u32`, so `0u32 <= i` holds for the unknown `x` passed at entry; the result is 7.
//~ OUTCOME value 7
fn f(i: u32) -> u32 requires 0u32 <= i {
    i
}
fn g() -> u32 {
    7u32
}
fn main() -> u32 {
    let x = g();
    f(x)
}
