// corpus.md §5.K.28 A-entry-inert-add ✅ R-EntryFact
// `saturating_add(n, 1u32)` leaves every field term, so its arguments are inert and `requires i < 10u32` is checked on `i`; the result is 9.
//~ OUTCOME value 9
fn f(i: u32, n: u32) -> u32 requires i < 10u32 {
    add_proved(i, 1u32) +% n
}
fn main() -> u32 {
    let i = 3u32;
    let n = 4u32;
    f(i, saturating_add(n, 1u32))
}
