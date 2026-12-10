// corpus.md §5.K.28 A-entry-ne-lt ✅ R-EntryFact
// `i < n` establishes `requires i != n`, so the call is accepted; the result is 3.
//~ OUTCOME value 3
fn g(i: u32, n: u32) -> u32 requires i != n {
    i
}
fn f(i: u32, n: u32) -> u32 {
    if i < n { g(i, n) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 5u32)
}
