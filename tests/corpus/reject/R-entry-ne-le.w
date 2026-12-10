// corpus.md §5.K.28 R-entry-ne-le ❌ R-EntryFact
// `i <= n` does not rule out `i == n`, so `requires i != n` is not established and the call is refused; unchecked, `i == n` violates the entry fact.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn g(i: u32, n: u32) -> u32 requires i != n {
    i
}
pub fn f(i: u32, n: u32) -> u32 {
    if i <= n { g(i, n) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 3u32)
}
