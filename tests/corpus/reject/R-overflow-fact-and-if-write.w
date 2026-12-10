// corpus.md §5.K.57 R-overflow-fact-and-if-write ❌ R-OverflowFact: an `if` writes something when one of its branches does, though its condition and other branch write nothing
// `d` in `c && d` is `if hi == 5u32 { lo = 9u32; true } else { false }`: its `then` branch sets `lo` to 9 after `lo < hi` was tested, so `d` is not `inert`, `lo < hi` is dropped and `sub_proved(hi, lo)` has no fact; unchecked, f(0, 5) computes 5 − 9 and the `fact` monitor fires (decision 689). (kills `replace && with || in Checker<'p>::inert` at both `&&` of the `if` arm)
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn f(lo: u32, hi: u32) -> u32 {
    if if lo < hi { if hi == 5u32 { lo = 9u32; true } else { false } } else { false } {
        sub_proved(hi, lo)
    } else { 0u32 }
}
fn main() -> u32 { f(0u32, 5u32) }
