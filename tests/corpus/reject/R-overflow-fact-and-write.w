// corpus.md §5.W.1 R-overflow-fact-and-write ❌ R-OverflowFact: `c && d` keeps `c`'s facts in its branch only when evaluating `d` writes nothing
// `d` sets `lo` to 9 after `lo < hi` was tested, so `lo < hi` no longer holds in the branch and `sub_proved(hi, lo)` has no fact; unchecked, f(0, 5) computes 5 − 9 and the `fact` monitor fires (decision 689; the mutant A-generic-search-realtime-680341 wrote `lo = 64usize` there).
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn f(lo: u32, hi: u32) -> u32 {
    if if lo < hi { lo = 9u32; true } else { false } {
        sub_proved(hi, lo)
    } else { 0u32 }
}
fn main() -> u32 { f(0u32, 5u32) }
