// corpus.md §5.W.1 A-sub-proved-ordered ✅ R-OverflowFact
// `b <= a` proves `a - b` does not underflow, so `sub_proved` is accepted in that branch and `diff(10, 4)` is 6.
//~ OUTCOME value 6
fn diff(a: u32, b: u32) -> u32 {
    if b <= a { sub_proved(a, b) } else { 0u32 }
}
fn main() -> u32 {
    diff(10u32, 4u32)
}
