// corpus.md §5.K.33 A-invariant-new-term-range ✅ R-OverflowFact: a field term an invariant brings in gets its type range
// (kills `src/check/facts.rs:1114:46: replace != with == in Checker<'p>::facts_with_ranges_but`) `pub` `bump` takes no entry ghosts, so `r.b` enters the facts only through `R`'s invariant `a < b`; with `b <= 255` from `u8` that gives `a <= 254`, so `add_proved(r.a, 1u8)` cannot overflow. Value 4.
//~ OUTCOME value 4
struct R: forget copy invariant a < b { a: u8, b: u8 }
pub fn bump(r: &R) -> u8 { add_proved(r.a, 1u8) }
fn main() -> u8 {
    let r = R { a: 3u8, b: 9u8 };
    bump(&r)
}
