// corpus.md §5.W.1 R-fact-handed-mut-sibling-written ❌ R-OverflowFact: A-fact-handed-mut-sibling lending the field the fact names
// `set(&mut v.b, 255u8)` writes `v.b`, so `v.b < 10` is forgotten and `add_proved(v.b, 1u8)` has no fact (decision 835). Unchecked, it overflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct S: forget { a: u8, b: u8 }
fn set(h: &mut u8, x: u8) -> Unit { *h = x }
fn main() -> u8 {
    let v = S { a: 0u8, b: 3u8 };
    if v.b < 10u8 {
        set(&mut v.b, 255u8);
        add_proved(v.b, 1u8)
    } else { 0u8 }
}
