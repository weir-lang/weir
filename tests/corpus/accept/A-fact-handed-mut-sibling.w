// corpus.md §5.W.1 A-fact-handed-mut-sibling ✅ R-OverflowFact × R-Footprint: an `&mut` argument lending one field of a local writes that field only, not its siblings
// `set(&mut v.a, ..)` is an `&mut` the call cannot keep; it writes `v.a`, so `v.b < 10` survives and proves `add_proved(v.b, 1u8)` (R-OverflowFact clause 9, the write an assignment to `v.a` makes; decision 835: before it, the handed place's storage, `v`, forgot every field of `v`). 3 + 1.
//~ OUTCOME value 4
struct S: forget { a: u8, b: u8 }
fn set(h: &mut u8, x: u8) -> Unit { *h = x }
fn main() -> u8 {
    let v = S { a: 0u8, b: 3u8 };
    if v.b < 10u8 {
        set(&mut v.a, 255u8);
        add_proved(v.b, 1u8)
    } else { 0u8 }
}
