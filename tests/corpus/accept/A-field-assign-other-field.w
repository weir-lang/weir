// corpus.md §5.K.28 A-field-assign-other-field ✅ R-OverflowFact
// Assigning `v.cap` leaves the fact `v.len < 5u32`, so `add_proved(v.len, 1u32)` is accepted; the result is 4.
//~ OUTCOME value 4
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 9u32 };
    if v.len < 5u32 {
        v.cap = 1u32;
        add_proved(v.len, 1u32)
    } else {
        0u32
    }
}
