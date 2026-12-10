// corpus.md §5.K.28 A-field-assign-other-root ✅ R-OverflowFact
// Assigning `v.cap` leaves the fact `w.cap < 5u32` on another local, so `add_proved(w.cap, 1u32)` is accepted; the result is 4.
//~ OUTCOME value 4
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let w = V { len: 3u32, cap: 3u32 };
    let v = V { len: 1u32, cap: 2u32 };
    if w.cap < 5u32 {
        v.cap = 1u32;
        add_proved(w.cap, 1u32)
    } else {
        0u32
    }
}
