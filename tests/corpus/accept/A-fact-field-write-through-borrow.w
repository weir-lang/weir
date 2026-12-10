// corpus.md §5.W.1 A-fact-field-write-through-borrow ✅ R-OverflowFact
// A write through `&mut` to `v.cap` forgets only the terms on `cap`, so `v.len < 5u32` still bounds `v.len + 1`; the result is 4.
//~ OUTCOME value 4
struct V: forget copy { len: u32, cap: u32 }
fn g(v: &mut V) -> u32 {
    if v.len < 5u32 {
        v.cap = 1u32;
        add_proved(v.len, 1u32)
    } else {
        0u32
    }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 9u32 };
    g(&mut v)
}
