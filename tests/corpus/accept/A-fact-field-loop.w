// corpus.md §5.W.1 A-fact-field-loop ✅ R-OverflowFact
// A loop bounded by a field: the loop head's facts keep `i < v.len` on the back edge.
//~ OUTCOME value 3
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let i = 0u32;
    let s = 0u32;
    loop {
        if i < v.len { s = s +% i; i = add_proved(i, 1u32); } else { break s; }
    }
}
