// corpus.md §5.W.1 A-fact-field-transient-mut ✅ R-OverflowFact
// An `&mut` argument the call cannot keep (no other writer argument, no borrow in the result) writes its place only during the call: facts about `v.len` are established again after it.
//~ OUTCOME value 6
struct V: forget copy { len: u32, cap: u32 }
fn set_len(v: &mut V, n: u32) -> Unit { v.len = n; }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    set_len(&mut v, 5u32);
    if v.len < v.cap { add_proved(v.len, 1u32) } else { 0u32 }
}
