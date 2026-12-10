// corpus.md §5.W.1 A-fact-field-terms ✅ R-OverflowFact
// An integer field is a term of the fact fragment, read from a local or through a borrow parameter: `v.len < v.cap` bounds `v.len + 1`.
//~ OUTCOME value 8
struct V: forget copy { len: u32, cap: u32 }
fn f(v: &V) -> u32 {
    if v.len < v.cap { add_proved(v.len, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let a = if v.len < v.cap { add_proved(v.len, 1u32) } else { 0u32 };
    f(&v) +% a
}
