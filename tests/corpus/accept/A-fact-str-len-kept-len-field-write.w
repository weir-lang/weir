// corpus.md §5.W.1 A-fact-str-len-kept-len-field-write ✅ R-OverflowFact: a write through `&mut` to an integer field named `len` keeps a fact on a `Str` length read through the same borrow
// `str_len(p.s)` is a length (`Step::Len`), which reads no storage, and the write `p.len = 1usize` narrows to the integer field `len` (`Step::Field`), so only terms ending in that field die and `str_len(p.s) < 5usize` still bounds `str_len(p.s) + 1`. Decision 3992: R-OverflowFact @8 until the narrowing stopped matching a length by the field's spelling. `"hey"` has 3 bytes: value 4.
//~ OUTCOME value 4
struct P: forget copy { len: usize, s: Str }
fn g(p: &mut P) -> usize {
    if str_len(p.s) < 5usize {
        p.len = 1usize;
        add_proved(str_len(p.s), 1usize)
    } else { 0usize }
}
fn main() -> usize {
    let p = P { len: 0usize, s: "hey" };
    g(&mut p)
}
