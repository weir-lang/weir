// corpus.md §5.W.25 R-array-field-subrange-write ❌ R-Loan: a range of a range of an array field's view lies at that field's path too, through the range it is a range of, so writing the field ends its loan; run unchecked, the read after the write is the `frozen-referent` monitor's (decisions 10050, 16652)
// `v`'s loan refines `s`'s, an element range itself, which refines `&h.arr` (`refined_at` walks through it).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
use std::slice::{index as slice_get, range as slice_range, range_checked as slice_sub};
struct H: forget { arr: Array[3] Int, k: Int }
fn main[p: Panic]() -> Int {
    let h = H { arr: [1, 2, 3], k: 0 };
    let s = slice_range<Int>(array_view(&h.arr), 0usize, 3usize);
    let v = slice_sub<Int>[p](s, 1usize, s.len);
    h.arr = [4, 5, 6];
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
