// corpus.md §5.W.25 R-array-field-range-write ❌ R-Loan: a range of the view of an array field lies at that field's path, so writing the field ends its loan and a later read through the range is R-Loan; run unchecked, the read after the write is the `frozen-referent` monitor's, the elements written in place (decisions 10050, 16652)
// The range's loan refines `&h.arr`; its storage node `h` alone said the elements lay below `h`'s fields, where a write to `h.arr` would not reach (R-Loan clause 28).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
use std::slice::{index as slice_get, range as slice_range};
struct H: forget { arr: Array[3] Int, k: Int }
fn main() -> Int {
    let h = H { arr: [1, 2, 3], k: 0 };
    let v = slice_range<Int>(array_view(&h.arr), 0usize, 3usize);
    h.arr = [4, 5, 6];
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
