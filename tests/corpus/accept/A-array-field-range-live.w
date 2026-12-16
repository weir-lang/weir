// corpus.md §5.W.25 A-array-field-range-live ✅ R-Loan: a range of an array field's view is read while its struct lives, and a write to another field does not end its loan; the control of decision 10050's field path
// The range lies at `h.arr`'s path (R-Loan clause 28): `h.k` is a distinct field.
use std::slice::{index as slice_get, range as slice_range};
struct H: forget { arr: Array[3] Int, k: Int }
fn main() -> Int {
    let h = H { arr: [1, 2, 3], k: 0 };
    let v = slice_range<Int>(array_view(&h.arr), 1usize, 3usize);
    h.k = 5;
    let x = if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 };
    x +% h.k
}
