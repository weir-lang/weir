// corpus.md §5.S.2 A-frozen-view-read-before-write ✅ value 79: elements read through a shared view of `a`, then `a` written after the view's last use, then a sub-view of a new view read; a view freezes its elements only while it is used
// `v`'s last use is before `*m = 9`, and `range(array_view(&a), 0, 1)` is cut after it, so neither `get` meets an element written after its view's stamp (decision 7100): 7 * 10 + 9.
//~ OUTCOME value 79
use std::slice::{index as slice_get, range as slice_range};
fn main() -> Int {
    let a = [3, 4];
    let v = array_view(&a);
    let x = if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 };
    let m = array_mut(&mut a, 0usize);
    *m = 9;
    let r = slice_range<Int>(array_view(&a), 0usize, 1usize);
    let y = if 0usize < r.len { slice_get<Int>(r, 0usize) } else { 0 };
    x *% 10 +% y
}
