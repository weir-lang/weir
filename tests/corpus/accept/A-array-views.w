// corpus.md §5.W.25 A-array-views ✅ R-Array: `array_view(&a)` and `array_view_mut(&mut a)` are `&Slice T` views of the elements, so `std::slice`'s functions and `simd_load` take them (decision 4350)
// Over `[1, 2, 3, 4]`: `get_checked` of element 2 (3), the range `1..3` summed (5), the iterator's sum (10), a four-lane load summed (10), and element 3 written through `get_mut` of the mutable view (40). Value 68.
//~ OUTCOME value 68
use std::slice::{index_checked as slice_get_checked, index as slice_get, range as slice_range, index_mut as slice_get_mut, iter as slice_iter, SliceIter};
use std::iter::{Iterator};
fn main[p: Panic]() -> Int {
    let a = [1i32, 2i32, 3i32, 4i32];
    let v = array_view(&a);
    let x = slice_get_checked<i32>[p](v, 2usize);
    let rs = if 3usize <= v.len {
        let r = slice_range<i32>(v, 1usize, 3usize);
        if r.len == 2usize { slice_get<i32>(r, 0usize) +% slice_get<i32>(r, 1usize) } else { 0i32 }
    } else { 0i32 };
    let it = slice_iter<i32>(v);
    let s = 0i32;
    loop {
        match with h = canon Iterator<SliceIter<i32>, &i32> { h.next(&mut it) } {
            Some(y) => { s = s +% *y },
            None => { break },
        }
    };
    let w = simd_load<Simd[4] i32>[p](v, 0usize);
    let m = array_view_mut(&mut a);
    if 3usize < m.len { let e = slice_get_mut<i32>(m, 3usize); *e = 40i32 } else { () };
    from<i32, Int>(x +% rs +% s +% simd_reduce_add(w) +% array_get(&a, 3usize))
}
