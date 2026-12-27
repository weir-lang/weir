// corpus.md §5.K.207 A-array-overwritten-under-an-element ✅ R-Array: A-array-overwritten-under-a-view of an element borrowed out of the view by `std::slice`, which the store through the handle writes in place
// `raw` fired through std's own `unsafe` in a program that has none (decision 16652).
//~ OUTCOME value 34
use std::slice::{index_ref};
struct A: forget { t: Array[2] Int }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let h = alloc_ref(s, A { t: [1, 2] });
    let v = array_view(&h.t);
    if 1usize < v.len {
        let p = index_ref<Int>(v, 0usize);
        let q = index_ref<Int>(v, 1usize);
        h.t = [3, 4];
        *p *% 10 +% *q
    } else { 0 }
}
