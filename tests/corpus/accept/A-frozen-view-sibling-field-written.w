// corpus.md §5.S.2 A-frozen-view-sibling-field-written ✅ value 39: a shared view of `s.a` read after a write of the sibling field `s.b`; a use of a view checks its array's elements, not the struct holding it
// The write of `s.b` stamps `s`'s object and its field `b`, not the array in `s.a`, whose `inner` stays before `v`'s stamp, so the walk of `v` at `get` sees nothing (`view_stamp`, decision 7100). 3 + 4 * 9.
//~ OUTCOME value 39
use std::slice::{index as slice_get};
struct S: forget copy { a: Array[2] Int, b: Int }
fn main() -> Int {
    let s = S { a: [3, 4], b: 1 };
    let v = array_view(&s.a);
    s.b = 9;
    let x = if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 };
    x -% 4 +% 4 *% s.b
}
