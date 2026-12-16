use std::slice::{index as slice_get, range as slice_range};
fn main() -> Int {
    let a = [3, 4, 5, 6];
    let v = slice_range<Int>(array_view(&a), 0usize, 2usize);
    let m = array_mut(&mut a, 0usize);
    *m = 9;
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
