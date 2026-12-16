use std::slice::{index as slice_get};
fn main() -> Int {
    let a = [3, 4, 5, 6];
    let v = array_view(&a);
    let m = array_mut(&mut a, 0usize);
    *m = 9;
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
