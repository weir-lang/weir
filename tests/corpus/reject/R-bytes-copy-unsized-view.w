// corpus.md §5.Z.2 R-bytes-copy-unsized-view ❌ W-Move: the unsized `Slice u8` behind a borrow is not `copy`: `*v` of a `v: &Slice u8` is a move out of a reference, whatever length the view has (decision 4865)
// Only a sized `Array[n] u8` is a value a local holds; a view's bytes are copied with `copy_bytes` into a buffer of their length.
//~ ERROR W-Move @4
fn first(v: &Slice u8) -> usize { let x = *v; bytes_len(&x) }
fn main() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    if first(array_view(&b)) == 4usize { 0 } else { 1 }
}
