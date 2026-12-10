// corpus.md §5.Z.2 R-bytes-copy-unsized-view ❌ W-Move: the unsized `Bytes` behind a borrow is not `copy`: `*v` of a `v: &Bytes` is a move out of a reference, whatever length the view has (decision 4865)
// Only a sized `Bytes[n]` is a value a local holds; a view's bytes are copied with `copy_bytes` into a buffer of their length.
//~ ERROR W-Move @4
fn first(v: &Bytes) -> usize { let x = *v; bytes_len(&x) }
fn main() -> Int {
    let b: Bytes[4] = bytes_new(4);
    if first(&b) == 4usize { 0 } else { 1 }
}
