// corpus.md §5.Z.1 R-copy-bytes-overlap ❌ R-Loan: `copy_bytes` into `b` from a view of `b`: one call receives a writer and a reader of the same storage, as R-bytes-put-overlap (decision 4501)
// R-Spawn clause 15 rejects the pair statically; the run is defined (the source is read first), so no monitor is violated. Static only.
//~ ERROR R-Loan @6
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    copy_bytes[p](slice_mut[p](array_view_mut(&mut b), 0, 4), slice[p](array_view(&b), 4, 8));
    1
}
