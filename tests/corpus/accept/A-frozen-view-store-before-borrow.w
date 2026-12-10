// corpus.md §5.S.2 A-frozen-view-store-before-borrow ✅ value 7: a vector stored through an array's view, then the array read through `&arr` taken after the store
// The store writes the elements at the array's home, `arr` (`stamp_write` through `RawAlloc::elems`, the home `array_view_mut` recorded; decision 6700), before `w = &arr` takes its stamp, so `array_get(w, …)` meets no write after `w`.
//~ OUTCOME value 7
fn main() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    let w = &arr;
    array_get(w, 0usize)
}
