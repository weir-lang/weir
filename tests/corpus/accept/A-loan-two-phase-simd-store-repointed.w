// corpus.md §5.S.2 A-loan-two-phase-simd-store-repointed ✅ value 3: R-loan-two-phase-simd-store-view's neighbour, `w` re-pointed at `c`'s view after the store, so the loan the store ends is dead (decision 7776)
// Differs from R-loan-two-phase-simd-store-view in one thing: `w = array_view(&c)` between the store and the load, which reads `c`'s slots, 1 and 2.
//~ OUTCOME value 3
fn main[p: Panic]() -> i32 {
    let arr = [1i32, 2i32];
    let c = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = array_view(&c);
    simd_store[p](v, 0usize, { w = &*v; simd_splat<Simd[2] i32>(7i32) });
    w = array_view(&c);
    let r = simd_load<Simd[2] i32>[p](w, 0usize);
    simd_reduce_add(r)
}
