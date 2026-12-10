// corpus.md §5.S.2 R-frozen-view-read-after-write ❌ R-Loan: a vector loaded through a shared view of `a` after an element of `a` was written; a use of a view whole is a use of every element in its range
// `*m = 9i32` writes `a` through `m`, which holds the loan `&mut a`, and ends `v`'s loan of `a` (R-Loan clause 15), so `simd_load(v, …)` is R-Loan. Unchecked, `array_view(&a)` is a shared borrow of `a` made at the run's write stamp (`access_in`), and the load's walk of `v` checks the elements of its range (`walk_in`'s view arm, `view_stamp`; decision 7100): frozen-referent. Before 7100 a view was past a handle and the load read 9.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> i32 {
    let a = [1i32, 2i32];
    let v = array_view(&a);
    let m = array_mut(&mut a, 0usize);
    *m = 9i32;
    let w = simd_load<Simd[2] i32>[p](v, 0usize);
    simd_lane(w, 0usize)
}
