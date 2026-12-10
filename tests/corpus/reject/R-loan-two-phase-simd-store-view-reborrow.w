// corpus.md §5.S.2 R-loan-two-phase-simd-store-view-reborrow ❌ R-Loan: `simd_store[p](&mut *v, 0usize, { w = &*v; simd_splat(7i32) })`, a reborrow of the view `v = array_view_mut(&mut arr)`: the two-phase operand lets the vector operand take `w = &*v`; the store writes through argument 1, which ends `w`'s loan, and `simd_load[p](w, …)` uses it (R-Loan clauses 14, 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Unchecked, the load after the store meets the slots written under `w`: frozen-referent.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> i32 {
    let arr = [1i32, 2i32];
    let c = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = array_view(&c);
    simd_store[p](&mut *v, 0usize, { w = &*v; simd_splat<Simd[2] i32>(7i32) });
    let r = simd_load<Simd[2] i32>[p](w, 0usize);
    simd_reduce_add(r)
}
