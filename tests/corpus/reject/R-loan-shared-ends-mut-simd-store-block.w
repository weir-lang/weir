// corpus.md §5.S.4 R-loan-shared-ends-mut-simd-store-block ❌ R-Loan: `simd_store[p]({ v }, …)` of `v = array_view_mut(&mut arr)`: an `&mut` view handed to `simd_store` through a block: `w = &arr`, taken while the view `v` holds `&mut arr`, ends it (clause 14), so `{ v }` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p03-simd-store-block. A-loan-shared-after-mut-simd-store-block is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = &arr;
    simd_store[p]({ v }, 0usize, simd_splat<Simd[2] i32>(7i32));
    array_get(w, 0usize)
}
