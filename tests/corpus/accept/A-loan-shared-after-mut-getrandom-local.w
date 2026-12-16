// corpus.md §5.S.4 A-loan-shared-after-mut-getrandom-local ✅ value 2065550767: R-loan-shared-ends-mut-getrandom-local's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-getrandom-local in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 2065550767
fn main[sy: Sys]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let m = &mut b;
    sys_run[sy](op_getrandom(array_view_mut(m)));
    let w = &b;
    load_le<u32>(array_view(w), 0)
}
