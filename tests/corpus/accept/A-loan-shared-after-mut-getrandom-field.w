// corpus.md §5.S.4 A-loan-shared-after-mut-getrandom-field ✅ value 2065550767: R-loan-shared-ends-mut-getrandom-field's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-getrandom-field in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 2065550767
struct H: forget { m: &mut Bytes[4] }
fn main[sy: Sys]() -> u32 {
    let b: Bytes[4] = bytes_new(4);
    let h = H { m: &mut b };
    sys_run[sy](op_getrandom(h.m));
    let w = &b;
    load_le<u32>(w, 0)
}
