// corpus.md §5.S.4 R-loan-shared-ends-mut-getrandom-field ❌ R-Loan: `sys_run[sy](op_getrandom(h.m))`: a device op's `&mut Slice u8` buffer held in a struct field: `w = &b`, taken while `h.m` holds `&mut b`, ends that `&mut` (clause 14), so handing `h.m` to the device op uses an ended loan (hole H5, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p51-sys-getrandom-mut-field. A-loan-shared-after-mut-getrandom-field is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct H: forget { m: &mut Array[4] u8 }
fn main[sy: Sys]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let h = H { m: &mut b };
    let w = &b;
    sys_run[sy](op_getrandom(array_view_mut(h.m)));
    load_le<u32>(array_view(w), 0)
}
