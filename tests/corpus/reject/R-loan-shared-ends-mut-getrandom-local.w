// corpus.md §5.S.4 R-loan-shared-ends-mut-getrandom-local ❌ R-Loan: `sys_run[sy](op_getrandom(m))`: a device op's `&mut Bytes` buffer, `m` a local: `w = &b`, taken while `m` holds `&mut b`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H5, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p50-sys-getrandom-mut-local. A-loan-shared-after-mut-getrandom-local is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u32 {
    let b: Bytes[4] = bytes_new(4);
    let m = &mut b;
    let w = &b;
    sys_run[sy](op_getrandom(m));
    load_le<u32>(w, 0)
}
