// corpus.md §5.S.4 R-loan-use-ends-reborrow-getrandom-local ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `op_getrandom(m)` hands `m` to a device op, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H5's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p50-sys-getrandom-mut-local (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-getrandom-local is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &*m;
    sys_run[sy](op_getrandom(array_view_mut(m)));
    load_le<u32>(array_view(w), 0)
}
