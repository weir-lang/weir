// corpus.md §5.S.4 R-loan-use-ends-reborrow-store-le-block ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `store_le<u32>[p]({ m }, …)` moves `m` into a block handed to the store, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H1's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p01-store-le-block (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-store-le-block is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &*m;
    store_le<u32>[p](array_view_mut({ m }), 0usize, 7u32);
    load_le<u32>(array_view(w), 0usize)
}
