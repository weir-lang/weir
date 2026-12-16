// corpus.md §5.S.4 R-loan-shared-ends-mut-store-le-if ❌ R-Loan: `store_le<u32>[p](if c { m } else { m }, …)`: the `&mut Slice u8` handed to a store built-in through an `if`: `w = &b`, taken while `m` holds `&mut b`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p02-store-le-if. A-loan-shared-reborrow-store-le-if is the neighbour: the shared borrow a reborrow through the `&mut`, read before the write.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &b;
    let c = true;
    store_le<u32>[p](array_view_mut(if c { m } else { m }), 0usize, 7u32);
    load_le<u32>(array_view(w), 0usize)
}
