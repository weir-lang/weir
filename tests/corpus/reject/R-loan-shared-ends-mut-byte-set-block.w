// corpus.md §5.S.4 R-loan-shared-ends-mut-byte-set-block ❌ R-Loan: `byte_set[p]({ m }, …)`: the `&mut Slice u8` handed to `byte_set` through a block: `w = &b`, taken while `m` holds `&mut b`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p56-byte-set-block. A-loan-shared-two-phase-byte-set-block is the neighbour: a two-phase operand: `byte_set[p](&mut b, 0usize, byte_at[p](&b, 1usize) +% 7u8)`.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u8 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &b;
    byte_set[p](array_view_mut({ m }), 0usize, 7u8);
    byte_at[p](array_view(w), 0usize)
}
