// corpus.md §5.S.4 R-loan-shared-ends-mut-dyn-block ❌ R-Loan: `d({ m })`: the `&mut` handed to a `dyn` box through a block: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p13-dyn-block-operand. A-loan-shared-after-mut-dyn-block is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let d = dyn[al] |x: &mut Int| -> Unit { *x = 5 };
    d({ m });
    destroy[fr] d;
    *w
}
