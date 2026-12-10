// corpus.md §5.S.4 R-loan-shared-ends-mut-call-block ❌ R-Loan: `set({ m })`: the `&mut` handed to a call through a block: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p08-call-block-operand. A-loan-shared-after-mut-call-block is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    set({ m });
    *w
}
