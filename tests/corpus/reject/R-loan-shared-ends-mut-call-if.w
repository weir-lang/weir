// corpus.md §5.S.4 R-loan-shared-ends-mut-call-if ❌ R-Loan: `set(if c { m } else { m })`: the `&mut` handed to a call through an `if`: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p09-call-if-operand. A-loan-shared-reborrow-call-if is the neighbour: the shared borrow a reborrow through the `&mut`, read before the write.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let c = true;
    set(if c { m } else { m });
    *w
}
