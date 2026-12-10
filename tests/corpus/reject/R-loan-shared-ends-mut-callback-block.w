// corpus.md §5.S.4 R-loan-shared-ends-mut-callback-block ❌ R-Loan: `g({ m })`: the `&mut` handed to a callback parameter through a block: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p14-callback-block-operand. A-loan-shared-direct-callback-block is the neighbour: the place read directly after the write.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn go(g: fn(&mut Int) -> Unit) -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    g({ m });
    *w
}
fn main() -> Int { go(|x: &mut Int| -> Unit { *x = 5 }) }
