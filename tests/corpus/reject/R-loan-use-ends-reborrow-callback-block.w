// corpus.md §5.S.4 R-loan-use-ends-reborrow-callback-block ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `g({ m })` moves `m` into a block handed to a callback, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H1's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p14-callback-block-operand (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-callback-block is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn go(g: fn(&mut Int) -> Unit) -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    g({ m });
    *w
}
fn main() -> Int { go(|x: &mut Int| -> Unit { *x = 5 }) }
