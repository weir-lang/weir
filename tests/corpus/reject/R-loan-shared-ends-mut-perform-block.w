// corpus.md §5.S.4 R-loan-shared-ends-mut-perform-block ❌ R-Loan: `h.set({ m })`: the `&mut` handed to an op through a block: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p15-perform-block-operand. A-loan-shared-after-mut-perform-block is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect E { tail op set(x: &mut Int) -> Unit; }
handler H for E { tail set(x: &mut Int) { *x = 5 } }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    with h = H { h.set({ m }) };
    *w
}
