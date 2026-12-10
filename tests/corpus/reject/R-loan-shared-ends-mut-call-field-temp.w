// corpus.md §5.S.4 R-loan-shared-ends-mut-call-field-temp ❌ R-Loan: `set(S2 { r: m }.r)`: the `&mut` handed to a call as a field of a temporary: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p16-call-field-temp. A-loan-shared-after-mut-call-field-temp is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    set(S2 { r: m }.r);
    *w
}
