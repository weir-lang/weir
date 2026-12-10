// corpus.md §5.S.4 R-loan-shared-ends-mut-holder-call-field ❌ R-Loan: `set(s.m); *s.a`: the holder's `&mut` field handed to a call: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H2, decision 7194; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p63-call-on-field. A-loan-shared-field-holder-call-field is the neighbour: the shared borrow of a distinct field.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let s = S { a: w, m: m };
    set(s.m);
    *s.a
}
