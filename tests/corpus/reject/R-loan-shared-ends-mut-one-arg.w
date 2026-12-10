// corpus.md §5.S.4 R-loan-shared-ends-mut-one-arg ❌ R-Loan: `f(S { a: w, m: m })`: one argument both writer (`*s.m = 5`) and reader (`*s.a`) in the callee: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H3, decision 7196; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p58-one-value-aliasing-mut-shared. A-loan-shared-field-one-arg is the neighbour: the shared borrow of a distinct field.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn f(s: S) -> Int { *s.m = 5; *s.a }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    f(S { a: w, m: m })
}
