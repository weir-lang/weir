// corpus.md §5.S.4 R-loan-shared-ends-mut-call-block-field ❌ R-Loan: `set({ m })` with `m = &mut s.x` under `w = &s`: a field's `&mut` handed through a block: `w = &s`, taken while `m` holds `&mut s.x`, ends that `&mut` (clause 14), so `{ m }` uses an ended loan (hole H1, decision 7195; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p49-call-block-operand-field. A-loan-shared-field-call-block-field is the neighbour: the shared borrow of a distinct field.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
fn set(q: &mut Int) -> Unit { *q = 5 }
fn main() -> Int {
    let s = P { x: 0, y: 0 };
    let m = &mut s.x;
    let w = &s;
    set({ m });
    (*w).x
}
