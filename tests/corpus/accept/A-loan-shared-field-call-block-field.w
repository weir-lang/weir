// corpus.md §5.S.4 A-loan-shared-field-call-block-field ✅ value 0: R-loan-shared-ends-mut-call-block-field's neighbour, the shared borrow of a distinct field (decision 7200)
// Differs from R-loan-shared-ends-mut-call-block-field in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
struct P: forget { x: Int, y: Int }
fn set(q: &mut Int) -> Unit { *q = 5 }
fn main() -> Int {
    let s = P { x: 0, y: 0 };
    let m = &mut s.x;
    let w = &s.y;
    set({ m });
    *w
}
