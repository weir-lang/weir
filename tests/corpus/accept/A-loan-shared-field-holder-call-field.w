// corpus.md §5.S.4 A-loan-shared-field-holder-call-field ✅ value 0: R-loan-shared-ends-mut-holder-call-field's neighbour, the shared borrow of a distinct field (decision 7200)
// Differs from R-loan-shared-ends-mut-holder-call-field in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
struct P: forget { x: Int, y: Int }
struct S: forget { a: &Int, m: &mut Int }
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = P { x: 0, y: 0 };
    let m = &mut n.x;
    let w = &n.y;
    let s = S { a: w, m: m };
    set(s.m);
    *s.a
}
