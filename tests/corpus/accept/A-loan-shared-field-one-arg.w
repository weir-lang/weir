// corpus.md §5.S.4 A-loan-shared-field-one-arg ✅ value 0: R-loan-shared-ends-mut-one-arg's neighbour, the shared borrow of a distinct field (decision 7200)
// Differs from R-loan-shared-ends-mut-one-arg in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
struct P: forget { x: Int, y: Int }
struct S: forget { a: &Int, m: &mut Int }
fn f(s: S) -> Int { *s.m = 5; *s.a }
fn main() -> Int {
    let n = P { x: 0, y: 0 };
    let m = &mut n.x;
    let w = &n.y;
    f(S { a: w, m: m })
}
