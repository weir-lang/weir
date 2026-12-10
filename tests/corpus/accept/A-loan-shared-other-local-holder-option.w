// corpus.md §5.S.4 A-loan-shared-other-local-holder-option ✅ value 1: R-loan-shared-ends-mut-holder-option's neighbour, the shared borrow of another local `k` (decision 7200)
// Differs from R-loan-shared-ends-mut-holder-option in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 1
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let n = 0;
    let k = 1;
    let m = &mut n;
    let w = &k;
    let o = Some<S>(S { a: w, m: m });
    match o { Some(s) => { *s.m = 5; *s.a }, None => 0 }
}
