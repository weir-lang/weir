// corpus.md §5.K.207 R-loan-reborrow-through-holder-root ❌ R-Loan: a reborrow through an `&mut` of a struct holds the struct's loan too, which `&v` ends
// `c` reaches `n` through `m`, so it ends with the loan `m` holds. (decision 16710).
//~ ERROR R-Loan @5
struct S: forget { r: &mut Int }
fn main() -> Int { let n = 7; let v = S { r: &mut n }; let m = &mut v; let c = &*m.r; &v; *c }
