// corpus.md §5.K.207 R-loan-closure-writes-other-field ❌ R-Loan: a call of a closure that writes a field of `m` ends a borrow of another
// The closure captured `m` whole, and a call of it uses what it captured. (decision 16723).
//~ ERROR R-Loan @5
struct P: forget { a: Int, b: Int }
fn main() -> Int { let m = P { a: 1, b: 2 }; let w = &m.a; let g = || -> Unit { m.b = 5 }; g(); *w }
