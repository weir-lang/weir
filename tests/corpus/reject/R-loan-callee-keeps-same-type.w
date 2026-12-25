// corpus.md §5.K.155 R-loan-callee-keeps-same-type ❌ R-Loan: `go` keeps `&a.x` in `q.r`, both of one struct type, so each may point into the other; the write through `t` ends the loan `p` holds: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct T: forget { r: &Int, x: Int }
fn go(q: &mut T, a: &mut T) -> Unit { let e = &mut *a; q.r = &e.x; }
fn id(a: &mut T) -> &mut T { a }
fn main() -> Int { let z = 7; let i3: T = T{r: &z, x: 1}; let t: &mut T = &mut i3; let p: T = T{r: &z, x: 2};
go(&mut p, t);
t.x = 5;
*p.r }
