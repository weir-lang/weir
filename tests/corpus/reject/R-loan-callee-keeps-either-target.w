// corpus.md §5.K.155 R-loan-callee-keeps-either-target ❌ R-Loan: `t` may point at `i3` or at `k`; `st` keeps `&(**q).x` of it in `p`, and the write through what `id` hands back ends that loan: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct T: forget { r: &Int, x: Int }
fn sw(a: &mut &mut T, q: &mut T) -> Unit { *a = q; }
fn st(a: &mut T, q: &mut &mut T) -> Unit { a.r = &(**q).x; }
fn id(a: &mut T) -> &mut T { a }
fn main() -> Int { let z = 7; let i3: T = T{r: &z, x: 1}; let k: T = T{r: &z, x: 2}; let p: T = T{r: &z, x: 2}; let c = z < 3;
let t: &mut T = &mut i3; if c { sw(&mut t, &mut k); } else { () };
st(&mut p, &mut t);
let u = id(&mut *t);
u.x = 5;
*p.r }
