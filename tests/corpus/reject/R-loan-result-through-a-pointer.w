// corpus.md §5.S.3 R-loan-result-through-a-pointer ❌ R-Loan clause 30: `q = getw(&mut r)` holds a loan of the local `r`, and points some unknown steps below what `r` does, so `q.a` is not `r.a`: it meets `r.w`
// Before decision 16442 `q` was read as pointing where `r` does, and native code took the two for distinct (found by Breaker).
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
struct T: forget { a: Int, b: Int }
struct S: forget { v: T, w: T }
fn getw(s: &mut &mut S) -> &mut T { &mut s.w }
fn both(x: &mut Int, y: &mut T) -> Int { *x = 1; y.a = 5; *x }
fn main() -> Int {
    let s = S { v: T { a: 1, b: 2 }, w: T { a: 3, b: 4 } };
    let r = &mut s;
    let q = getw(&mut r);
    both(&mut q.a, &mut r.w)
}
