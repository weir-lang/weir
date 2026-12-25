// corpus.md §5.S.3 R-loan-result-of-result-field ❌ R-Loan clause 30: `q.a` of `q = getw(r)` lies some unknown steps past `r`, so it says nothing against `r.w`, which holds it
// Found by Breaker: `q`'s path read as `r`'s, `q.a` as `r.a`, and native code took the two for distinct (decision 16442).
//~ ERROR R-Loan @14
//~ UNCHECKED violation noalias
struct T: forget { a: Int, b: Int }
struct S: forget { v: T, w: T, k: Int }
fn id(s: &mut S) -> &mut S { s }
fn getw(s: &mut S) -> &mut T { &mut s.w }
fn both(x: &mut Int, y: &mut T) -> Int { *x = 1; y.a = 5; *x }
fn main() -> Int {
    let s = S { v: T { a: 1, b: 2 }, w: T { a: 3, b: 4 }, k: 9 };
    let r = id(&mut s);
    let q = getw(r);
    both(&mut q.a, &mut r.w)
}
