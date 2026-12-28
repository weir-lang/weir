// corpus.md §5.K.33 R-loan-result-pointer-own-part ❌ R-Loan: `h` is made to point at its own `n`, then used whole: through a call's result, behind the pointer of what is lent, two pointers deep, or in what a closure writes
// The use reaches `h.n` beside the loan `h` holds of it, so it ends that loan, though it goes through it or hands it on (R-Loan clause 15, decision 16297). Since decision 16910 the store itself is refused where a holder reaches the pointer it went through (R-Loan clause 32).
//~ ERROR R-Loan @21
//~ ERROR R-Loan @28
//~ ERROR R-Loan @36
//~ ERROR R-Loan @43
//~ ERROR R-Loan @50
//~ UNCHECKED violation noalias
struct H: forget { m: &mut Int, n: Int }
struct G: forget { h: &mut H }
struct Z: forget { g: &mut G }
fn id(g: &mut G) -> &mut G { g }
fn both(h: &mut H) -> Int { *h.m = 1; h.n = 5; *h.m }
fn bothg(g: &mut G) -> Int { both(&mut *g.h) }
fn bothz(z: &mut Z) -> Int { bothg(&mut *z.g) }
fn main() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    let r = id(&mut g);
    r.h.m = &mut r.h.n;
    both(r.h)
}
fn behind() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    g.h.m = &mut g.h.n;
    bothg(&mut g)
}
fn reborrowed() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let r = &mut h;
    r.m = &mut r.n;
    both(&mut *r)
}
fn deep() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    let z = Z { g: &mut g };
    z.g.h.m = &mut z.g.h.n;
    bothz(&mut z)
}
fn called() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    g.h.m = &mut g.h.n;
    let f = || -> Int { bothg(&mut g) };
    f()
}
