// corpus.md §5.S.3 R-loan-result-pointing-into-itself ❌ R-Loan clause 32: `u.m`, `u` a call's result, is made to point at `u.n`, and the struct is then written whole through the `&mut` `u` was taken from
// `r.h` was read as pointing where `u.m` does, at an `Int` no `&mut H` points at (found by Breaker). Since decision 16910 the store itself is refused.
//~ ERROR R-Loan @16
//~ UNCHECKED violation noalias
struct H: forget { m: &mut Int, n: Int }
struct G: forget { h: &mut H }
fn id(g: &mut G) -> &mut G { g }
fn idh(h: &mut H) -> &mut H { h }
fn both(h: &mut H) -> Int { *h.m = 1; h.n = 5; *h.m }
fn main() -> Int {
    let i = 0;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    let r = id(&mut g);
    let u = idh(r.h);
    u.m = &mut u.n;
    both(r.h)
}
