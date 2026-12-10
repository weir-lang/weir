// corpus.md §5.D.1 R-name-region-param-like-param ❌ R-Home, W-Name: a region parameter and a parameter of one signature are spelled apart
// A call reads its callee's regions by spelling (R-Home clause 6), so `a: region` and the owner parameter `a` are one binder to the call and two to the body, which kept them apart: the call fixed `a` to both `q` and `b` (R-Home at the call, still reported: a wrong rejection of a body that accepts any `x`). A region parameter binds in the values' namespace, so it is a parameter declared twice (core.md W-Name clause 1, decision 695).
//~ ERROR W-Name @5
//~ ERROR R-Home @10
fn f<a: region>(x: Ref[a] Int, a: &Arena) -> Ref[a] Int { alloc_ref(*a, *x) }
fn main[al: Alloc]() -> Int {
    let b = arena[al]();
    let q = arena[al]();
    let xr = alloc_ref(q, 2);
    let r = f(xr, &b);
    *r
}
//~ UNCHECKED violation region-identity
