// corpus.md §5.S.2 A-loan-received-mut-moved-after-reborrow ✅ value 5: R-loan-received-mut-moved-under-reborrow's neighbour, the reborrow read before the parameter is moved (decision 7198)
// `w` is dead when `m` is moved into `s`, so the move ends no loan anyone uses. Value 0 + 5.
//~ OUTCOME value 5
struct S2: forget { r: &mut Int }
fn g(m: &mut Int) -> Int {
    let w = &*m;
    let k = *w;
    let s = S2 { r: m };
    *s.r = 5;
    k +% *s.r
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
