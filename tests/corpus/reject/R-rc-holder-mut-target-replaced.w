// corpus.md §5.S.6 R-rc-holder-mut-target-replaced ❌ R-Loan: `&**m` lends `*m`, the `Rc` an `&mut` parameter points to, which `replace(m, …)` ends (decision 7820)
// The holder is the target of an `&mut`: the loan lies on the parameter's referent, which the write through `m` lands on. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @9
//~ UNCHECKED violation object-liveness
fn f[al: Alloc[heap]](m: &mut Rc[heap] Int) -> Int {
    let s = &**m;
    let o = replace(m, rc[al](7));
    destroy[al] o;
    *s
}
fn main[al: Alloc[heap]]() -> Int {
    let c = rc[al](1);
    let v = f[al](&mut c);
    destroy[al] c;
    v
}
