// corpus.md §5.S.6 R-rc-holder-mut-box-auto-replaced ❌ R-Loan: `&m.k` with `m: &mut Box[heap] Rc` auto-dereferences the `&mut`, the `Box` and the `Rc`, and lends `**m`, which `replace(&mut **m, …)` ends (decision 7824)
// The field read's walk passes a borrow, then a box, then the handle: each step keeps the holder's place. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
struct P: forget { k: Int }
fn f[al: Alloc[heap]](m: &mut Box[heap] Rc[heap] P) -> Int {
    let s = &m.k;
    let o = replace(&mut **m, rc[al](P { k: 7 }));
    destroy[al] o;
    *s
}
fn main[al: Alloc[heap]]() -> Int {
    let c = new[al] (rc[al](P { k: 1 }));
    let v = f[al](&mut c);
    destroy[al] c;
    v
}
