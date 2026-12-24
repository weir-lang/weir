// corpus.md §5.K.34 R-closure-repoint-op-result ❌ R-Loan: the capture is re-pointed to what an op returns of the `&mut` it is handed
//~ ERROR R-Loan @12
// However the `&mut` reaches the capture, the item writes it: `&mut b`.
//~ UNCHECKED violation frozen-referent
effect G { tail op pick(m: keep &mut Int) -> &mut Int; }
handler GH for G { tail pick(m: &mut Int) { m } }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    with g = GH {
        let f = || -> Int { let s = &b; *r = 5; *s };
        r = g.pick(&mut b);
        ap(f)
    }
}
