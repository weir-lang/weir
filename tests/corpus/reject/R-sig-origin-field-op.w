// corpus.md §5.D.1 R-sig-origin-field-op ❌ R-Loan: R-sig-origin-field-storage where an op declares the field, performed in a clause on what its state's `&mut` points to (decision 16734)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
effect Get { tail op get(p: &P) -> &{p.x} Int; }
handler Hg for Get { tail get(p: &P) { &p.x } }
effect Go { tail op go() -> Int; }
handler H(mut p: &mut P) for Go {
    tail go() {
        with g = Hg {
            let r = g.get(&*self.p); self.p.x = 5; *r
        }
    }
}
fn main() -> Int { let w = P { x: 1, y: 2 }; with h = H(&mut w) { h.go() } }
