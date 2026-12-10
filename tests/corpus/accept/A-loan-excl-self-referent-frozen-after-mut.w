// corpus.md §5.K.192 A-loan-excl-self-referent-frozen-after-mut ✅ R-Loan: A-loan-excl-self-referent-other-field behind a first field `n` declared `mut`
// Decision 1920's survivor `p.name == f` → `!=` in `frozen_field`: the field it looks up is the one named. Under the mutant both `q` and `p` read `n`'s declaration (`mut`), so `*self.q` and `*self.p` were both `*self` at a path no loan knows, and the write through `p` met the loan of `(*self.q).x` (R-Loan @7). Value 3.
//~ OUTCOME value 3
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut n: Int, q: &P, mut p: &mut P) for G {
    tail go() { let r = &(*self.q).x; (*self.p).x = 5; *r }
}
fn main() -> Int {
    let s = P { x: 1, y: 2 };
    let t = P { x: 3, y: 4 };
    with g = H(0, &t, &mut s) { g.go() }
}
