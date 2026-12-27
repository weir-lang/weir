// corpus.md §5.S.2 R-loan-lent-through-a-trait-clause ❌ R-Loan: a trait's clause answers with what a capability of its row lends, so the answer holds what that one's fields borrow after the canonical installation is over
// The self-hosted checker had a canonical handler lend nothing (decision 16614; the matrix rows handout-hsb-*). In `main` the `with` that lent it is over, and the local it borrows is written.
//~ ERROR R-Loan @18
//~ UNCHECKED violation frozen-referent
effect Src { tail op get() -> &Int; }
handler Of(b: &Int) for Src { tail get() { &*self.b } }
effect Next<Self_> { tail op next(__self: &mut Self_) -> Option<&Int> row { Src }; }
struct Cur: forget copy { i: Int }
handler NextCur[s: Src] for Next<Cur> { tail next(__self: &mut Cur) { __self.i = 1; Some<&Int>(s.get()) } }
canon Next<Cur> = NextCur;
fn main() -> Int {
    let x = 3;
    with h = Of(&x) {
        let c = Cur { i: 0 };
        let r = with n = canon Next<Cur>[h] { n.next(&mut c) };
        let m = &mut x;
        *m = 9;
        match r {
            Some(r) => *r,
            None => 0,
        }
    }
}
