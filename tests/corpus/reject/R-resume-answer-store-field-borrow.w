// corpus.md §5.O.2 R-resume-answer-store-field-borrow ❌ R-Store, R-HandOut: a `linear` clause stores `self.r.p`, what a field borrows, through the value `resume k(())` returns
// Decision 3662. The answer node may gain only loans and shapes (`gain_origins`); `self.r.p` carries `*self` alone, no loan, so the judgment must look at each origin, not at whether one is a loan.
// Decision 7805: each clause's value `&mut *self.r` reborrows through the state's `&mut` and so borrows the state, which the `with`'s value outlives: R-HandOut at both clauses.
//~ ERROR R-Store @10
//~ ERROR R-HandOut @10
//~ ERROR R-HandOut @11
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; once op fix() -> Unit; }
handler H[al: Alloc](n: Int, mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); v.p = self.r.p; &mut *self.r }
    once fix() cont k { cancel k; &mut *self.r }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    let hd2 = Hd { p: &z };
    let o = with h = H[al](4, &mut hd) { h.go(); &mut hd2 };
    *hd2.p
}
