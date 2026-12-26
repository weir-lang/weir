// corpus.md §5.K.208 R-loan-state-matched-by-a-clause-that-goes-on ❌ R-Loan: `G`'s state borrows `e`, and a clause reads it in a `match` whose arms resume: the body writes `e` while `g` stands
// Found by breaking the self-hosted check: with a mutant of `ends` (frames.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @13
//~ UNCHECKED outcome
enum E: forget copy { Bp(&Int), I(Int) }
effect X { once op x() -> Int; }
handler G[al: Alloc](r: &E) for X shared {
    once x() cont k { match *self.r { Bp(p) => { let v = resume k(0); 0 }, I(n) => resume k(n) } }
}
fn main[al: Alloc]() -> Int {
    let e = I(0);
    let q = &e;
    with g = G[al](q) { e = I(0); 0 }
}
