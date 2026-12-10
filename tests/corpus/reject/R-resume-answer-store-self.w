// corpus.md §5.O.2 R-resume-answer-store-self ❌ R-Store: a `linear` clause stores the value `resume k(())` returns, the `with` body's `&z2`, into `*self.r`, the caller's `hd`, which outlives `z2`
// Decision 3662 (hole, found by review during the R-Escape simplification attempt, decision 3660). A `resume`'s value is the answer, the `with` body's value here, but `check_resume` gave it the origins of its argument `()`, none, so `self.r.p = v` stored no borrow; it now borrows the answer node, and a borrow-carrying store rooted at `self` is R-Store (clause 2). `*hd.p` reads `z2` after its block ended. Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; }
handler H[al: Alloc](mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); self.r.p = v; v }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    { let z2 = 5; let o = with h = H[al](&mut hd) { h.go(); &z2 }; *o };
    *hd.p
}
