// corpus.md §5.O.2 R-resume-answer-store-for ❌ R-Store: R-resume-answer-store-referent with the store in a `for`
// A store an earlier iteration made in what `*self` reaches made the local pass for storage of `*self` at the head of the loop, where the last pass, the one that reports, judged it (R-Store clause 6, decision 16571).
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; }
handler H[al: Alloc](mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); let m = &mut *self.r; for zi9 in 0..1 { m.p = v; () }; v }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z }; for zi9 in 0..1 { { let z2 = 5; let o = with h = H[al](&mut hd) { h.go(); &z2 }; *o }; () };
    *hd.p
}
