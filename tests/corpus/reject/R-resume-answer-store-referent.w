// corpus.md §5.O.2 R-resume-answer-store-referent ❌ R-Store: R-resume-answer-store-self through `m = &mut *self.r`, a local copy of the field's borrow
// Decision 3662. `m.p = v` lands in what the fields borrow, `hd`, which may come to borrow only the clause's outer set (R-Store clause 6); the answer node lies outside the `with`, where nothing the handler knows need outlive it. Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; }
handler H[al: Alloc](mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); let m = &mut *self.r; m.p = v; v }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    { let z2 = 5; let o = with h = H[al](&mut hd) { h.go(); &z2 }; *o };
    *hd.p
}
