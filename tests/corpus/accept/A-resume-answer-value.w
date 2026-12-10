// corpus.md §5.O.2 A-resume-answer-value ✅ R-resume-answer-store-self's neighbour: the clause reads the answer, holds it in a clause local and returns it as its value, the `with`'s
// Decision 3662. The answer node outlives the clause and the handler's state, so the clause's value may borrow it (R-HandOut clause 2): `o` is `&z2`, read inside its block. Value 6.
//~ OUTCOME value 6
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; }
handler H[al: Alloc](mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); let l = Hd { p: v }; let n = *l.p +% *self.r.p; l.p }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    let a = { let z2 = 5; let o = with h = H[al](&mut hd) { h.go(); &z2 }; *o };
    a +% *hd.p
}
