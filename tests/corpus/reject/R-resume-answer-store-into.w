// corpus.md §5.O.2 R-resume-answer-store-into ❌ R-Store, R-HandOut: a `linear` clause stores `&self.n` through the value `resume k(())` returns, the `with` body's `&mut hd2`
// Decision 3662. With no origins, `v` reached no storage and `v.p = &self.n` landed nowhere; it now lands in the answer node, storage outside the `with` that may gain only loans and shapes, since nothing the handler knows need outlive it. `*hd2.p` reads the handler's state after the `with`. Object-liveness monitor.
// Decision 7805: each clause's value `&mut *self.r` reborrows through the state's `&mut` and so borrows the state, which the `with`'s value outlives: R-HandOut at both clauses.
//~ ERROR R-Store @11
//~ ERROR R-HandOut @11
//~ ERROR R-HandOut @12
//~ UNCHECKED violation object-liveness
struct Hd: forget { p: &Int }
effect E { linear op go() -> Unit; once op fix() -> Unit; }
handler H[al: Alloc](n: Int, mut r: &mut Hd) for E {
    linear go() cont k { let v = resume k(()); v.p = &self.n; &mut *self.r }
    once fix() cont k { cancel k; &mut *self.r }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    let hd2 = Hd { p: &z };
    let o = with h = H[al](4, &mut hd) { h.go(); &mut hd2 };
    *hd2.p
}
