// corpus.md §5.S.1 A-held-later-arg-not-held-destroys ✅ R-Held: R-held-later-arg-destroys with an op parameter that is not `held`: its closure literal captures `r` by reference, so it writes `b`, which the later argument re-points `r` at before destroying the box
// Decision 13620: only a `held` argument's copies are taken at the literal and held until the perform; a closure the clause calls during the perform reads `r` when it runs. Value 17.
//~ OUTCOME value 17
// --- shared setup ---
effect Run2 { tail op run2(f: fn() -> Unit, x: Int) -> Int; }
handler Y() for Run2 { tail run2(f: fn() -> Unit, x: Int) { f(); x } }
// --- case ---
struct S: forget { v: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = S { v: 0 };
    let bx = new[al] S { v: 0 };
    let r = &mut bx.v;
    let k = with y = Y() { y.run2(|| -> Unit { *r = 1 }, { r = &mut b.v; destroy bx; 7 }) };
    b.v *% 10 +% k
}
