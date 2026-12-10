// corpus.md §5.S.2 R-escape-self-loan-store-homed ❌ R-Escape: `s.b = &s.a` into a homed holder `S[heap]`, then `destroy s` (decisions 10790, 12631)
// A store into a field of a homed local lands in the local's storage as into an unhomed one's (R-Store clause 1), so `s` depends on itself and its glue sees the loan. Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct S: destruct { a: Int, b: &Int, h: Box[home] P } drop { event("glue"); let _k = *self.b; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 0;
    let s: S[heap] = S { a: 1, b: &z, h: new[al] P { x: 1 } };
    s.b = &s.a;
    destroy s;
    1
}
