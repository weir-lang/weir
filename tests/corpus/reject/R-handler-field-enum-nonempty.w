// corpus.md §5.T R-handler-field-enum-nonempty ❌ R-ContCapture
//~ ERROR R-ContCapture @14
//~ UNCHECKED violation linear
enum MaybeK: linear { Full(Cont[Unit, once]), Empty }
struct Tok: linear { n: Int }
effect Park { once op park() -> Unit; }
effect Nop { tail op nop() -> Unit; }
handler Keep(m: MaybeK) for Nop {
    tail nop() { () }
    finally { let v = Tok { n: 1 }; let m = self.m; match m { Full(k) => resume k(()), Empty => () }; discard v }
}
handler Stash for Park {
    once park() cont k {
        with h = Keep(Full(k)) { h.nop() }
    }
}
fn main[t: Throw]() -> Int {
    with p = Stash { p.park(); if true { t.throw("x") } else { () } };
    0
}
