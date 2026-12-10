// corpus.md §5.K.11 R-cont-handler-struct-arg ❌ R-ContCapture

// R-cont-handler-arg with `Keep(S { q: q, n: 1 })` (linear monitor). R-cont-handler-arg with the queue inside a struct literal: `Keep`'s field is not fresh, because its queue field already holds `k` (R-ContCapture).
//~ ERROR R-ContCapture @15
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
struct Tok: linear { n: Int }
struct S: destruct { q: Queue[Unit, once], n: Int } drop { drop_empty(self.q) }
effect Nop { tail op nop() -> Unit; }
handler Keep(mut s: S) for Nop {
    tail nop() { () }
    finally { let v = Tok { n: 1 }; let k = pop(self.s.q); resume k(()); discard v; let s = self.s; destroy s }
}
handler P for Park {
    once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); with h = Keep(S { q: q, n: 1 }) { h.nop() } }
}
fn main[t: Throw]() -> Int {
    with p = P { p.park(); if true { t.throw("x") } else { () } };
    0
}
