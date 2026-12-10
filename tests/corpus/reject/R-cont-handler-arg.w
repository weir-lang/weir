// corpus.md §5.K.10 R-cont-handler-arg ❌ R-ContCapture

// The clause hands its continuation to a new `Keep` as state. `Keep`'s `finally` resumes it, but R-Edge there sees only `Keep`'s body, so its linear `v` is unguarded when the resumed body throws (linear monitor). `P`'s clause hands its continuation to a new `Keep` as handler state; `Keep`'s `finally` resumes it, but R-Edge there knows only `Keep`'s body, so `v` is unguarded when the resumed body throws (R-ContCapture: the value crossed a handler-argument boundary, so `Keep`'s field does not start fresh).
//~ ERROR R-ContCapture @14
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
struct Tok: linear { n: Int }
effect Nop { tail op nop() -> Unit; }
handler Keep(mut q: Queue[Unit, once]) for Nop {
    tail nop() { () }
    finally { let v = Tok { n: 1 }; let k = pop(self.q); resume k(()); discard v; drop_empty(self.q) }
}
handler P for Park {
    once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); with h = Keep(q) { h.nop() } }
}
fn main[t: Throw]() -> Int {
    with p = P { p.park(); if true { t.throw("x") } else { () } };
    0
}
//| once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); with h = Keep(q) { h.nop() } }
