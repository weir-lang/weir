// corpus.md §5.T R-cont-op-param-enum ❌ R-ContCapture
//~ ERROR R-ContCapture @10
//~ UNCHECKED violation ambient
enum MaybeK: linear { Full(Cont[Unit, once]), Empty }
effect Park { once op park() -> Unit; }
effect Hand { tail op give(m: MaybeK) -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler Runner(mut q: Queue[Unit, once]) for Hand {
    tail give(m: MaybeK) {
        match m { Full(k) => push(self.q, k), Empty => () }
    }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
handler Parker[h: Hand] for Park {
    once park() cont k { h.give(Full(k)) }
}
fn main() -> Int {
    with h = Runner(queue()) {
        with c = Catch { with p = Parker[h] { p.park(); if true { c.throw("x") } else { () } } }
    };
    0
}
