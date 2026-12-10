// corpus.md §5.K.10 R-cont-op-arg ❌ R-ContCapture

// `P`'s clause hands its continuation to `Keep` through an op argument; `Keep`'s `finally` resumes it after `Catch`'s `with` has ended, so the body's throw targets an inactive handler (ambient monitor). `P`'s clause hands its continuation to `Keep` through an op argument; `Keep`'s `finally` resumes it after `c`'s `with` has ended (R-ContCapture: a continuation that crossed an op is foreign to `Keep`).
//~ ERROR R-ContCapture @10
//~ UNCHECKED violation ambient
effect Park { once op park() -> Unit; }
effect Give { tail op give(q: Queue[Unit, once]) -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler Keep(mut q: Queue[Unit, once]) for Give {
    tail give(x: Queue[Unit, once]) { let k = pop(x); push(self.q, k); drop_empty(x) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
handler P[g: Give] for Park {
    once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); g.give(q) }
}
fn main() -> Int {
    with g = Keep(queue()) {
        with c = Catch { with p = P[g] { p.park(); event("resumed"); if true { c.throw("x") } else { () } } }
    };
    0
}
//| effect Give { tail op give(q: Queue[Unit, once]) -> Unit; }
//| once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); g.give(q) }
