// corpus.md §5.K.11 R-cont-op-callback ❌ R-ContCapture

// `once park(f: fn(Queue[Unit, once]) -> Unit) cont k { let q: Queue[Unit, once] = queue(); push(q, k); f(q) }`: the body's callback parks `k` in another handler's state, whose `finally` resumes it after `Catch`'s `with` has ended (ambient monitor). A `fn` type reaches `Cont` through its parameters or its result. `P`'s clause hands its continuation to the body's callback, an op argument of type `fn(Queue) -> Unit`; the callback parks it in `H2`'s state, and `H2`'s `finally` resumes it after `Catch`'s `with` has ended (R-ContCapture: the queue `P` owns may not cross into the callback).
//~ ERROR R-ContCapture @15
//~ UNCHECKED violation ambient
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park(f: fn(Queue[Unit, once]) -> Unit) -> Unit; }
effect Sched { once op wait() -> Unit; }
handler P for Park {
    once park(f: fn(Queue[Unit, once]) -> Unit) cont k { let q: Queue[Unit, once] = queue(); push(q, k); f(q) }
}
handler H2(mut held: Queue[Unit, once]) for Sched {
    once wait() cont j {
        with c = Catch {
            with p = P { p.park(|q: Queue[Unit, once]| -> Unit { let k = pop(q); push(self.held, k); drop_empty(q) }); if true { c.throw("x") } else { () } }
        };
        resume j(())
    }
    finally { let k = pop(self.held); resume k(()); drop_empty(self.held) }
}
fn main() -> Int {
    with s = H2(queue()) { s.wait() };
    0
}
