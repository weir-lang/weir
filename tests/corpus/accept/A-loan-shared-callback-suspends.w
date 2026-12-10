// corpus.md §5.L.5 A-loan-shared-callback-suspends ✅ R-Loan

// A `shared` runner's callback argument parks in a scheduler that does not re-enter it. As R-loan-callback-arg-suspends with a `shared` runner that holds no loan, and a scheduler that does not re-enter it.
//~ OUTCOME value ()
//~ TRACE back
effect Park { once op park() -> Unit; }
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner for Run shared { tail run(f: fn() -> Unit) { f() } }
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    with r = Runner {
        with s = Scheduler(queue()) { r.run(|| -> Unit { s.park(); event("back") }) }
    }
}
