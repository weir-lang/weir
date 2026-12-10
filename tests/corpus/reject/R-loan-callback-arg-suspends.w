// corpus.md §5.L.5 R-loan-callback-arg-suspends ❌ R-Loan, R-NoReentry

// Exclusive `Runner` calls its callback argument under the loan, and the callback parks in `s = Scheduler[r]`, whose `finally` re-enters `r` (receiver-loan monitor). `Runner` is exclusive and calls its callback argument under the receiver loan; the callback parks in `s`, whose `finally` re-enters `r` through its Δ_inst.
//~ ERROR R-Loan @16
//~ ERROR R-NoReentry @16
//~ UNCHECKED violation receiver-loan
effect Park { once op park() -> Unit; }
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
handler Scheduler[rr: Run](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); rr.run(|| -> Unit { event("reenter") }); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    with r = Runner(0) {
        with s = Scheduler[r](queue()) { r.run(|| -> Unit { s.park() }) }
    }
}
//| handler Runner for Run { tail run(f: fn() -> Unit) { f() } }
//| with r = Runner { with s = Scheduler[r](queue()) { r.run(|| -> Unit { s.park() }) } }
