// corpus.md §5.O.1 R-tail-clause-resume-suspends ❌ R-Conform; Core W reports R-Bound

// A suspension in the resumed body captures the resuming frames, so the body's S edges to outer handlers (and those of the clauses it may re-enter) are the `resume`'s edges for R-Conform, R-FFI-Unwind and cleanup, but not for R-Loan, since the receiver loan goes with the body (decision 81). Here they escape the `tail` clause, whose perform site is under an `extern "C-unwind"` frame (§8.8). Foreign-unwind monitor. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. `tail` clause `kick` resumes a parked body that suspends on `n`: the S edge escapes the `tail` clause (R-Conform), whose perform site is under an `extern "C-unwind"` frame.
//~ ERROR R-Bound @22
//~ UNCHECKED violation foreign-unwind
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
effect Kick { tail op kick() -> Unit; }
effect Nap { linear op nap() -> Unit; }
handler N for Nap { linear nap() cont k { resume k(()) } }
handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
extern "C-unwind" fn call(f: fn() -> Int) -> Int { f() }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] {
        with p = Poker[s] { let f = || -> Int { p.kick(); 0 }; let r = call(f); () };
        drop_empty(self.q)
    }
}
fn main() -> Unit {
    with n = N {
        with s = Sched(queue()) { s.park(); event("resumed"); n.nap(); () }
    }
}
//| effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
//| effect Kick { tail op kick() -> Unit; }
//| effect Nap { linear op nap() -> Unit; }
//| handler N for Nap { linear nap() cont k { resume k(()) } }
//| handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
//| extern "C-unwind" fn call(f: fn() -> Int) -> Int { f() }
//| handler Sched(q: Queue[Unit, linear]) for Park {
//|     linear park() cont k { push(self.q, k) }
//|     tail kick() { let k = pop(self.q); resume k(()) }
//|     finally[s] {
//|         with p = Poker[s] { let f = || -> Int { p.kick(); 0 }; let r = call(f); () };
//|         drop_empty(self.q)
//|     }
//| }
//| fn main() -> Unit {
//|     with n = N {
//|         with s = Sched(queue()) { s.park(); event("resumed"); n.nap(); () }
//|     }
//| }
