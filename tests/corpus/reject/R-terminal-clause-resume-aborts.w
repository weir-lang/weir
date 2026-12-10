// corpus.md §5.O.1 R-terminal-clause-resume-aborts ❌ R-Conform; Core W reports R-Bound

// The same (as R-tail-clause-resume-aborts) in a `terminal` clause, which also runs on its perform site: the A edge of the body it resumes escapes it (§8.7). Terminal-return monitor. Variant R-terminal-clause-resume-aborts-tail. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. `terminal` clause `die` resumes a parked body that aborts to `t`: an A edge escapes the `terminal` clause (R-Conform).
//~ ERROR R-Bound @16
//~ UNCHECKED violation terminal-return
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; terminal op die() -> !; }
handler Sched[pr: Process, al: Alloc](mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    terminal die() { let k = pop(self.q); resume k(()); pr.abort() }
    finally[s] { s.die() }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main[pr: Process, al: Alloc]() -> Unit {
    with t = Catch {
        with s = Sched[pr, al](queue()) { s.park(); event("resumed"); go[t](1); () }
    }
}
//| handler Catch for Throw { raise throw(m: Str) { event("caught") } }
//| effect Park { linear op park() -> Unit; terminal op die() -> !; }
//| handler Sched[pr: Process](q: Queue[Unit, linear]) for Park {
//|     linear park() cont k { push(self.q, k) }
//|     terminal die() { let k = pop(self.q); resume k(()); pr.abort() }
//|     finally[s] { s.die() }
//| }
//| fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
//| fn main[pr: Process]() -> Unit {
//|     with t = Catch {
//|         with s = Sched[pr](queue()) { s.park(); event("resumed"); go[t](1); () }
//|     }
//| }
