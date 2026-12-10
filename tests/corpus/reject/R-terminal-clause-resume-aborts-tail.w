// corpus.md §5.O.1 R-terminal-clause-resume-aborts-tail ❌ R-Conform; Core W reports R-Bound

// The `terminal` clause of `Fail[p, pr]` performs `p.kick()`, a `tail` op whose clause (through `Poker`) resumes the parked body, which aborts through the `terminal` clause: R-Conform at `kick`. Terminal-return monitor. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. As R-terminal-clause-resume-aborts, with the resume in `tail` clause `kick`, which the `terminal` clause performs through `Poker` (R-Conform at `kick`).
//~ ERROR R-Bound @23
//~ UNCHECKED violation terminal-return
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
effect Kick { tail op kick() -> Unit; }
effect Die { terminal op die() -> !; }
handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
handler Fail[p: Kick, pr: Process] for Die { terminal die() { p.kick(); pr.abort() } }
handler Sched[pr: Process](mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] {
        with p = Poker[s] { with f = Fail[p, pr] { f.die() } };
        drop_empty(self.q)
    }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main[pr: Process]() -> Unit {
    with t = Catch {
        with s = Sched[pr](queue()) { s.park(); event("resumed"); go[t](1); () }
    }
}
