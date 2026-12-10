// corpus.md §5.O.1 R-tail-clause-resume-aborts ❌ R-Conform; Core W reports R-Bound

// A `tail` clause runs on its perform site, so the edges of a body it resumes escape it: `kick` resumes a parked body that aborts, and every perform of `kick` (here from drop glue, through `Poker`) is taken as edge-free (§8.6). Cleanup-escape monitor. Variants R-tail-clause-resume-aborts-finally, R-tail-clause-resume-aborts-guard, R-tail-clause-resume-aborts-ffi. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. `tail` clause `kick` resumes a parked body that aborts to `t`: the A edge escapes the `tail` clause (R-Conform), which drop glue performs as abort-free.
//~ ERROR R-Bound @19
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
effect Kick { tail op kick() -> Unit; }
handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] { with p = Poker[s] { let d = D {}; destroy[p] d }; drop_empty(self.q) }
}
struct D: destruct {} drop[p: Kick] { event("glue"); p.kick() }
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main() -> Unit {
    with t = Catch {
        with s = Sched(queue()) { s.park(); event("resumed"); go[t](1); () }
    }
}
//| handler Catch for Throw { raise throw(m: Str) { event("caught") } }
//| effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
//| effect Kick { tail op kick() -> Unit; }
//| handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
//| handler Sched(q: Queue[Unit, linear]) for Park {
//|     linear park() cont k { push(self.q, k) }
//|     tail kick() { let k = pop(self.q); resume k(()) }
//|     finally[s] { with p = Poker[s] { let d = D {}; destroy[p] d }; drop_empty(self.q) }
//| }
//| struct D: destruct {} drop[p: Kick] { event("glue"); p.kick() }
//| fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
//| fn main() -> Unit {
//|     with t = Catch {
//|         with s = Sched(queue()) { s.park(); event("resumed"); go[t](1); () }
//|     }
//| }
