// corpus.md §5.O.1 R-tail-clause-resume-aborts-guard ❌ R-Conform; Core W reports R-Bound

// As R-tail-clause-resume-aborts, with `kick` performed through `Poker` from an `on_abort` block in `finally`: `with p = Poker[s] { with c = Catch { c.throw("inner") on_abort { p.kick() } } }`. Cleanup-escape monitor. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @21
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
effect Kick { tail op kick() -> Unit; }
handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] {
        with p = Poker[s] { with c = Catch { c.throw("inner") on_abort { p.kick() } } };
        drop_empty(self.q)
    }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main() -> Unit {
    with t = Catch {
        with s = Sched(queue()) { s.park(); event("resumed"); go[t](1); () }
    }
}
