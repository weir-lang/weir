// corpus.md §5.O.1 R-tail-clause-resume-aborts-ffi ❌ R-Conform; Core W reports R-Bound

// As R-tail-clause-resume-aborts, with `kick` performed through `Poker` from a closure passed to `extern "C" fn call(f: fn() -> Int) -> Int`, so the resumed body's abort crosses the foreign frame (§8.8). Foreign-unwind monitor. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @22
//~ UNCHECKED violation foreign-unwind
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
effect Kick { tail op kick() -> Unit; }
handler Poker[s: Park] for Kick { tail kick() { s.kick() } }
extern "C" fn call(f: fn() -> Int) -> Int { f() }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] {
        with p = Poker[s] { let f = || -> Int { p.kick(); 0 }; let r = call(f); () };
        drop_empty(self.q)
    }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main() -> Unit {
    with t = Catch {
        with s = Sched(queue()) { s.park(); event("resumed"); go[t](1); () }
    }
}
