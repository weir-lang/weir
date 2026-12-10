// corpus.md §5.O.1 R-tail-clause-resume-aborts-finally ❌ R-Bound

// As R-tail-clause-resume-aborts, with a `once` `park` whose clause throws after parking (so `finally` runs as cleanup) and `finally[s] { s.kick(); drop_empty(self.q) }`: the resumed body's throw unwinds `finally` with `self.q` owned. The edges escaping `kick` are caused by the resume envelope and by `t.throw` in the re-entered `park`; inference narrows all of them (decision 126), so the `with` is R-Bound twice: `Catch` supplied for `t`, and a body that throws past it outside the resume envelope (it was R-Conform in `kick` while inference tried one step at a time). Linear monitor.
//~ ERROR R-Bound @15
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park() -> Unit; tail op kick() -> Unit; }
handler Sched[t: Throw](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k); t.throw("clause") }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] { s.kick(); drop_empty(self.q) }
}
fn main() -> Unit {
    with t = Catch {
        with s = Sched[t](queue()) { s.park(); t.throw("body"); () }
    }
}
