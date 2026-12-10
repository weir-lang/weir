// corpus.md §5.O.1 A-tail-clause-resume-no-edges ✅ R-Conform

// `finally[s] { s.kick(); drop_empty(self.q) }` with `tail kick() { let k = pop(self.q); resume k(()) }`: the parked body has no edge to an outer handler and no clause escapes one, so `kick` conforms (value (), trace resumed). A `tail` clause may resume a parked body whose edges to outer handlers, and those of the clauses it may re-enter, are empty (R-Conform).
//~ OUTCOME value ()
//~ TRACE resumed
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] { s.kick(); drop_empty(self.q) }
}
fn main() -> Unit {
    with s = Sched(queue()) { s.park(); event("resumed"); () }
}
