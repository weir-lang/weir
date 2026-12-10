// corpus.md §5.O.1 A-linear-clause-resume-body-aborts ✅ R-Conform

// `linear`, `once` and `raise` clauses run at the `with`'s delimiter: a body they resume takes the `with` body's own edges, already the `with`'s, which are not the clause's escaping edges. `linear park() cont k { resume k(()) }` and `once wait() cont k { let r = resume k(()); event("waited"); r }` resume a body that throws to `t` (value (), trace park, caught).
//~ OUTCOME value ()
//~ TRACE park, caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { linear op park() -> Unit; once op wait() -> Unit; }
handler P[al: Alloc] for Park {
    linear park() cont k { event("park"); resume k(()) }
    once wait() cont k { let r = resume k(()); event("waited"); r }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("body") } else { () } }
fn main[al: Alloc]() -> Unit {
    with t = Catch { with p = P[al] { p.park(); p.wait(); go[t](1); () } }
}
