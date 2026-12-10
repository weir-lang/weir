// corpus.md §5.O.1 A-linear-clause-resume-body-suspends ✅ R-Conform

// As A-linear-clause-resume-body-aborts with the resumed body suspending on an outer `linear` op `n.nap()` (value (), trace park, nap).
//~ OUTCOME value ()
//~ TRACE park, nap
effect Nap { linear op nap() -> Unit; }
handler N for Nap { linear nap() cont k { event("nap"); resume k(()) } }
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { event("park"); resume k(()) } }
fn main() -> Unit {
    with n = N { with p = P { p.park(); n.nap(); () } }
}
