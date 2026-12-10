// corpus.md §5.K.14 A-resume-loan-callback-suspends ✅ An exclusive clause's `resume` hands its receiver loan to the resumed body, so a callback the body calls may still suspend on an outer handler (`value ()`, trace `back`)

// (kills `src/check/handlers.rs:134:13: delete field s from struct Edges expression in Checker<'p>::check_resume`) An exclusive clause's `resume` hands its receiver loan to the resumed body, so a callback the body calls may still suspend on an outer handler (R-Envelope admits S at `resume`).
//~ OUTCOME value ()
//~ TRACE back
effect Park { once op park() -> Unit; }
effect Nap { once op nap() -> Unit; }
handler H for Nap { once nap() cont k { resume k(()) } }
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn h(g: fn() -> Unit) -> Unit { with p = H { p.nap(); g() } }
fn main() -> Unit {
    with s = Scheduler(queue()) { h(|| -> Unit { s.park(); event("back") }) }
}
//| effect Park { once op park() -> Unit; }
//| effect Nap { once op nap() -> Unit; }
//| handler H for Nap { once nap() cont k { resume k(()) } }
//| handler Scheduler(q: Queue[Unit, once]) for Park {
//|     once park() cont k { push(self.q, k) }
//|     finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
//| }
//| fn h(g: fn() -> Unit) -> Unit { with p = H { p.nap(); g() } }
//| fn main() -> Unit {
//|     with s = Scheduler(queue()) { h(|| -> Unit { s.park(); event("back") }) }
//| }
