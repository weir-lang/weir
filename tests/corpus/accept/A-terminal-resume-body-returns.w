// corpus.md §5.O.1 A-terminal-resume-body-returns ✅ a `terminal` clause resumes a body that returns (resume envelope: terminates)

// The neighbour of R-terminal-resume-body-loops: the resumed body returns, so `die` reaches `pr.abort()`.
//~ OUTCOME halt "abort"
//~ TRACE parked
effect Sk { linear op park() -> Unit; terminal op die() -> !; }
handler Sched[pr: Process, al: Alloc](mut q: Queue[Unit, linear]) for Sk {
    linear park() cont k { push(self.q, k) }
    terminal die() { let k = pop(self.q); resume k(()); pr.abort() }
    finally[s] { s.die() }
}
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Sched[pr, al](queue()) { s.park(); event("parked") }
}
