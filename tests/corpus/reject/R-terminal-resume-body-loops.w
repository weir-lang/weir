// corpus.md §5.O.1 R-terminal-resume-body-loops ❌ R-Bound (a `terminal` clause resumes a body that loops)

// `die` resumes the parked body before `pr.abort()`, so the body's `loop {}` runs under the `terminal` clause. The body instance infers that a resumed body never diverges (the resume envelope); this `with`'s body may (R-Bound at the `with`). Before decision 264 `resume` carried the body's edges, not its divergence. Unchecked, the run exhausts its fuel.
//~ ERROR R-Bound @13
//~ UNCHECKED inconclusive fuel
effect Sk { linear op park() -> Unit; terminal op die() -> !; }
handler Sched[pr: Process, al: Alloc](mut q: Queue[Unit, linear]) for Sk {
    linear park() cont k { push(self.q, k) }
    terminal die() { let k = pop(self.q); resume k(()); pr.abort() }
    finally[s] { s.die() }
}
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Sched[pr, al](queue()) { s.park(); loop {} }
}
