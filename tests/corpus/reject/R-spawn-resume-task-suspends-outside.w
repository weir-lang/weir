// corpus.md §5.K.60 R-spawn-resume-task-suspends-outside ❌ R-Held: a task of a handler with only `tail` clauses suspends on `io`, an outer handler that is not its executor (R-Held clause 8; decision 12940)
// Was the accept A-spawn-resume-task-suspends-outside (decision 721): the task `H`'s `finally` resumes suspends on `io`, outside the `with`, so the `resume` was a scheduling point of the `finally` though `H` has no `linear` or `once` clause. A task now suspends on no handler outside it but its executor, so no `finally` resuming one suspends on another handler. The `NurseryOn` child `finally` ran beside the loop was a vehicle and is gone.
//~ ERROR R-Held @22
effect Y { linear op y() -> Unit; }
handler G for Y shared { linear y() cont k { resume k(()) } }
effect T { tail op go(f: held fn() -> Unit) -> Unit; }
handler H(s: Slots[Unit, once]) for T shared strict cross {
    tail go(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with io = G {
        with h = H(slots[al]()) { h.go(|| -> Unit { io.y(); event("task") }) }
    };
    0
}
