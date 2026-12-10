// corpus.md §5.O.5 A-migrate-terminal-clause-no-resume ✅ As R-migrate-terminal-clause-resume with a `terminal` clause that migrates and resumes nothing: `park` is no migration point

// `die` moves the task, then halts: no body frame runs on the thread it moved to, so `s` may stay live across `park`.
//~ OUTCOME halt "abort"
//~ TRACE parked
effect Sk { linear op park() -> Unit; terminal op die() -> !; }
handler Sched[pr: Process] for Sk {
    linear park() cont k { resume k(()) }
    terminal die() { hop(); pr.abort() }
}
fn main[pr: Process]() -> Unit {
    with s = Sched[pr] {
        s.park();
        event("parked");
        s.die()
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
//| effect Sk { linear fn park(); terminal fn die() -> !; }
//| handler Sched for Sk with pr: Process {
//|     linear fn park() cont k { resume k(()) }
//|     terminal fn die() { hop(); pr.abort() }
//| }
//| fn main() with Process {
//|     with s = Sched {
//|         s.park();
//|         event("parked");
//|         s.die()
//|     }
//| }
//| fn hop() { with w = WorkStealing { w.readable() } }
