// corpus.md §5.C A-migrate-resume-pin-callback-same-thread ✅ R-migrate-resume-pin-callback's neighbour: the callback suspends on a `LocalExecutor`, which never moves the task
// Decision 3042. The pin forbids migration, not suspension: the closure suspends on a same-thread executor, so `Hold`'s clause returns from `resume` on the thread it was entered on.
//~ OUTCOME value 0
effect P { once op p() -> Unit; }
handler Hold[al: Alloc, fr: Free] for P shared { once p() cont k { let r = rc[al](1); resume k(()) on_abort { destroy r }; let x = *r; destroy r; () } }
fn inner(f: fn() -> Unit) -> Unit { f() }
fn direct[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); g() } }
fn callee[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); inner(g) } }
fn main[al: Alloc, fr: Free]() -> Int {
    with io = LocalExecutor {
        direct[al, fr](|| -> Unit { io.readable() });
        callee[al, fr](|| -> Unit { io.readable() })
    };
    0
}
