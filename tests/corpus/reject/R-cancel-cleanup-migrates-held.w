// corpus.md §5.X.4 R-cancel-cleanup-migrates-held ❌ R-Bound
// Hole: `cancel k` had no edges, as if the cancelled body ran nothing, but its cleanup runs on the clause's frame. Here the guard suspends on `WorkStealing` under `shield`, which moves the task with the clause's frame and its `Rc`. `cancel` now takes `resume`'s edges without A: the clause needs a resume envelope that stays on one thread, which this body lacks (R-Bound at the `with`). Unchecked, the `Rc` is read on another thread.
//~ ERROR R-Bound @7
//~ UNCHECKED violation migration
effect Park { once op park() -> Unit; }
handler P[al: Alloc, fr: Free] for Park { once park() cont k { let r = rc[al](2); cancel k; let x = *r; destroy r; () } }
fn main[al: Alloc, fr: Free]() -> Unit { with io = WorkStealing { with p = P[al, fr] { p.park() on_abort { shield { io.readable() } }; () } } }
