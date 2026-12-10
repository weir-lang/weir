// corpus.md §5.P.1 R-bound-migrates-through-clause ❌ R-Bound

// R-migrate-through-clause-callee with the bound declared: `pub fn work[c: Act any]() -> Unit { let r = rc[al](5); c.op(); let y = *r; destroy r; () }`, supplied `H[io]` under `WorkStealing`. `H` is not `strict`, but its `once` clause suspends on `io` while `k` holds the body, so `H` migrates the task and does not satisfy `any`. Migration monitor (§8.12). As R-migrate-through-clause-callee with `pub fn work[c: Act any]`: `H`'s clause suspends on `WorkStealing` while `k` holds the body, so `H` migrates the task and does not satisfy `any`; unchecked, `r` is read on another thread.
//~ ERROR R-Bound @10
//~ UNCHECKED violation migration
effect Act { once op op() -> Unit; }
handler H[io: Io] for Act shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
pub fn work[c: Act any, al: Alloc, fr: Free]() -> Unit { let r = rc[al](5); c.op() on_abort { destroy r }; let y = *r; destroy r; () }
fn main[al: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing { with c = H[io] { work[c, al, fr]() } }
}
