// corpus.md §5.L.5 R-migrate-through-clause ❌ R-Migrate

// `H` is not `strict`, but its `once` clause suspends on `WorkStealing` while `k` holds the body, so `c.op()` migrates `r` (migration monitor). `H` is not `strict`, but its suspending clause suspends on `WorkStealing` while `k` holds the body: `c.op()` migrates the task with `r` (`H`'s signature records it).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect Act { once op op() -> Unit; }
handler H[io: Io] for Act shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing {
        with c = H[io] { let r = rc[alloc](5); c.op() on_abort { destroy r }; let y = *r; destroy r; () }
    }
}
//| handler H[io: Io]: shared for Act { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
//| with io = WorkStealing { with c = H[io] { let r = rc[alloc](5); c.op() on_abort { destroy r }; let y = *r; destroy r; () } }
