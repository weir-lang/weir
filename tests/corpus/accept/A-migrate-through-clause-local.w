// corpus.md §5.L.5 A-migrate-through-clause-local ✅ R-Migrate

// R-migrate-through-clause under `LocalExecutor`. As R-migrate-through-clause under `LocalExecutor` (policy `any`): nothing migrates.
//~ OUTCOME value ()
//~ TRACE done
effect Act { once op op() -> Unit; }
handler H[io: Io] for Act shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = LocalExecutor {
        with c = H[io] { let r = rc[alloc](5); c.op() on_abort { destroy r }; let y = *r; destroy r; event("done") }
    }
}
