// corpus.md §5.L.5 A-migrate-resume-local ✅ R-Migrate

// R-migrate-resume under `LocalExecutor`.
//~ OUTCOME value ()
//~ TRACE after
effect Act { once op op() -> Unit; }
handler H[al: Alloc, fr: Free] for Act shared { once op() cont k { let r = rc[al](1); resume k(()) on_abort { destroy r }; let z = *r; destroy r; event("after") } }
fn main[al: Alloc, fr: Free]() -> Unit {
    with io = LocalExecutor { with c = H[al, fr] { c.op(); io.readable(); () } }
}
