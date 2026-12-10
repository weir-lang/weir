// corpus.md §5.O.7 A-migrate-callback-held-local ✅ As R-migrate-callback-held under `LocalExecutor` (policy `any`)

// the closure never moves the task, so `run` may hold its `Rc`. Value 1.
//~ OUTCOME value 1
fn run[al: Alloc, fr: Free](g: fn() -> Unit) -> Int { let r = rc[al](1); g() on_abort { destroy r }; let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { with io = LocalExecutor { run[al, fr](|| -> Unit { io.readable() }) } }
