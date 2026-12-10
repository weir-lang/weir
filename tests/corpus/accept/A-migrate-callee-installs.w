// corpus.md §5.K.12 A-migrate-callee-installs ✅ R-Migrate

// As R-migrate-callee-installs with `c` created after the call (`value 1`).
//~ OUTCOME value 1
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
fn main[al: Alloc, fr: Free]() -> Int { wait(); let c = rc[al](1); let v = *c; destroy c; v }
