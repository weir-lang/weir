// corpus.md §5.K.13 R-migrate-with-body ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `with h = H(waitn()) { *c }` (migration monitor). The `with` body reads `c` after a handler argument migrated the task.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
effect Nop { tail op nop() -> Unit; }
handler H(n: Int) for Nop { tail nop() { () } }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); let v = with h = H(waitn[mv]()) { *c }; destroy c; v } }
