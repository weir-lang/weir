// corpus.md §5.K.13 R-migrate-later-operand ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `waitn() + *c` (migration monitor). The right operand reads `c` after the left one migrated the task.
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); let v = waitn[mv]() +% *c; destroy c; v } }
