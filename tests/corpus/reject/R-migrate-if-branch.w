// corpus.md §5.K.13 R-migrate-if-branch ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `if waitb() { *c } else { 0 }` (migration monitor). A branch reads `c` after the condition migrated the task.
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
fn waitb[mv: Io]() -> Bool { wait[mv](); true }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); if waitb[mv]() { let v = *c; destroy c; v } else { destroy c; 0 } } }
