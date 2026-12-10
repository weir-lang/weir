// corpus.md §5.K.12 R-migrate-callee-installs ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `fn wait() -> Unit { shield { mv.readable() } }` and `let c = rc[alloc](1); wait(); *c`: no S edge leaves `wait`, but the migration moves `main`'s frame (migration monitor). `wait` installs a `strict` executor itself, so no S edge leaves it; the migration still moves `main`'s frame, which holds `c`.
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); wait[mv](); let x = *c; destroy c; x } }
