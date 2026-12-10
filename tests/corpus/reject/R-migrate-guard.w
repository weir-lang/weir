// corpus.md §5.K.13 R-migrate-guard ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `wait() on_abort { let n = *c; () }`: the guard's names are live during the guarded expression. No monitor: the guard never runs.
//~ ERROR R-Migrate @7
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); wait[mv]() on_abort { let n = *c; () }; destroy c; 0 } }
