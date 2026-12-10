// corpus.md §5.K.13 R-migrate-later-field ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `P { u: wait(), n: *c }`: a later field reads `c` after `wait` migrated the task (migration monitor).
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
struct P: forget { u: Unit, n: Int }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); let p = P { u: wait[mv](), n: *c }; destroy c; p.n } }
