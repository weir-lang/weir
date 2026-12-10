// corpus.md §5.K.12 R-migrate-later-argument ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `let c = rc(1); second(wait(), *c)`: `c` is read by a later argument after `wait` migrates (migration monitor). `c` is read by a later argument of the same call, after `wait` migrated the task: liveness is per operand, not per statement.
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn second(u: Unit, n: Int) -> Int { n }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { let c = rc[alloc](1); let v = second(wait[mv](), *c); destroy c; v } }
