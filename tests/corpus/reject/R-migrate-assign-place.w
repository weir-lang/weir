// corpus.md §5.K.13 R-migrate-assign-place ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `s.n = waitn()` with `s: S` and `S` `affine`: the place is evaluated after the right-hand side (migration monitor). The place `s.n` is evaluated after the right-hand side migrated the task, so `s` is live across it.
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn waitn[mv: Io]() -> Int { wait[mv](); 0 }
struct S: forget affine { n: Int }
fn main() -> Int { with mv = WorkStealing { let s = S { n: 0 }; s.n = waitn[mv](); 0 } }
