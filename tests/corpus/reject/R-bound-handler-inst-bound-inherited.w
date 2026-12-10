// corpus.md §5.P R-bound-handler-inst-bound-inherited ❌ R-Migrate, R-Bound

// The earlier form of R-migrate-strict-handler-own-edge: `SW`'s clause `resume k(()); io.readable()` holds `io` across a `resume` that may migrate, so `SW`'s body instance needs `io: any`, `f`'s `with s = SW[io]` makes `f`'s bound inherit it, and `WorkStealing` is R-Bound at `f[io]()`. The silent clause-check memo, keyed by signatures, level and uid equalities, returned `SW`'s own check's facts (other uids) at `f`'s `with`, and the R-Bound was missed (decision 151 deletes the memo). `SW`'s clause holds `io` across a `resume` that may migrate, so its body instance needs `io: any`; `f` supplies its own `io` at the `with`, so `f`'s bound inherits `io: any`, and `WorkStealing` is R-Bound at `main`'s call. Decision 151: the silent clause-check memo handed `f`'s `with` the facts of `SW`'s own check (same signatures and level, other uids), and this R-Bound was missed.
//~ ERROR R-Migrate @7
//~ ERROR R-Bound @8
handler SW[io: Io, al: Alloc] for Io shared strict { once readable() cont k { resume k(()); io.readable() } }
fn f[io: Io, al: Alloc, fr: Free]() -> Unit { with s = SW[io, al] { let r = rc[al](1); s.readable() on_abort { destroy r }; let y = *r; destroy r; () } }
fn main[al: Alloc, fr: Free]() -> Unit { with io = WorkStealing { f[io, al, fr]() } }
