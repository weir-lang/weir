// corpus.md §5.O.7 R-migrate-callback-held-installs ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-callback-held with `run(|| -> Unit { shield { mv.readable() } })`: no edge leaves the closure, and the task still moves (migration monitor).
//~ ERROR R-Migrate @7
//~ UNCHECKED violation migration
fn run[alloc: Alloc, fr: Free](g: fn() -> Unit) -> Int { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing { run[alloc, fr](|| -> Unit { shield { mv.readable() } }) } }
