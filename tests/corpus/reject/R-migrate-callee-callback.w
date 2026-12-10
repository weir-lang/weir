// corpus.md §5.L.3 R-migrate-callee-callback ❌ R-Migrate, R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-callee-closure with callback parameter `g`: `fn h(g: fn(Unit) -> Int) -> Int { g(wait()) }` (migration monitor). Callback parameter `g` is live while its argument migrates the task; its captures are unknown here, so it is not portable. The call `h(...)` also migrates the task while `c` is live, so line 11 is a second R-Migrate.
//~ ERROR R-Bound @11
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn h[mv: Io](g: fn(Unit) -> Int) -> Int { g(wait[mv]()) }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let c = rc[alloc](1);
    let x = h[mv](|u: Unit| -> Int { *c });
    destroy c;
    x
} }
