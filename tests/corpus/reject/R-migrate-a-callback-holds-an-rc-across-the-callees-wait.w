// corpus.md §5.K.208 R-migrate-a-callback-holds-an-rc-across-the-callees-wait ❌ R-Migrate, R-Bound, W-ExplicitDrop: `h` waits before it calls `g`, whose capture `c` is an `Rc`: the suspension of `h` holds it
// Found by breaking the self-hosted check: with a mutant of `Judge::holds` (migrate.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @10
//~ ERROR R-Bound @11
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn h[mv: Io](g: fn(Unit) -> Int) -> Int { g(wait[mv]()) }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let c = rc[alloc](1);
    let x = h[mv](|u: Unit| -> Int { *c });
    x
} }
