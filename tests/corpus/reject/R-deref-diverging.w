// corpus.md §5.M.1 R-deref-diverging ❌ W-Type

// Dereferencing a diverging non-place is reported once, as a non-place; `!` itself dereferences to `!`.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main[t: Throw]() -> Int { *t.throw("x") }
