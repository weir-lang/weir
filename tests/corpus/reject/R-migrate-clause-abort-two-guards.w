// corpus.md §5.O.8 R-migrate-clause-abort-two-guards ❌ R-Migrate, R-Bound, R-Conform: `H`'s clause guards its abort through `e` with two moving guards, of `mv` and of `mw`, so the hold it hands the `with` names both (decision 15210).

// The twin of R-migrate-clause-abort-value-delta whose abort hold's fact names two moves: the silent check's measure of the holds counts each entry and each of its causes. `mw`'s token, held in `H`'s state across `mv`'s suspension, is R-Bound at the supply of `mv`. (kills `src/check/handlers.rs:3298:47: replace + with - in Checker<'p>::quiet_sizes`, decision 15210)
//~ ERROR R-Bound @13
//~ ERROR R-Migrate @13
//~ ERROR R-Conform @11
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
effect Hx { fallible op go() -> Unit; }
handler H[e: E, mv: Io, mw: Io] for Hx shared { fallible go() { e.fail() on_abort { shield { mv.readable() }; shield { mw.readable() }; } } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { with h = H[e, mv, mv] { h.go() }; rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
