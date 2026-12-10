// corpus.md §5.O.8 R-migrate-clause-abort-value-delta ❌ R-Migrate, R-Conform: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12814 (mutation pass of decisions 12810–12813): `H`'s clause guards its abort through its Δ_inst `e` with a guard that moves the task, which `H` cannot see the value of, so its `WithFacts` hand the hold to the `with`, which supplies `F`, aborting with an `Rc`: R-Migrate at the `with` (migration monitor). The guard's S edge escapes the `fallible` clause (R-Conform). (kills `src/check/handlers.rs:1407:51: delete ! in Checker<'p>::check_with`, decision 13674)
//~ ERROR R-Migrate @12
//~ ERROR R-Conform @10
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
effect Hx { fallible op go() -> Unit; }
handler H[e: E, mv: Io] for Hx shared { fallible go() { e.fail() on_abort { shield { mv.readable() }; } } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { with h = H[e, mv] { h.go() }; rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
