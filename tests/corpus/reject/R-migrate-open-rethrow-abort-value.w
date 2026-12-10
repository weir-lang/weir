// corpus.md §5.O.8 R-migrate-open-rethrow-abort-value ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12814 (mutation pass of decisions 12810–12813): `go` hands its caller the hold of what an abort through `e` carries; the caller supplies `e2`, whose handler `Re` only aborts again through `e` (an open answer), so the value is one this code cannot see either, and it is refused at the call (migration monitor: `F`'s `Rc` reaches the outer `with`).
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
handler Re[e: E] for E { fallible fail() { e.fail() } }
fn go[e: E, mv: Io]() -> Unit { e.fail() on_abort { shield { mv.readable() }; } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { with e2 = Re[e] { go[e2, mv]() }; rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
