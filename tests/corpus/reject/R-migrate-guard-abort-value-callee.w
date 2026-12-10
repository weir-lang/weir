// corpus.md §5.O.8 R-migrate-guard-abort-value-callee ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12810: the guard that moves the task is in `go`, which aborts through its parameter `e`: what that abort carries is the value of the `with` it reaches, which `go` cannot see, so `go`'s summary hands the hold to its caller, where `F` aborts with an `Rc`: R-Migrate at the call (migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
fn go[e: E, mv: Io]() -> Unit { e.fail() on_abort { shield { mv.readable() }; } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { go[e, mv](); rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
