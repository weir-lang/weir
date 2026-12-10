// corpus.md §5.O.8 R-migrate-clause-callback-abort-value ❌ R-Migrate, R-Conform: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12811: the guard that moves the task is in clause `run`, around a call of its callback argument `f`: what an abort out of the closure a perform supplies for `f` carries the clause cannot see, so `RM`'s signature at the `with` records that `run` moves its callback argument's abort, and the perform site judges its closure, which aborts through `e` with an `Rc`: R-Migrate at the perform (migration monitor).
// The guard's S edge escapes the `tail` clause (R-Conform). (kills `src/check/handlers.rs:1960:13: delete field aborts_args from struct WithFacts expression in Checker<'p>::check_handler_body`, decision 13674)
//~ ERROR R-Migrate @13
//~ ERROR R-Conform @11
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
effect Mv { tail op run(f: fn() -> Unit) -> Unit; }
handler RM[mv: Io] for Mv shared { tail run(f: fn() -> Unit) { f() on_abort { shield { mv.readable() }; } } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { with m = RM[mv] { m.run(|| -> Unit { e.fail() }) }; rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
