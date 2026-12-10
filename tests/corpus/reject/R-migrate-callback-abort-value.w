// corpus.md §5.O.8 R-migrate-callback-abort-value ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12811: the guard that moves the task is in `run`, around a call of its callback `f`: what an abort out of the closure supplied for `f` carries only `run`'s caller sees, so `run`'s summary hands the hold there, where the closure aborts through `e` and `F` aborts with an `Rc`: R-Migrate at the call (migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
fn run[mv: Io](f: fn() -> Unit) -> Unit { f() on_abort { shield { mv.readable() }; } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { run[mv](|| -> Unit { e.fail() }); rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
} }
//| let r = with F { run(|| fail()); rc(0) };
