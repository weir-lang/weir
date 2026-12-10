// corpus.md §5.O.8 R-migrate-guard-raise-args ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Decision 12810: a `raise` op's arguments go to its clause, which runs at the `with` once the abort has unwound to it, so they are what the abort carries: here the `Rc` that `t.throw` raises, across a guard that moves the task through its own `WorkStealing`, and `C` hands it back on the new thread (migration monitor).
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
handler C for Throw<Rc[heap] Int> { raise throw(x: Rc[heap] Int) { x } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with t = C { t.throw(rc[al](7)) on_abort { shield { mv.readable() }; } };
    let v = *r;
    destroy[fr] r;
    v
} }
