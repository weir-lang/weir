// corpus.md §5.K.72 R-closure-run-gone-name-shadowed ❌ W-Name, R-Escape: R-closure-run-dropped-name without recursion: `a`'s `y` ended with its block, and the guard binds a `y` of its own; `a`'s body run in the guard's closure resolves `y` to nothing, not to the guard's
// Kills `src/check/eff.rs:2243:56: delete ! in ClosureSite::remap`, which keeps visible only the names whose binding is gone: the body's `y` fell through to the guard's `let y = 2`, and the W-Name went. R-closure-run-dropped-name (§5.K.69) already makes that mutant loop (its `TIMEOUT`); here it terminates with a different (rule, line) set. `a` borrows `y` past its block (R-Escape).
//~ ERROR R-Escape @9
//~ ERROR W-Name @9
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int {
    with e = F {
        let a = { let y = 1; || -> Int { e.get() +% y } };
        a() on_abort { let y = 2; let b = || -> Int { a() }; }
    }
}
