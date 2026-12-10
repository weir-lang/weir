// corpus.md §5.K.72 A-closure-run-shadowed-capture ✅ W-Name: a guard's closure calls `a`, whose body names `x: Int`, where the guard binds `x: Bool`: the remapped site keeps `a`'s `x` (value 0)
// Kills `src/check/eff.rs:2240:30: delete ! in ClosureSite::remap`. The guard's closure captures `a` and both `x`s; `a`'s site, remapped into it, binds `x` to the copy of `main`'s, so its body run at the call inside the closure reads an `Int`. Keeping only the gone names' bindings, the body's `x` fell through to the closure's innermost binding of it, the guard's `Bool` (W-Type). `a()` aborts through `F`, and the guard runs.
//~ OUTCOME value 0
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int {
    with e = F {
        let x = 1;
        let a = || -> Int { e.get() +% x };
        a() on_abort { let x = true; let b = || -> Int { a() }; }
    }
}
