// corpus.md §5.K.72 R-closure-run-gone-cap ❌ W-Name, W-Type, R-Escape: a closure escaping `with e` is called by a guard's closure, which captures it but not `e`: the remapped site drops `e`, whose name then resolves to nothing
// Kills `src/check/eff.rs:2220:45: replace && with || in ClosureSite::remap`. The guard's closure does not see `e`, so it takes `e`'s instance and state nodes only as far as what it captures depends on them: one of the two, through `a`'s origins, and not the other. A capability binding stays only if both map (decision 753), so `e` is gone and `e.get()` in `a`'s body, run at its call inside the guard's closure, is W-Name; with `||` the half-mapped binding stayed. The `with`'s value is the closure itself, outside `F`'s answer type `Int` (W-Type), and depends on `e` (R-Escape).
//~ ERROR R-Escape @10
//~ ERROR W-Name @10
//~ ERROR W-Type @10
//~ ERROR R-Escape @11
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int {
    let a = with e = F { || -> Int { e.get() } };
    a() on_abort { let c = || -> Int { a() }; }
}
