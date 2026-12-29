// corpus.md §5.J R-spawn-child-calls-a-named-closure-by-an-exclusive-token ❌ R-Spawn: a `portable` closure calls another by its name and gives it a capability it captured, whose handler is exclusive
//~ ERROR R-Spawn @8
//~ UNCHECKED outcome
effect R { tail op get() -> Int; }
handler Ex(mut n: Int) for R { tail get() { self.n = self.n +% 1; self.n } }
fn sh(f: fn() -> Int portable) -> Int { f() }
fn main() -> Int {
    with c = Ex(0) { let g = fn[y: R] || -> Int { y.get() }; sh(|| -> Int { g[c]() }) }
}
