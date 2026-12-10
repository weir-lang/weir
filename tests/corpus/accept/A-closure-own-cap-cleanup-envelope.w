// corpus.md §5.C A-closure-own-cap-cleanup-envelope ✅ R-Envelope: a closure's edges through its own capability parameters are not its edges as a callback, so a callee calling it as cleanup with a non-aborting handler supplied admits it
// `cleanup` calls `f` in an `on_abort` block, so its envelope excludes A; the closure's `ask` is `fallible` as declared, but `cleanup` supplies `One`, a `tail` handler, so the call there takes no A edge (decision 1020; R-Envelope before; value 7, trace `cleanup, fail`).
//~ OUTCOME value 7
//~ TRACE cleanup, fail
effect Ask { fallible op ask() -> Int; }
handler One for Ask { tail ask() { 1 } }
handler Catch for Throw { raise throw(m: Str) { event(m); 7 } }
fn cleanup[t: Throw](f: fn[a: Ask]() -> Int) -> Int {
    with h = One {
        t.throw("fail") on_abort { let n = f[h](); event("cleanup") }
    }
}
fn main() -> Int {
    with t = Catch { cleanup[t](fn[a: Ask] || -> Int { a.ask() }) }
}
