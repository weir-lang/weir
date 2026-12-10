// corpus.md §5.C R-closure-captured-cap-cleanup-envelope ❌ R-Envelope: a closure aborting through a capability it captures takes that A edge as a callback, which a callee running it as cleanup excludes
// As A-closure-own-cap-cleanup-envelope, but the closure asks `main`'s `Fails`, which aborts out of `cleanup`'s `on_abort` block (cleanup-escape monitor; decision 1020's boundary).
//~ ERROR R-Envelope @15
//~ UNCHECKED violation cleanup-escape
effect Ask { fallible op ask() -> Int; }
handler One for Ask { tail ask() { 1 } }
handler Fails for Ask { fallible ask() { abort(0) } }
handler Catch for Throw { raise throw(m: Str) { event(m); 7 } }
fn cleanup[t: Throw](f: fn[a: Ask]() -> Int) -> Int {
    with h = One {
        t.throw("fail") on_abort { let n = f[h](); event("cleanup") }
    }
}
fn main() -> Int {
    with t = Catch { with x = Fails { cleanup[t](fn[a: Ask] || -> Int { x.ask() }) } }
}
