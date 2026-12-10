// corpus.md §5.K.151 R-closure-cap-param-token-hold-handed ❌ R-Migrate: a closure handed on as a callback holds its capability parameter `e`'s token across `e`'s own migration
// Only a function's own capability parameters hand that hold to the caller (`holds_tokens`, decision 1500); a closure's are no parameter of the unit, and a closure handed on is called where nothing sees its body, so the hold is R-Migrate at the literal (decision 1540). Static only: `call` supplies the non-migrating `Inline`. (kills `src/check/edges.rs` `replace && with ||` in `Checker::defer_token_hold`'s `param && quiet`, which deferred the closure's hold to a summary that drops it)
//~ ERROR R-Migrate @8
effect Exec { linear op pause() -> Unit; }
handler Inline(mut n: Int) for Exec { linear pause() cont k { self.n = self.n +% 1; resume k(()) } }
fn call(f: fn[e: Exec]() -> Unit) -> Unit { with ex = Inline(0) { f[ex]() } }
fn outer() -> Unit {
    call(fn[e: Exec] || -> Unit { e.pause(); e.pause(); event("g") });
    event("outer")
}
fn main() -> Int {
    outer();
    0
}
