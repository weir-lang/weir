// corpus.md §5.K.68 A-with-escape-per-op-kernel ✅ R-Edge: `h.a()` runs `a`'s clause, which aborts nowhere; `b`'s clause throws through `t`, but only where `b` runs, so no abort crosses the live `x`
// Decision 747 (run-order S6): a `tail`/`fallible`/`terminal` clause runs on its perform site, so its escapes are taken there, per op (`CapInfo::escapes`), not at the `with`. Before it the model took `b`'s throw at the `with`, from the arrival of `h.a()`'s abort point, and both `KW.check` (W-ExplicitDrop at the `with`: the throw would cross `x`) and `check₂` (an escape through `t` with `x` owned) rejected what weir accepts.
//~ OUTCOME value 1
//~ TRACE d
struct L: destruct {} drop { event("d") }
effect Dec { fallible op a() -> Int; fallible op b() -> Int; }
handler D[t: Throw] for Dec {
    fallible a() { 1 }
    fallible b() { t.throw("b") }
}
fn main[t: Throw]() -> Int {
    let x = L {};
    let v = with h = D[t] { h.a() };
    destroy x;
    v
}
