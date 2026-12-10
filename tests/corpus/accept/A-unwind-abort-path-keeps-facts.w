// corpus.md §5.K.59 A-unwind-abort-path-keeps-facts ✅ R-OverflowFact: an abort to a `with` of the function brings it the facts at the abort: `x < 50u8` is still known after a `with` whose body may abort to it (decision 5017; was R-unwind-abort-path-no-facts ❌ R-OverflowFact)
// The abort path into the `with` keeps the facts at the abort point but those naming the locals it ends, so after the `with` the join of its two paths knows `x < 50u8` and `add_proved(x, 200u8)` is accepted. Value 210.
//~ OUTCOME value 210
handler Catch for Throw { raise throw(m: Str) { () } }
fn maybe[t: Throw]() -> Unit { t.throw("x") }
fn f(x: u8) -> u8 {
    if x < 50u8 {
        with c = Catch { maybe[c]() };
        add_proved(x, 200u8)
    } else { x }
}
fn main() -> u8 { f(10u8) }
