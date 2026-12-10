// corpus.md §5.K.59 R-unwind-abort-path-own-facts ❌ R-OverflowFact: an abort to a `with` brings the facts at the abort, not those before the `with`: `x = 60u8` before the abort, so `x < 50u8` is not known after it
// The body assigns `x` then may abort to the `with`; the abort path's facts know `x = 60u8`, the normal path's too, so neither keeps `x < 50u8` and `add_proved(x, 200u8)` is refused. No monitor: the unchecked run adds 60 and 200 (decision 5017).
//~ ERROR R-OverflowFact @9
handler Catch for Throw { raise throw(m: Str) { () } }
fn maybe[t: Throw]() -> Unit { t.throw("x") }
fn f(x: u8) -> u8 {
    if x < 50u8 {
        with c = Catch { x = 60u8; maybe[c]() };
        add_proved(x, 200u8)
    } else { x }
}
fn main() -> u8 { f(10u8) }
