// corpus.md §5.K.34 A-held-canon-callback-stateless ✅ R-Canon clause 2: a stateless trait's canonical capability is `shared`, so its clause may be handed a callback whose code suspends; the `held` parameter keeps its call of `step` out of the frame graph
// `Sp`'s row names no effect, so `SpInt` and the trait bound are `shared` (decision 4450): there is no state a use could borrow, so no receiver loan for the callback to suspend under (R-Loan). `f` is `held`, so the closure's `step[y](…)` is no edge of R-FrameAlloc's frame graph and `step`, which suspends on its `r`, is on no frame cycle; the capability `h` of `with h = canon …` resolves to `Sp` for that. The task installs the `Ex2` it hands `step` itself, since it suspends on no handler outside it but its executor (R-Held clause 8; decision 12940, where it handed on `step`'s own `r`). R-held-canon-callback-loan is the twin with a trait row. Value 0. (kills the deleted `ExprKind::WithCanon { effect, .. }` arm of `call_graph`'s `effect_of`, src/check/index/callgraph.rs:269: R-FrameAlloc)
//~ OUTCOME value 0
effect Ex2 { once op run(g: fn() -> Unit) -> Unit; }
handler Ey for Ex2 { once run(g: fn() -> Unit) cont k { resume k(()) } }
effect Sp<Self_> { tail op spawn(__self: &Self_, f: held fn() -> Unit) -> Unit; }
handler SpInt for Sp<Int> { tail spawn(__self: &Int, f: fn() -> Unit) { () } }
canon Sp<Int> = SpInt;
fn step[r: Ex2](i: Int) -> Unit {
    r.run(|| -> Unit { () });
    let x = 1;
    with h = canon Sp<Int> { h.spawn(&x, || -> Unit { with y = Ey { step[y](i -% 1) } }) }
}
fn main() -> Int { 0 }
