// corpus.md §5.K.48 A-rt-callback-failsafe-panic ✅ R-Residual: a closure passed to a `realtime` function may panic through a capability whose clause row is inside the alias (value 2)
// (kills `src/check/calls.rs:2062:33: delete ! in Checker<'p>::callback_residual`) `RtFailsafe`'s clause row {Signal, Process} is inside `realtime`: no atom of the captured capability's row is outside, so `callback_residual` reports nothing.
//~ OUTCOME value 2
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main[at: Signal, pr: Process]() -> Int {
    let a: Int = 1;
    with p = RtFailsafe[at, pr] { render(&mut a, |x: Int| -> Int { if x < 0 { p.panic("negative") } else { x +% 1 } }) };
    a
}
