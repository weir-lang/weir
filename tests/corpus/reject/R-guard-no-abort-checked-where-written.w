// corpus.md §5.K.60 R-guard-no-abort-checked-where-written ❌ R-OverflowFact: a guard around a call of a callback whose envelope excludes A is checked where it is written, on the facts before its expression
// The first guard's trial abort fails R-OverflowFact (`d == 0` at `g()`), so `helper`'s envelope for `g` excludes A (R-Envelope clause 9) and `main` passes a closure that does not abort. At the second call no callback may abort, so no trial runs and no abort crosses its guard: the guard is checked on the state before its expression (R-OnAbort clause 7), where `e == 0`. Running a trial there would let the guard run at `g()`, where `e == 1`, and hide the error (decision 721).
//~ ERROR R-OverflowFact @8
fn helper(g: fn() -> Unit) -> Unit {
    let d = 1;
    { d = 0; g() } on_abort { let q = div_proved(10, d); () };
    let e = 0;
    { e = 1; g() } on_abort { let q = div_proved(10, e); () };
    ()
}
fn main() -> Unit { helper(|| -> Unit { event("g") }) }
