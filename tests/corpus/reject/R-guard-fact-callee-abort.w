// corpus.md §5.K.207 R-guard-fact-callee-abort ❌ R-OverflowFact: a guard divides by `d`, which the guarded expression zeroes before it calls a function that aborts
// A guard is judged where each abort it runs at finds it (R-OnAbort clause 7), a callee's as the code's own. The self-hosted checker judged the guard of a call by the facts before it alone.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn foo[t: Throw]() -> Unit { t.throw("x") }
fn main() -> Unit { with t = Catch { let d = 1; { d = 0; foo[t]() } on_abort { let q = div_proved(10, d); () }; () } }
