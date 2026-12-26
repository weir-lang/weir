// corpus.md §5.K.207 R-guard-fact-callee-writes ❌ R-OverflowFact: a function zeroes `d` by a borrow and then aborts, and the guard around the call divides by it
// The callee's writes come before its abort.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn foo[t: Throw](p: &mut Int) -> Unit { *p = 0; t.throw("x") }
fn main() -> Unit { with t = Catch { let d = 1; { foo[t](&mut d) } on_abort { let q = div_proved(10, d); () } } }
