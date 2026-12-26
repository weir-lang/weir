// corpus.md §5.K.207 R-guard-fact-own-abort ❌ R-OverflowFact: a `fallible` clause zeroes `d` and aborts, and the guard around that divides by it
// The code's own `abort` crosses a guard as a callee's does.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Ask { fallible op ask() -> Int; }
handler A for Ask { fallible ask() { let d = 1; { d = 0; abort(()) } on_abort { let q = div_proved(10, d); () } } }
fn main() -> Unit { with t = A { let z = t.ask(); () } }
