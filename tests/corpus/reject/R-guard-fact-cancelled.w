// corpus.md §5.K.207 R-guard-fact-cancelled ❌ R-OverflowFact: the guard around a perform of a `once` op divides by `d`, zeroed before: the clause cancels the body
// Whether the handler of a parameter cancels is not known, so the guard is judged as if it did (R-OnAbort clause 7).
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Ask { once op ask() -> Int; }
handler A for Ask { once ask() cont k { cancel k } }
fn foo[t: Ask]() -> Unit { let d = 1; { d = 0; let z = t.ask(); () } on_abort { let q = div_proved(10, d); () }; () } 
fn main() -> Unit { with t = A { foo[t]() } }
