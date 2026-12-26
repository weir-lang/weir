// corpus.md §5.K.207 R-fact-past-with-abort-through-inner-with ❌ R-OverflowFact: `d` is zeroed before an abort that leaves two `with`s, past the outer of which it divides
// The inner `with` has no path of its value, but the outer has one, by the abort.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Unit { let d = 1; with t = Catch { with u = Catch { d = 0; t.throw("x") } }; let q = div_proved(10, d); () }
