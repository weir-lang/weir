// corpus.md §5.K.207 R-fact-past-with-guard-writes ❌ R-OverflowFact: a guard zeroes `d` as an abort to the `with` around it runs it, and what follows the `with` divides by it
// What holds past a `with` is what each abort to it leaves known, its guards run.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Unit { let d = 1; with t = Catch { { t.throw("x") } on_abort { d = 0; } }; let q = div_proved(10, d); () }
