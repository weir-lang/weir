// corpus.md §5.K.207 R-guard-fact-inner-guard-writes ❌ R-OverflowFact: the inner of two guards zeroes `d`, by which the outer one divides
// A guard further out runs on what the one inside it leaves known (R-OnAbort clause 7).
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Unit { with t = Catch { let d = 1; { { t.throw("x") } on_abort { d = 0; } } on_abort { let q = div_proved(10, d); () }; () } }
