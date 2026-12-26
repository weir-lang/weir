// corpus.md §5.K.207 R-guard-fact-outer-guard ❌ R-Envelope: the outer of two guards divides by `d`, which is zero where the callback aborts; the inner one leaves it so
// A guard further out runs on what the one inside it leaves known (R-OnAbort clause 7).
//~ ERROR R-Envelope @7
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn helper(g: fn() -> Unit) -> Unit { let d = 1; { { d = 0; g() } on_abort { event("i") } } on_abort { let q = div_proved(10, d); () }; () }
fn main() -> Unit { with t = Catch { helper(|| -> Unit { t.throw("x") }) } }
