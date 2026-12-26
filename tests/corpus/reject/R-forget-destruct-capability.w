// corpus.md §5.K.207 R-forget-destruct-capability ❌ R-Forget, R-Bound: the capability of a handler declared `destruct` is not forgotten, by the code that installs it or by a function that it is given to
// R-forget-destruct-handler (surface) in Core W, which the self-hosted check accepted.
//~ ERROR R-Forget @7
//~ ERROR R-Bound @8
//~ UNCHECKED outcome
effect E { tail op e() -> Unit; }
fn a() -> Unit { with h = Hold { forget h } }
fn main() -> Unit { a(); with h = Hold { b[h]() }; with h = Plain { b[h]() } }
fn b[h: E]() -> Unit { h.e(); forget h }
handler Hold for E destruct { tail e() { () } }
handler Plain for E { tail e() { () } }
