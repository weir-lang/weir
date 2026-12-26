// corpus.md §5.K.207 R-residual-installed-clause-diverges ❌ R-Residual: a handler whose clause may diverge is installed under a limit that excludes `diverge`, and nothing performs on it: an installed handler is charged by its clauses all the same
// Found among generated programs, beside the self-hosted check.
//~ ERROR R-Residual @8
//~ UNCHECKED outcome
effect E { tail op ping() -> Unit; }
handler D for E { tail ping() { loop {} } }
limit L = ground {};
fn a() -> Int within L { with d = D { () }; 0 }
fn main() -> Int { a() }
