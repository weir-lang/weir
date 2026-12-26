// corpus.md §5.K.208 R-linear-clause-that-drops-its-continuation ❌ R-Linear: the clause of `y` neither resumes nor cancels `k`; what the `with` it might be installed by answers is not known, so its `()` is no fault of type
// Found by breaking the self-hosted check: with a mutant of `answers` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @6
//~ UNCHECKED outcome
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k {} }
fn main() -> Int { 0 }
