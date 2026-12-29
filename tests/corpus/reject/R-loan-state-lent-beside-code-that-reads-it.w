// corpus.md §5.K.208 R-loan-state-lent-beside-code-that-reads-it ❌ R-Loan: a clause hands on a closure that reads `self.s` beside an `&mut` borrow of `self.s`
// Found by breaking the self-hosted check: with a mutant of `reaches` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
effect Go { tail op go() -> Int; }
fn both(f: fn() -> Int, p: &mut Int) -> Int { *p = 7; f() }
handler H(mut s: Int, mut t: Int) for Go { tail go() { both(|| -> Int { self.s }, &mut self.s) } }
fn main() -> Int { with h = H(3, 4) { h.go() } }
