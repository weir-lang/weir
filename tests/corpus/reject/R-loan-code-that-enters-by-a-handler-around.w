// corpus.md §5.K.208 R-loan-code-that-enters-by-a-handler-around ❌ R-Loan: a closure performs on `o`, whose clause performs on `i`, whose state borrows `n`: it is handed on beside a borrow of `n`
// Found by breaking the self-hosted check: with a mutant of `made` (origin.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect In { tail op inc() -> Int; }
effect Ou { tail op out() -> Int; }
handler Hi(mut s: &mut Int) for In { tail inc() { *self.s = *self.s +% 1; *self.s } }
handler Ho[i: In] for Ou { tail out() { i.inc() } }
fn both(f: fn() -> Int, p: &Int) -> Int { f() +% *p }
fn main() -> Int { let n = 1; with i = Hi(&mut n) { with o = Ho[i] { let g = || -> Int { o.out() }; both(g, &n) } } }
