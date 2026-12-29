// corpus.md §5.K.208 R-loan-replace-leaves-the-loan-of-the-other-field ❌ R-Loan: `replace` gives `s.r` another loan and `s.q` still holds the one of `a`
// Found by breaking the self-hosted check: with a mutant of `Lending::sole` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct S: forget { r: &Int, q: &Int }
fn main() -> Int { let a = 1; let b = 2; let s = S { r: &a, q: &a }; let old = replace(&mut s.r, &b); let t = *old; a = 5; t +% *s.q }
