// corpus.md §5.K.208 R-loan-op-stores-its-argument-in-another ❌ R-Loan: an op's clause stores its second argument in its first, and what the second lent is written afterwards
// Found by breaking the self-hosted check: with a mutant of `lands_in` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, k: Int }
effect L { tail op l(s: &mut S, p: keep &Int) -> Unit; }
handler Hl for L { tail l(s: &mut S, p: &Int) { s.p = p; } }
fn main() -> Int {
    let x = 1; let y = 2; let z = 3;
    let s = S { p: &y, k: 0 }; with h = Hl { h.l(&mut s, &x) }; x = 9; *s.p
}
