// corpus.md §5.K.208 A-loan-callee-writes-the-field-not-lent ✅ R-Loan: `poke` writes one field of what it is handed, while the other is lent (value 2)
// Found by breaking the self-hosted check: with a mutant of `writes` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 2
struct W: forget { a: Int, b: Int }
fn poke(x: &mut W) -> Unit { x.a = 5; }
fn main() -> Int { let x = W { a: 1, b: 2 }; let q = &x.b; poke(&mut x); *q }
