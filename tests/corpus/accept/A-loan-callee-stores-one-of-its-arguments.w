// corpus.md §5.K.208 A-loan-callee-stores-one-of-its-arguments ✅ R-Loan: `putq` stores its first borrow in the struct it is handed, and what the caller then writes is what the second lent (value 1)
// Found by breaking the self-hosted check: with a mutant of `learns` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 1
struct R2: forget { p: &Int, q: &Int }
fn putq(r: &mut R2, p: &Int, q: &Int) -> Unit { r.p = p; }
fn main() -> Int {
    let x = 1; let y = 2; let z = 3;
    let r = R2 { p: &z, q: &z }; putq(&mut r, &x, &y); y = 9; *r.p
}
