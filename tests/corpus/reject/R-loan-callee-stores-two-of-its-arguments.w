// corpus.md §5.K.208 R-loan-callee-stores-two-of-its-arguments ❌ R-Loan: `put2` stores two borrows in the struct it is handed, and what the first lent is written afterwards
// Found by breaking the self-hosted check: with a mutant of `stores` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct R2: forget { p: &Int, q: &Int }
fn put2(r: &mut R2, p: &Int, q: &Int) -> Unit { r.p = p; r.q = q; }
fn main() -> Int {
    let x = 1; let y = 2; let z = 3;
    let r = R2 { p: &z, q: &z }; put2(&mut r, &x, &y); x = 9; *r.p
}
