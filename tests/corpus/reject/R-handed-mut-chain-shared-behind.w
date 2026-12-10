// corpus.md §5.S.1 R-handed-mut-chain-shared-behind ❌ R-Loan `two(S { a: &mut o, b: &z }, &w)` with `o = &mut x`, `x = &w`

// Rejected since decision 644: `&mut x` ends the loan `&x` that `z` holds, so handing `&z` is a use of an ended loan (R-Loan, *Exclusivity*). Before: writing through `a` writes `x`, never `w`, so handing `&w` alongside is no race; the handing rule follows `&mut`s only (decision 150; kills `&&` → `||` in `value_writes`). Value 0. Writing through `a` writes `x` (which `Int` it points to), never `w`: the handing rule follows `&mut`s only, so handing `&w` alongside is no race (R-Spawn clause 15, decision 150).
//~ ERROR R-Loan @12
struct S: forget { a: &mut &mut &Int, b: &&&Int }
fn two(s: S, r: &Int) -> Unit { () }
fn main() -> Int {
    let w = 0;
    let x = &w;
    let z = &x;
    let o = &mut x;
    two(S { a: &mut o, b: &z }, &w);
    w
}
