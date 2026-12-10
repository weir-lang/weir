// corpus.md §5.S.3 R-loan-hand-through-borrow-overlap ❌ R-Loan: R-loan-hand-field-beside-payload with both places reached through one `&mut r`
// The loan both are taken through is left out of the comparison only where the places are apart (decision 1310). Unchecked, `clear` reads `*q` after `N` is stored over its payload.
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }
fn main() -> Int {
    let p = P { o: V(1), d: 2 };
    let r = &mut p;
    match &(*r).o { V(q) => clear(&mut (*r).o, q), N => 0 }
}
