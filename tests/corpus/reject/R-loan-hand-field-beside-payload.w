// corpus.md §5.S.3 R-loan-hand-field-beside-payload ❌ R-Loan: `clear(&mut p.o, q)` with `q` a payload binder of `match &p.o`: the field's path covers the payload's
// The neighbour of A-loan-hand-disjoint-fields where the paths meet (decision 1310). Unchecked, `clear` sets `p.o` to `N` and reads `*q`, a borrow into its `V` payload.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }
fn main() -> Int {
    let p = P { o: V(1), d: 2 };
    match &p.o { V(q) => clear(&mut p.o, q), N => 0 }
}
