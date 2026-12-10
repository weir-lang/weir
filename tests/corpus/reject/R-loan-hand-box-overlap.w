// corpus.md §5.S.3 R-loan-hand-box-overlap ❌ R-Loan: `clear_all(&mut *bx, q)` with `q` a payload binder of `match &(*bx).o`: the box's contents cover their fields
// The neighbour of A-loan-hand-box-fields where the paths meet (`*` covers `*.o`; decision 1310). Unchecked, `clear_all` reads `*q` after the payload is gone.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn clear_all(p: &mut P, q: &Int) -> Int { (*p).o = N; *q }
fn main[al: Alloc, fr: Free]() -> Int {
    let bx = new[al] P { o: V(1), d: 2 };
    let r = match &(*bx).o { V(q) => clear_all(&mut *bx, q), N => 0 };
    destroy[fr] bx;
    r
}
