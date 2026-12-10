// corpus.md §5.S.3 R-loan-hand-whole-beside-field ❌ R-Loan: `clear_all(&mut p, q)` with `q` a payload binder of `match &p.o`: the whole local's empty path covers every field's
// Decision 1310's boundary: `&mut p` lends `p` whole. Unchecked, `clear_all` sets `(*p).o` to `N` and reads `*q`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn clear_all(p: &mut P, q: &Int) -> Int { (*p).o = N; *q }
fn main() -> Int {
    let p = P { o: V(1), d: 2 };
    match &p.o { V(q) => clear_all(&mut p, q), N => 0 }
}
