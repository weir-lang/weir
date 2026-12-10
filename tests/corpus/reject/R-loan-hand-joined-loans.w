// corpus.md §5.S.3 R-loan-hand-joined-loans ❌ R-Loan: `clear(&mut (*cur).o, q)` with `cur` either `&mut s.c` or `&mut t` and `q` a payload binder of `match &s.c.o`
// A borrow holding two loans of its own lends one of their places, at a path neither alone gives (decision 1311): `(*cur).o` is not `s.o`. Unchecked, `clear` reads `*q` after `N` is stored over its payload.
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct T: forget { o: E, y: Int }
struct S: forget { c: T, d: Int }
fn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }
fn main() -> Int {
    let s = S { c: T { o: V(1), y: 2 }, d: 3 };
    let t = T { o: V(5), y: 6 };
    let k = 1;
    let cur = if k == 1 { &mut s.c } else { &mut t };
    match &s.c.o { V(q) => clear(&mut (*cur).o, q), N => 0 }
}
