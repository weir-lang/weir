// corpus.md §5.S.3 R-loan-hand-call-result-path ❌ R-Loan: `clear(&mut (*r).o, q)` with `r = get(&mut s)` returning `&mut (*s).c` and `q` a payload binder of `match &s.c.o`
// A borrow a call returns lends a place below its argument's at a path the callee chose, so a field read through it has no known path (decision 1311): `(*r).o` is not `s.o`. Unchecked, `clear` reads `*q` after `N` is stored over its payload.
//~ ERROR R-Loan @13
//~ UNCHECKED violation shape
enum E: forget copy { V(Int), N }
struct T: forget { o: E, y: Int }
struct S: forget { c: T, d: Int }
fn get(s: &mut S) -> &mut T { &mut (*s).c }
fn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }
fn main() -> Int {
    let s = S { c: T { o: V(1), y: 2 }, d: 3 };
    let r = get(&mut s);
    match &s.c.o { V(q) => clear(&mut (*r).o, q), N => 0 }
}
