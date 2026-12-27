// corpus.md §5.D.1 R-loan-received-mut-beside ❌ R-Loan: a received holder stores a shared borrow taken through its `&mut`, then writes through that, hands the two on, or performs on it: the `&mut` still points there, whatever else the holder holds (clauses 11, 15, 17; decision 16737)
// The write was looked for in the holder's other storage (its `Int`, a capability's state) and not where the shared loan lends. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct F: forget { p: &Int, w: &mut Int, n: Int }
struct S: forget { p: &Int, w: &mut Int }
effect Look { tail op look(b: &Int) -> &Int; }
handler L for Look { tail look(b: &Int) { b } }
fn both(x: &mut Int, y: &Int) -> Int { *x = 5; *y }
fn a(a: F) -> Int { a.p = &*a.w; *a.w = 5; *a.p }
fn b(a: S) -> Int { a.p = &*a.w; both(a.w, a.p) }
fn c[l: Look](a: S) -> Int { a.p = l.look(&*a.w); *a.w = 5; *a.p }
fn main() -> Int {
    let o = 41;
    let z = 0;
    let n = a(F { p: &z, w: &mut o, n: 3 }) +% b(S { p: &z, w: &mut o });
    with l = L { n +% c[l](S { p: &z, w: &mut o }) }
}
