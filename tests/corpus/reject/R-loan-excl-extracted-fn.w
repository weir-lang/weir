// corpus.md §5.S.2 R-loan-excl-extracted-fn ❌ R-Loan `f(&mut p, &p)` with `f` writing through the first and reading the second (finding 12, extracted case)
// The same aliasing as R-loan-excl-falsefriend moved into a callee: handing an `&mut` together with a borrow of what it writes is R-Loan at the call (Handing), where it was R-Spawn about a cross-thread child (decision 644). Static only.
//~ ERROR R-Loan @11
struct Pair: forget { a: Int, b: Int }
fn f(a: &mut Pair, b: &Pair) -> Int {
    a.b = 5;
    b.b
}
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    f(&mut p, &p)
}
