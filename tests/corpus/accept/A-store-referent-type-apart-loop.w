// corpus.md §5.K.184 A-store-referent-type-apart-loop ✅ R-Store clause 4: two `&mut` parameters handed on together in a loop, neither of whose types can hold a borrow of the other, stay distinct storage
// `*p` gained the loan `&mut *c` at the first call, so the second handed `c` beside what reaches it: R-Loan.
//~ OUTCOME value 6
struct P: forget { src: &Bool, n: Int }
fn touch(p: &mut P, c: &mut Int) -> Unit { *c = *c +% (*p).n; }
fn go(p: &mut P, c: &mut Int) -> Unit {
    for i in 0..3 { touch(p, c); };
}
fn main() -> Int {
    let z = true;
    let c = 0;
    let p = P { src: &z, n: 2 };
    go(&mut p, &mut c);
    c
}
