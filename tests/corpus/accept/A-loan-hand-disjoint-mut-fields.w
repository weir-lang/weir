// corpus.md §5.K.151 A-loan-hand-disjoint-mut-fields ✅ R-Loan: `swap(&mut p.a, &mut p.b)` hands two `&mut`s of disjoint fields of one local, every argument a writer
// A-loan-hand-disjoint-fields with both arguments writers: *Handing* compares the places the two borrows lend whenever some argument writes, not only beside a reader, and `a` and `b` are apart (decision 1540). Value 21. (kills `src/check/calls.rs` `delete !` in `Checker::handed`'s `places` condition, which compared places only when some argument wrote nothing)
//~ OUTCOME value 21
struct Pair: forget { a: Int, b: Int }
fn exchange(x: &mut Int, y: &mut Int) -> Unit { let t = *x; *x = *y; *y = t; }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    exchange(&mut p.a, &mut p.b);
    p.a *% 10 +% p.b
}
