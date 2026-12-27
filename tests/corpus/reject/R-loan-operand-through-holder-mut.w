// corpus.md §5.S.4 R-loan-operand-through-holder-mut ❌ R-Loan: R-loan-operand-through-holder with `z = &mut p`: the call writes `p.a` beside a borrow taken through `z`, so `z` no longer holds `p` alone, and writing through it after is refused (decision 16730)
// No monitor watches an `&mut` that lost its place. Rust refuses the call (E0499).
//~ ERROR R-Loan @10
struct Pair: forget { a: Int, b: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *y }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let z = &mut p;
    bump(&mut p.a, &z.b);
    z.a = 7;
    p.a
}
