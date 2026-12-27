// corpus.md §5.S.4 R-loan-operand-through-holder ❌ R-Loan: `bump(&mut p.a, &z.b)` writes `p.a` beside a borrow taken through `z = &p`, so it ends `z`'s loan, and `z.a` is read after it (decision 16730)
// The operand lends `z.b` alone, which the handing check keeps apart from `p.a`. `z`'s loan is only what that borrow was taken through, and nothing had ended it. Rust refuses the call (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Pair: forget { a: Int, b: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = 5 }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let z = &p;
    bump(&mut p.a, &z.b);
    z.a
}
