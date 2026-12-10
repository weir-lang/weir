// corpus.md §5.K.196 A-mut-gate-variant-result-loan ✅ R-Loan: `Some<&mut P>(&mut v)` holds the loan of `v` it is given, at no path of its own, so `&mut r.x` and `&mut r.y` through its payload are disjoint places (value 7)
// (kills `src/check/expr.rs:951:29: replace && with || in Checker<'p>::check_expr_kind`, as of b3dd1345, under which the variant literal's result took a loan at an unknown path below `v`'s, and the two field borrows met: R-Loan)
//~ OUTCOME value 7
struct P: forget { x: Int, y: Int }
fn main() -> Int {
    let v = P { x: 1, y: 2 };
    let o = Some<&mut P>(&mut v);
    let n = match o {
        Some(r) => {
            let a = &mut r.x;
            let b = &mut r.y;
            *a = 3;
            *b = 4;
            0
        },
        None => 1,
    };
    n +% v.x +% v.y
}
