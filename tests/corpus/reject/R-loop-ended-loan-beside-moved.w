// corpus.md §5.K.47 R-loop-ended-loan-beside-moved ❌ R-Loan: `t` depends on a loan a write ended and on a moved value: the ended loan is the cause, after a loop whose passes were undone as before it
// (kills `src/check/expr.rs:1590:44: replace < with ==` and `… with >` in `Checker<'p>::check_loop`) The first loop makes the generation of `&x`'s loan before `p` is declared, so the dependency walk meets `p` first; only the record of the write that ended the loan, which the second loop's undone pass must keep, makes the loan the cause (`lost_loan`). Static only.
//~ ERROR R-Loan @18
struct P: forget { v: Int }
struct Two: forget { a: &Int, b: &P }
fn main() -> Int {
    let x = 1;
    let rx = &x;
    for i in 0..2 { () };
    let p = P { v: 2 };
    let t = Two { a: rx, b: &p };
    x = 3;
    let q = p;
    let y = 0;
    let z = 0;
    let r = &y;
    for i in 0..2 { r = &z; };
    let u = t;
    *r +% q.v
}
