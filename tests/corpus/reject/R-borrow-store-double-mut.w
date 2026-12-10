// corpus.md §5.K.7 R-borrow-store-double-mut ❌ R-Escape, R-Loan

// `w.m: &mut &mut S` reaches `p`, which now points at `t`: the store lands in `t` (borrow-liveness monitor). `w.m` reaches `p`, which now points at `t`: the store through `w.m.r` lands in `t`. Since decision 7194 that store, which re-points `t.r`, no longer ends `t`'s shared loan of `outer`, which only shared loans lend and so no write lands on, and `*t.r` is no R-Loan.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut &mut S }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let t = S { r: &outer };
    let p = &mut s;
    let w = W { m: &mut p };
    p = &mut t;
    { let inner = 1; w.m.r = &inner; () };
    *t.r
}
//| let w = W { m: &mut p }; p = &mut t;
//| { let inner = 1; w.m.r = &inner; () };
