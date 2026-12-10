// corpus.md §5.S.2 R-loan-received-mut-moved-under-reborrow ❌ R-Loan: a function reborrows its `&mut Int` parameter shared, moves the parameter into a struct beside the reborrow, writes through the `&mut` copied back out and reads the reborrow (decision 7198)
// A use of `m` other than a read or a reborrow through it ends the reborrows taken through it (R-Loan clause 14), here `w = &*m`, though `m` is received and holds no loan of its own: what it points to is a stand-in (clause 11), every loan of which is taken through `m`. Without it the write through `r` landed nowhere (`s` holds `w`'s shared loan of that stand-in and no exclusive one) and `*s.a` read 5. The local form is the LoanAudit's p61 (decision 7181). Unchecked, frozen-referent reports `*s.a`.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn g(m: &mut Int) -> Int {
    let w = &*m;
    let s = S { a: w, m: m };
    let r = s.m;
    *r = 5;
    *s.a
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
