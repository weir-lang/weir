// corpus.md §5.S.2 R-loan-received-mut-holder-write ❌ R-Loan: a struct holds a function's `&mut Int` parameter and a shared reborrow of what it points to; a write through the held `&mut` ends the reborrow (decision 7199)
// The write through `t.m` is reached through `w`'s shared loan, held in `t`, and through no exclusive loan here: the `&mut` is the caller's, its place a stand-in (R-Loan clause 11). A write lands nowhere only shared loans lend (W-Type clause 15, decision 7194), but a stand-in an `&mut` from outside points to is lent by no loan here and is where it lands, so `w`'s loan ends and the read through `t.a` is R-Loan. The local form (`m = &mut n` in `main`) was R-Loan already: `m`'s exclusive loan lends `n`. Unchecked, frozen-referent reports `*t.a`. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn g(m: &mut Int) -> Int {
    let k = 1;
    let t = S { a: &k, m: m };
    let w = &*t.m;
    t.a = w;
    *t.m = 5;
    *t.a
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
