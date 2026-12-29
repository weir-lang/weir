// corpus.md §5.S.4 R-loan-holder-reborrow-callee-write ❌ R-Loan: a reborrow `w = &*t.m` stored into `t.a` beside the `&mut` it is taken through, then `set(t.m)`: the call writes through its operand where `w` lends, so it ends `w`'s loan though only that operand's value holds it (R-Loan clause 15; decision 7204)
// Found by this round's generator family `reborrow_into_holder` (decision 7199's route through a call): accepted at the merged tip, which kept every loan the operand's own value holds as the handing check's, and the run reads `*t.a` after the write (frozen-referent). The direct write `*t.m = 5` is R-loan-received-mut-holder-write.
// Since decision 13430 the store makes `t` depend on itself (R-Escape clause 4), so the argument `t.m` reaches the loan the call ends and the report was at the call, as Rust's E0502 is. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn set(r: &mut Int) -> Unit { *r = 5 }
fn g(m: &mut Int) -> Int {
    let k = 1;
    let t = S { a: &k, m: m };
    let w = &*t.m;
    t.a = w;
    set(t.m);
    *t.a
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
