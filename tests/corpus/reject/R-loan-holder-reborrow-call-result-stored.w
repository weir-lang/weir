// corpus.md §5.S.4 R-loan-holder-reborrow-call-result-stored ❌ R-Loan: as R-loan-holder-reborrow-call-result, the reborrow stored in the holder beside its `&mut` (`t.a = w`) and the callee's `pick` reborrowing (`&mut **b`): the call handed the holder whole ends the loan the holder holds (R-Loan clause 15; decision 14890)
// The review of round r12553's HolderLoan stream found it open at its base and tip (spikes/r12553-holderloan/review/h/pick.w); accepted at e14b091f4, frozen-referent. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn fset(t: &mut S) -> Unit { *(*t).m = 5 }
fn pick(b: &mut &mut Int) -> &mut Int { &mut **b }
fn g(m: &mut Int) -> Int {
    let u = pick(&mut m);
    let k = 1;
    let t = S { a: &k, m: u };
    let w = &*t.m;
    t.a = w;
    fset(&mut t);
    *t.a
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
