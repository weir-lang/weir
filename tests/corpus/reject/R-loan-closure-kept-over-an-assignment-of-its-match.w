// corpus.md §5.K.208 R-loan-closure-kept-over-an-assignment-of-its-match ❌ R-Loan: `v5` reads the payload that the match lent, and the enum is assigned another variant before `v5` is called
// Found by breaking the self-hosted check: with a mutant of `turned` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
struct W: forget { a: Int, b: Int }
enum O: forget { Has(W), Ref2(&Int), No }
fn rm(x: &mut W) -> &Int { &x.a }
fn run(f: fn() -> Int) -> Int { 0}
fn main() -> Int {
    let v2 = W { a: 3, b: 4 };
    let v3 = Ref2(rm(&mut v2));
    match & v3 { Has(v4) => { let v5 = || -> Int { (*v4).b }; v3 = No; let v7 = W { a: 4, b: run(v5) };}, Ref2(u4) => {}, No => () }; 0}
