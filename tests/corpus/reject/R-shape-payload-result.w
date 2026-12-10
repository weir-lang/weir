// corpus.md §5.T R-shape-payload-result ❌ R-Loan
// A function may return a borrow into its parameter's enum payload with no declared origins: the call ties the result to the variant node of what its argument points to (R-ShapeStable clause 7), so the caller's write ends it and the later use is R-Loan (decision 656; formerly also R-ShapeStable at the return).
//~ ERROR R-Loan @16
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn g(o: &mut Opt) -> &mut Int {
    match &mut *o {
        Full(p) => p,
        Empty => { *o = Full(0); match &mut *o { Full(q) => q, Empty => loop { () } } },
    }
}
fn main() -> Int {
    let e = Full(4);
    let p = g(&mut e);
    e = Empty;
    *p
}
