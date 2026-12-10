// corpus.md §5.K R-shape-result-payload-two-hops-written ❌ R-Loan: as A-shape-result-payload-two-hops, but the caller writes `*q = Empty` while the result is live. The result holds two top loans, `&mut q` and `&d`, so its own loan refines the exclusive one and covers `e`, which `q` points to (decision 7354's `result_sources`): the write ends it, and `*r` is R-Loan. Formerly R-Escape: the result depends on the variant node of `e` the call tied it to, which the write retires (decision 7363)
//~ ERROR R-Loan @17
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn get(p: &mut &mut Opt, d: &Int) -> &Int {
    match &**p {
        Full(x) => x,
        Empty => d,
    }
}
fn main() -> Int {
    let e = Full(4);
    let d = 0;
    let q = &mut e;
    let r = get(&mut q, &d);
    *q = Empty;
    *r
}
