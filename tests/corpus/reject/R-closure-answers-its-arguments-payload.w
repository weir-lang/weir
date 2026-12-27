// corpus.md §5.K.208 R-closure-answers-its-arguments-payload ❌ R-Loan: A-closure-answers-its-arguments-payload's neighbour: the variant changes while the answered borrow is live
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum O: forget copy { N, S(Int) }
fn main() -> Int {
    let z = 7;
    let f = |p: &O| -> &Int { match &*p { S(x) => x, N => &z } };
    let o = S(3);
    let a = f(&o);
    o = N;
    *a
}
