// corpus.md §5.K.208 A-closure-answers-its-arguments-payload ✅ R-ShapeStable: a closure called by name answers a borrow into its argument's payload, read before the variant changes (value 3)
// The body runs at the call, on the argument's own storage (W-ClosureBorrow clause 4), so a later write of `o` ends the borrow there. The literal was R-ShapeStable, for a write no code outside it would see.
//~ OUTCOME value 3
enum O: forget copy { N, S(Int) }
fn main() -> Int {
    let z = 7;
    let f = |p: &O| -> &Int { match &*p { S(x) => x, N => &z } };
    let o = S(3);
    let a = f(&o);
    let v = *a;
    o = N;
    v
}
