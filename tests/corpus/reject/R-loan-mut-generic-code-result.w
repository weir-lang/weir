// corpus.md §5.S.4 R-loan-mut-generic-code-result ❌ R-Loan: `mk<&mut Pt>(&mut o)` beside `p = &o.x`, `mk<T>(x: T) -> Queue[Int, once]`: the result names no `T` but holds code, and a continuation in it may hold the `&mut`, so the call writes everything through it and ends `p`'s loan (decision 14534)
// The code-holding route of R-loan-mut-generic-id-handed, read from the signature alone: this `mk` forgets its `x` and answers an empty queue, so the run reads `*p` unharmed, a refusal on the safe side. Kernel W judged it accepted until `handsBack` took the result's code (`holdsCode`), as weir's `hands_back` does. Rust refuses `&mut o` beside a live `&o.x` (E0502).
//~ ERROR R-Loan @11
struct Pt: forget copy { x: Int, y: Int }
fn mk<T: forget>(x: T) -> Queue[Int, once] { forget x; queue() }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    let q = mk<&mut Pt>(&mut o);
    drop_empty(q);
    *p
}
