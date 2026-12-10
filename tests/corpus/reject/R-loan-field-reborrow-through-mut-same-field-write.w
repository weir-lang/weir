// corpus.md §5.S.2 R-loan-field-reborrow-through-mut-same-field-write ❌ R-Loan: A-loan-field-reborrow-through-mut-other-field-write's neighbour, the write through `m` to the field `w` borrows (decision 7351)
// `z = &*w` borrows `p.a`, the place of `w`'s own shared loan, and the write to `(*m).a` lands there: it ends `z`'s loan (R-Loan clause 15), so the read `*z` after it is R-Loan. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct P: forget copy { a: Int, b: Int }
fn main() -> Int {
    let p = P { a: 1, b: 2 };
    let m = &mut p;
    let w = &(*m).a;
    let z = &*w;
    (*m).a = 5;
    *z
}
