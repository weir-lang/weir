// corpus.md §5.S.2 A-loan-field-reborrow-through-mut-other-field-write ✅ value 1: a shared borrow `w = &(*m).a` of one field through an `&mut`, reborrowed `z = &*w`, stays live across a write to the other field through `m` (found by mutation: `target_of`'s `mutable && …` → `||`, decision 7351)
// `w` holds its own shared loan of `p.a` and, beside it, `m`'s exclusive loan of `p`, which that loan is taken through. What `*w` lends is the place of its own loan, the one no other of its own loans is taken through (`target_of`, `direct_loan`): `p.a`. Only of an `&mut` do its exclusive own loans alone say where it points; with them alone kept for a shared borrow too, `z` borrowed `p` whole and the write to `(*m).b` ended it. As in Rust: the write meets neither `p.a` nor what lends it (R-Loan clause 14). Neighbour: R-loan-field-reborrow-through-mut-same-field-write.
//~ OUTCOME value 1
struct P: forget copy { a: Int, b: Int }
fn main() -> Int {
    let p = P { a: 1, b: 2 };
    let m = &mut p;
    let w = &(*m).a;
    let z = &*w;
    (*m).b = 5;
    *z
}
