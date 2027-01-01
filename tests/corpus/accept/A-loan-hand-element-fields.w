// corpus.md §5.S.3 A-loan-hand-element-fields ✅ R-Loan: disjoint fields of one `Buf` element, reached through the element borrow `buf_mut` returns, handed together (decision 1310; formerly R-Loan)
// The element range a call lends is a loan's place itself (R-Loan clause 14), so fields below it have known paths. Value 3.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct Pair: forget { a: Int, b: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *x +% *y; }
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<Pair>[_] = buf_with_capacity<Pair>[al](1usize);
    buf_push<Pair>[al](&mut b, Pair { a: 1, b: 2 });
    let r = if 0usize < b.len {
        let e = buf_mut<Pair>(&mut b, 0usize);
        bump(&mut (*e).a, &(*e).b);
        (*e).a
    } else { 0 };
    destroy[fr] b;
    r
}
