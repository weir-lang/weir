// corpus.md §5.K.203 R-loan-mut-param-element-range ❌ R-Loan × R-Footprint clauses 6, 8: an element range lent from the referent of an `&mut` parameter, through no loan, takes a loan, so a write of the element storage ends it
// `buf_mut(v, 0usize)` is handed `v` itself, so the range `e` borrows holds no loan to refine; `v` is an `&mut` parameter whose referent the range lies in (`element_loan`'s `written`), so it takes one, and `buf_replace` writing slot 0 through `v` ends it before `e` is read.
//~ ERROR R-Loan @10
use std::buf::{Buf, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
struct P: forget { x: usize }
fn bump(v: &mut Buf<P>) -> usize {
    if 0usize < v.len {
        let e = buf_mut<P>(v, 0usize);
        let old = buf_replace<P>(v, 0usize, P { x: 1usize });
        (*e).x +% old.x
    } else { 0usize }
}
fn main() -> Int { 0 }
