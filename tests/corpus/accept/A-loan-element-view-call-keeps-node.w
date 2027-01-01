// corpus.md §5.S.6 A-loan-element-view-call-keeps-node ✅ R-Loan: a callee writing through a range of a view of a pool element's field leaves the element's borrow live
// `m` holds the loan `index_mut_checked` lends of element 0; `range_mut_checked(array_view_mut(&mut m.keys), …)` is a loan taken through it, so the call writes through `m`'s loan, not against it (R-Loan clause 16), as it does on an `&mut Leaf` parameter, whose referent no loan lends.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut};
use std::slice::{copy_within as slice_copy_within, range_mut_checked as sub_mut};
struct Leaf: forget copy { len: usize, keys: Array[4] u64, vals: Array[4] u64 }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Leaf>[a](1usize);
    buf_push<Leaf>[a](&mut v, Leaf { len: 2usize, keys: [1u64, 2u64, 0u64, 0u64], vals: [5u64, 6u64, 0u64, 0u64] });
    let m = buf_mut<Leaf>[p](&mut v, 0usize);
    slice_copy_within<u64>[p](sub_mut<u64>[p](array_view_mut(&mut m.keys), 0usize, 4usize), 0usize, 2usize, 1usize);
    slice_copy_within<u64>[p](sub_mut<u64>[p](array_view_mut(&mut m.vals), 0usize, 4usize), 0usize, 2usize, 1usize);
    m.len = add[p](m.len, 1usize);
    let n = m.len;
    destroy[f] v;
    if n == 3usize { 3 } else { 0 }
}
