// corpus.md §5.W.17 R-disjoint-range-whole-storage ❌ R-Escape: a result declared to borrow element `v[0]` returns a borrow of the whole storage of `*v` (decision 656)
// `buf_mut_checked` at an index outside the fact fragment lends the whole storage (R-Disjoint clause 1), which a result declared with a range may not borrow: the caller would keep `a` beside `b`, two `&mut` of element 1. A referent named only with a range is reached only through the elements it lends (R-Disjoint clause 4). No monitor sees two `&mut` of one slot: the unchecked run ends in an outcome.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::index_mut_checked as buf_mut_checked};
fn k(x: usize) -> usize { x }
fn f<T>[Panic: Panic](v: &mut Buf<T>[_], j: usize) -> &mut {v[0usize]} T requires 0 < v.len {
//~ ERROR R-Escape @7
    buf_mut_checked<T>[Panic](v, k(j))
}
fn main[Alloc: Alloc, Free: Free, Panic: Panic]() -> Int {
    let v: Buf<Int>[_] = buf_with_capacity<Int>[Alloc](0usize);
    buf_push<Int>[Alloc](&mut v, 3);
    buf_push<Int>[Alloc](&mut v, 7);
    let r = 0;
    if v.len == 2usize {
      let a = f<Int>[Panic](&mut v, 1usize);
      let b = buf_mut<Int>(&mut v, 1usize);
      *a = 5;
      r = *b;
    } else { () };
    destroy v;
    r
}
