// corpus.md §5.W.6 R-disjoint-declared-range ❌ R-Escape: a result declared as element `i` returns element 0
// A declared range binds the callee: each caller lends exactly that range again, so returning another element is R-Escape.
//~ ERROR R-Escape @6
use std::buf::{Buf, Buf::index_ref as buf_ref};
fn wrong(v: &Buf<Int>, i: usize) -> &{v[i]} Int requires i < v.len, 0 < i {
    buf_ref<Int>(v, 0usize)
}
fn main() -> Int { 0 }
