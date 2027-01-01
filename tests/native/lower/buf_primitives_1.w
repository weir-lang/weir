// The prelude's `Buf` primitives, unchecked under facts and checked under `Panic`, on `copy` and
// owning elements.
// Replaces tests/native.rs `buf_primitives_differential`.
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_checked as buf_get_checked, Buf::swap_checked as buf_swap_checked, Buf::insert_checked as buf_insert_checked, Buf::remove_checked as buf_remove_checked, Buf::swap_remove_checked as buf_swap_remove_checked, Buf::truncate as buf_truncate, Buf::clear as buf_clear};
fn main[a: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_insert_checked<Int>[a, p](&mut v, 0usize, 9);
    buf_swap_checked<Int>[p](&mut v, 1usize, 3usize);
    let x = buf_remove_checked<Int>[p](&mut v, 1usize);
    let y = buf_swap_remove_checked<Int>[p](&mut v, 0usize);
    let n = v.len;
    buf_truncate<Int>[a](&mut v, 1usize);
    let z = buf_get_checked<Int>[p](&v, 0usize);
    buf_clear<Int>[a](&mut v);
    let m = v.len;
    destroy[a] v;
    x *% 10000 +% y *% 1000 +% z *% 100 +% wrap<usize, Int>(n) *% 10 +% wrap<usize, Int>(m)
}

//> outcome: value 39120
//> trace:
