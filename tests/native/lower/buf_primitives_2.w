// The prelude's `Buf` primitives, unchecked under facts and checked under `Panic`, on `copy` and
// owning elements.
// Replaces tests/native.rs `buf_primitives_differential`.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::swap as buf_swap, Buf::insert as buf_insert, Buf::remove as buf_remove, Buf::swap_remove as buf_swap_remove, Buf::clear as buf_clear};
struct Cell: destruct { n: Int, b: Buf<u8>[home] }
fn cell[a: Alloc](n: Int) -> Cell {
    let b = buf_with_capacity<u8>[a](1usize);
    buf_push<u8>[a](&mut b, 1u8);
    Cell { n: n, b: b }
}
fn main[a: Alloc]() -> Int {
    let v = buf_with_capacity<Cell>[a](0usize);
    buf_push<Cell>[a](&mut v, cell[a](1));
    buf_push<Cell>[a](&mut v, cell[a](2));
    let c3 = cell[a](3);
    if 0usize <= v.len { buf_insert<Cell>[a](&mut v, 0usize, c3) } else { destroy[a] c3 };
    let s = 0;
    if 2usize < v.len {
        buf_swap<Cell>(&mut v, 0usize, 2usize);
        let c = buf_remove<Cell>(&mut v, 0usize);
        s = c.n;
        destroy[a] c;
    } else { () };
    if 0usize < v.len {
        let d = buf_swap_remove<Cell>(&mut v, 0usize);
        s = s *% 10 +% d.n;
        destroy[a] d;
    } else { () };
    let n = v.len;
    buf_clear<Cell>[a](&mut v);
    destroy[a] v;
    s *% 10 +% wrap<usize, Int>(n)
}

//> outcome: value 211
//> trace:
