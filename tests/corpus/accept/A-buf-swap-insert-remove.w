// corpus.md §5.W.4 A-buf-swap-insert-remove ✅ R-EntryFact
// The prelude's `buf_swap`, `buf_insert`, `buf_remove` and `buf_swap_remove` under facts that entail their `requires` (`i < v.len`, `j < v.len`; `i <= v.len` for `buf_insert`) need no check, and `buf_truncate` destroys the elements past its bound with the `Buf`'s `Free` (decision 828).
//~ OUTCOME value 39120
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::swap as buf_swap, Buf::insert as buf_insert, Buf::remove as buf_remove, Buf::swap_remove as buf_swap_remove, Buf::truncate as buf_truncate, Buf::clear as buf_clear};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    if 0usize <= v.len { buf_insert<Int>[a](&mut v, 0usize, 9) } else { () };
    if 3usize < v.len { buf_swap<Int>(&mut v, 1usize, 3usize) } else { () };
    let x = if 1usize < v.len { buf_remove<Int>(&mut v, 1usize) } else { 0 };
    let y = if 0usize < v.len { buf_swap_remove<Int>(&mut v, 0usize) } else { 0 };
    let n = v.len;
    buf_truncate<Int>[f](&mut v, 1usize);
    let z = if 0usize < v.len { buf_get<Int>(&v, 0usize) } else { 0 };
    buf_clear<Int>[f](&mut v);
    let m = v.len;
    destroy[f] v;
    x *% 10000 +% y *% 1000 +% z *% 100 +% wrap<usize, Int>(n) *% 10 +% wrap<usize, Int>(m)
}
//| fn main() -> Int with Alloc, Free {
//|     let v: Buf<Int> = Buf::new();
//|     v.push(1);
//|     v.push(2);
//|     v.push(3);
//|     if 0usize <= v.len { v.insert(0usize, 9) };
//|     if 3usize < v.len { v.swap(1usize, 3usize) };
//|     let x = if 1usize < v.len { v.remove(1usize) } else { 0 };
//|     let y = if 0usize < v.len { v.swap_remove(0usize) } else { 0 };
//|     let n = v.len();
//|     v.truncate(1usize);
//|     let z = if 0usize < v.len { v[0usize] } else { 0 };
//|     v.clear();
//|     let m = v.len();
//|     x *% 10000 +% y *% 1000 +% z *% 100 +% n.wrap::<Int>() *% 10 +% m.wrap::<Int>()
//| }
