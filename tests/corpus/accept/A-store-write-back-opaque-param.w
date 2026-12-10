// corpus.md §5.K.184 A-store-write-back-opaque-param ✅ R-Store: an argument the callee sees only at its own type parameters no capability it takes names holds nothing the call stores
// Decision 1030 (e)'s reproducer: `buf_push_within_capacity<T>(&mut b, x)` with `x: T` a parameter of `fill2`, whose instantiation may hold an `&mut`, was R-Store "`fill2` may store a borrow of `b` through parameter `x`". The callee's code is abstract in its `T` and takes no capability, so it writes through no value of `T` and cannot store `&mut b` into `x` (decision 1840). It still stores `x` into `*b`. Value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
fn fill2<T>[al: Alloc](n: usize, x: T) -> Buf<T>[_] {
    let b: Buf<T>[_] = buf_with_capacity<T>[al](n) on_abort { destroy x; };
    if b.len < b.cap { buf_push_within_capacity<T>(&mut b, x) } else { destroy x; };
    b
}
fn main[al: Alloc]() -> usize {
    let b = fill2<Int>[al](3usize, 7);
    let n = b.len;
    destroy b;
    n
}
//| fn fill2<T>(n: usize, x: T) -> Buf<T> with Alloc {
//|     let b: Buf<T> = Buf::with_capacity(n);
//|     if b.len < b.cap { buf_push_within_capacity(&mut b, x) };
//|     b
//| }
//| fn main() -> usize with Alloc {
//|     let b: Buf<Int> = fill2(3usize, 7);
//|     b.len
//| }
