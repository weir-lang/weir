// corpus.md §5.W.1 A-fact-generic-callback-shape ✅ R-OverflowFact, R-EntryFact: a field of unique shape-holding storage keeps its facts across code writing only through values of type parameters or behind handles
// `visit` hands its callback `&T` elements of `v`, `last` passes its callback on to `visit`, whose summary writes regions `_` and `type T`, and `put` hands `buf_replace` an `Option<T>` beside `&mut d.ring`: none of that code can reach `v.len` or `d.ring.len`, fields of storage that holds a shape and is reached by no handle (R-ShapeStable clauses 1 and 8) and that an `&mut` could reach only as a loan beside the borrow (decision 830). So `buf_ref(v, i)`, `sub_proved(v.len, i)` and `buf_replace` are proved under the tests before (research/stdlib.md G7, G5). Value 6.
//~ OUTCOME value 6
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
struct D<T>: destruct {
    ring: Buf<Option<T>>[home],
    n: usize,
}
fn visit<T>(v: &Buf<T>[_], f: fn(&T) -> Unit) -> Unit {
    for __i in 0usize..v.len {
        let x = buf_ref<T>(v, __i);
        f(x)
    }
}
fn last<T>(v: &Buf<T>[_], f: fn(&T) -> Unit, i: usize) -> usize {
    if i < v.len {
        visit<T>(v, f);
        f(buf_ref<T>(v, i));
        sub_proved(v.len, i)
    } else { 0usize }
}
fn put<T>(d: &mut D<T>[_], i: usize, x: T) -> Option<T> {
    let s = Some<T>(x);
    if i < d.ring.len { buf_replace<Option<T>>(&mut d.ring, i, s) } else { s }
}
fn main[Alloc: Alloc, Panic: Panic]() -> Int {
    let v: Buf<Int>[_] = buf_with_capacity<Int>[Alloc](0usize);
    buf_push<Int>[Alloc](&mut v, 3);
    buf_push<Int>[Alloc](&mut v, 4);
    let k = last<Int>(&v, |x: &Int| -> Unit {}, 1usize);
    let d: D<Int>[_] = D<Int> { ring: buf_with_capacity<Option<Int>>[Alloc](0usize), n: 0usize };
    buf_push<Option<Int>>[Alloc](&mut d.ring, None<Int>());
    let o = put<Int>(&mut d, 0usize, 5);
    let p = put<Int>(&mut d, 0usize, 6);
    let r = match p {
        Some(y) => y,
        None => 0,
    };
    let __t1 = add[Panic](r, 1);
    destroy d;
    destroy v;
    __t1
}
