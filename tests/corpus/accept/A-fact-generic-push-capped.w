// corpus.md §5.W.1 A-fact-generic-push-capped ✅ R-EntryFact, R-OverflowFact: an `&mut` argument beside a value the callee sees only at type parameters no capability it takes names is written only during the call
// `buf_push` takes `[al: Alloc]` and `x: T`; `Alloc`'s ops are handed and return no value of `T`, so the callee can neither write through `None<T>()` nor put `&mut b` in it, and `b.len < b.cap` holds after the test into `buf_push_within_capacity` (decision 1030; the surface's `push` then `if b.len < b.cap`, decision 951's gap). `tagged` takes `s: Sink<U>`, which names `U` only, so its `x: Option<T>` is no writer either. Value 4.
//~ OUTCOME value 4
//~ TRACE put
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::push_within_capacity as buf_push_within_capacity};
effect Sink<U> { tail op put(x: U) -> Unit; }
handler Count for Sink<Int> { tail put(x: Int) { event("put") } }
fn fill<T>[al: Alloc](n: usize) -> Buf<Option<T>>[_] {
    let b: Buf<Option<T>>[_] = buf_with_capacity<Option<T>>[al](n);
    buf_push<Option<T>>[al](&mut b, None<T>()) on_abort {
        destroy b;
    };
    if b.len < b.cap { buf_push_within_capacity<Option<T>>(&mut b, None<T>()) } else { () };
    b
}
fn tagged<T, U>[al: Alloc, s: Sink<U>](v: &mut Buf<Option<T>>[_], x: Option<T>, u: U) -> Unit {
    s.put(u);
    buf_push<Option<T>>[al](v, x)
}
fn fill_tagged<T>[al: Alloc, s: Sink<Int>](n: usize) -> Buf<Option<T>>[_] {
    let b: Buf<Option<T>>[_] = buf_with_capacity<Option<T>>[al](n);
    tagged<T, Int>[al, s](&mut b, None<T>(), 1) on_abort {
        destroy b;
    };
    if b.len < b.cap { buf_push_within_capacity<Option<T>>(&mut b, None<T>()) } else { () };
    b
}
fn main[al: Alloc, p: Panic]() -> usize {
    let a = fill<Int>[al](3usize);
    with s = Count {
        let b = fill_tagged<Str>[al, s](3usize);
        let n = add[p](a.len, b.len);
        destroy b;
        destroy a;
        n
    }
}
//| effect Sink<U> { fn put(x: U); }
//| handler Count for Sink<Int> { fn put(x: Int) { event("put") } }
//| fn fill<T>(n: usize) -> Buf<Option<T>> with Alloc {
//|     let b: Buf<Option<T>> = Buf::with_capacity(n);
//|     b.push(None);
//|     if b.len < b.cap { buf_push_within_capacity(&mut b, None) };
//|     b
//| }
//| fn tagged<T, U>(v: &mut Buf<Option<T>>, x: Option<T>, u: U) with Alloc, s: Sink<U> {
//|     s.put(u);
//|     v.push(x)
//| }
//| fn fill_tagged<T>(n: usize) -> Buf<Option<T>> with Alloc, s: Sink<Int> {
//|     let b: Buf<Option<T>> = Buf::with_capacity(n);
//|     tagged(&mut b, None, 1);
//|     if b.len < b.cap { buf_push_within_capacity(&mut b, None) };
//|     b
//| }
//| fn main() -> usize with Alloc, Panic {
//|     let a: Buf<Option<Int>> = fill(3usize);
//|     with s = Count {
//|         let b: Buf<Option<Str>> = fill_tagged(3usize);
//|         a.len + b.len
//|     }
//| }
