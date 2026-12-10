// corpus.md §5.W.4 R-buf-pwc-arena-heap-buf ❌ R-TypeBound: `buf_push_within_capacity` puts a heap `Buf` in an arena `Buf`
// The element's glue needs `Free[heap]`, and the arena `Buf`'s glue has only its `Free[a]` to give it (decision 618).
//~ ERROR R-TypeBound @12
//~ UNCHECKED violation ambient
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::push_within_capacity as buf_push_within_capacity};
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let v = buf_with_capacity<Buf<u8>[heap]>[a.alloc](2usize);
        let inner = buf_with_capacity<u8>[al](4usize);
        buf_push<u8>[al](&mut inner, 1u8);
        if v.len < v.cap { buf_push_within_capacity<Buf<u8>[heap]>(&mut v, inner) } else { destroy[fr] inner };
        let n = v.len;
        destroy v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
