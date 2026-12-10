// corpus.md §5.K.44 A-buf-pwc-heap-buf-of-arena-bufs ✅ R-TypeBound: `buf_push_within_capacity` puts a `Buf<u8>[a]` into a heap `Buf`, whose glue's `Free[a]` the owner of `a` serves
// (kills `src/check/mod.rs:1268:28: replace match guard self.unowned(Some(ctx), &BTreeSet::from([gr.clone()])).is_empty() with false in Checker<'p>::check_raw_store`) Decision 618: the element's glue takes `Free[a]`, not the heap storage's `Free[heap]`, but `a` is an arena, which reclaims what is in it, so the raw store needs nothing the heap `Buf`'s glue lacks (review probe w05e). The mutant reports every glue `Free` serving another region, R-TypeBound at the push. Value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let v = buf_with_capacity<Buf<u8>[a]>[al](2usize);
        let inner = buf_with_capacity<u8>[a.alloc](4usize);
        if v.len < v.cap { buf_push_within_capacity<Buf<u8>[a]>(&mut v, inner) } else { destroy inner };
        let n = v.len;
        destroy[fr] v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
