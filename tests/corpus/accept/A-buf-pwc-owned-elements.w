// corpus.md §5.W.4 A-buf-pwc-owned-elements ✅ R-TypeBound: elements in an owned region go into `Buf`s of any home
// A box or `Buf` in arena `a` needs no `Free` of the storage holding it (the arena reclaims it), so a heap `Buf` and an arena `Buf` both take them; `put`'s written bound `T: drops {f}` with `f: Free[r]` serves its store (decision 618).
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
struct P: forget { n: Int }
fn put<T: drops {f}, r: region>[f: Free[r]](v: &mut Buf<T>[r], x: T) -> Unit {
    if v.len < v.cap { buf_push_within_capacity<T>(v, x) } else { destroy[f] x }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let h = buf_with_capacity<Box[a] P>[al](1usize);
        put<Box[a] P>[fr](&mut h, new[a.alloc] P { n: 1 });
        let w = buf_with_capacity<Buf<u8>[a]>[al](1usize);
        let inner = buf_with_capacity<u8>[a.alloc](1usize);
        put<Buf<u8>[a]>[fr](&mut w, inner);
        let v = buf_with_capacity<Box[a] P>[a.alloc](1usize);
        put<Box[a] P>[a.free](&mut v, new[a.alloc] P { n: 2 });
        let n = h.len +% w.len +% v.len;
        destroy[fr] h;
        destroy[fr] w;
        destroy v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
