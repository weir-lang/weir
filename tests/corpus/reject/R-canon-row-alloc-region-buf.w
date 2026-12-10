// corpus.md §5.K.168 R-canon-row-alloc-region-buf ❌ R-Canon: R-canon-row-alloc-region's box pushed into a heap `Buf<Box[heap] Res>`, popped after `destroy a`
// Decision 2907 (hole 2802): R-Canon at the `canon`, as R-canon-row-alloc-region. Before it, decision 2800: `buf_push` may store its argument through `&mut v`, and a `Buf` owns its elements' storage through its glue, so `v` gained `a` (R-Store clause 4) and the reads were R-Escape; that dependency is removed as subsumed. Unchecked, the arena is released with the box live in the buffer.
//~ ERROR R-Canon @13
//~ UNCHECKED violation region-identity
use std::buf::{Buf::new as buf_new, Buf::push as buf_push, Buf::pop as buf_pop};
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let v = buf_new<Box[heap] Res>[al]();
    let a = arena[al]();
    let p = with a { with h = canon Decode<Box[heap] Res>[a.alloc] { h.decode(5) } };
    buf_push<Box[heap] Res>[al](&mut v, p);
    destroy a;
    let n = match buf_pop<Box[heap] Res>(&mut v) {
        Some(q) => { let n = q.n; destroy q; n },
        None => 0,
    };
    destroy[al] v;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
