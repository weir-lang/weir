// corpus.md §5.T A-payload-mut-generic-callee ✅ R-ShapeStable clause 6: as A-payload-callback-mut, but the payload's `&mut V` goes through a generic function that hands it to the callback (decision 911; formerly R-ShapeStable)
// A function's call writes back as a callback's does: `visit` is handed `v` and `f`, and `*v` gains what `f` reaches, but not the variant node `v` alone depends on. Value 10.
//~ OUTCOME value 10
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Slot<K, V>: destruct { Full(K, V), Empty }
fn visit<V>(p: &mut V, f: fn(&mut V) -> Unit) -> Unit { f(p) }
fn first<K, V>(m: &mut Buf<Slot<K, V>>[_], f: fn(&mut V) -> Unit) -> Unit {
    if 0usize < m.len {
        let s = buf_mut<Slot<K, V>>(m, 0usize);
        match &mut *s { Full(k, v) => visit<V>(v, f), Empty => () }
    } else { () }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<Slot<Int, Int>>[_] = buf_with_capacity<Slot<Int, Int>>[al](1usize);
    buf_push<Slot<Int, Int>>[al](&mut b, Full<Int, Int>(1, 2));
    first<Int, Int>(&mut b, |v: &mut Int| -> Unit { *v = *v *% 5; });
    let mb = &mut b;
    let o = if 0usize < mb.len { buf_replace<Slot<Int, Int>>(mb, 0usize, Empty<Int, Int>()) } else { Empty<Int, Int>() };
    destroy[fr] b;
    match o { Full(k, v) => v, Empty => 0 }
}
