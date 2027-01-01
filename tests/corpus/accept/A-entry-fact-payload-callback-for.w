// corpus.md §5.W.3 A-entry-fact-payload-callback-for ✅ R-EntryFact: a counted `for` over a `Buf` of enums hands a callback `&mut V` of each payload, and `buf_mut`'s `i < v.len` holds at every pass (decision 912; formerly R-EntryFact)
// A-payload-callback-mut without the re-test, as the surface's `for s in &mut v` lowers. `v`'s origins are its element's node, its loans and the variant node it depends on: the shape is no storage, so a write through `v` lies in element storage and forgets no field read through `m` (R-Disjoint). Value 30.
//~ OUTCOME value 30
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut};
enum Slot<K, V>: destruct { Full(K, V), Empty }
fn values_mut<K, V>(m: &mut Buf<Slot<K, V>>[_], f: fn(&mut V) -> Unit) -> Unit {
    for i in 0usize..m.len {
        let s = buf_mut<Slot<K, V>>(m, i);
        match &mut *s { Full(k, v) => f(v), Empty => () }
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<Slot<Int, Int>>[_] = buf_with_capacity<Slot<Int, Int>>[al](3usize);
    buf_push<Slot<Int, Int>>[al](&mut b, Full<Int, Int>(1, 2));
    buf_push<Slot<Int, Int>>[al](&mut b, Empty<Int, Int>());
    buf_push<Slot<Int, Int>>[al](&mut b, Full<Int, Int>(3, 4));
    values_mut<Int, Int>(&mut b, |v: &mut Int| -> Unit { *v = *v *% 5; });
    let t = 0;
    let rb = &b;
    for i in 0usize..rb.len {
        if i < rb.len {
            let s = buf_ref<Slot<Int, Int>>(rb, i);
            match &*s { Full(k, v) => { t = t +% *v }, Empty => () }
        } else { () }
    };
    destroy[fr] b;
    t
}
