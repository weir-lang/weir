// corpus.md §5.T A-payload-callback-mut ✅ R-ShapeStable clause 6: a generic loop hands a callback `&mut V` of an enum payload in a `Buf` it is lent `&mut` (decision 911; formerly R-ShapeStable, research/stdlib.md G13)
// The probe `spikes/stdlib/gaps/payload_callback.weir` (`HashMap::for_each_mut`'s loop), run. `v` depends on the variant node of `*m`, which only `v` hands; a callee storing it through `v` would leave `*v` holding a borrow of its own place, which no callee leaves (R-Loan at its exits; a closure handed on stores no borrow, W-ClosureBorrow). So the call's write-back leaves `*m` as it was, and nothing `values_mut` stores through `m` borrows into a payload of it. Value 30.
//~ OUTCOME value 30
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut};
enum Slot<K, V>: destruct { Full(K, V), Empty }
fn values_mut<K, V>(m: &mut Buf<Slot<K, V>>[_], f: fn(&mut V) -> Unit) -> Unit {
    for i in 0usize..m.len {
        if i < m.len {
            let s = buf_mut<Slot<K, V>>(m, i);
            match &mut *s { Full(k, v) => f(v), Empty => () }
        } else { () }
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
