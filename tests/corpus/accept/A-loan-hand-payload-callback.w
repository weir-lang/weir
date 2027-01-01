// corpus.md §5.S.3 A-loan-hand-payload-callback ✅ R-Loan: a generic loop hands a callback `&K` beside `&mut V` of one enum payload in a `Buf` it is lent `&mut`, `HashMap::for_each_mut`'s loop (decision 1310; formerly R-Loan, research/stdlib.md G13's rest)
// A-payload-callback-mut with the key handed too. The slot `buf_mut` lends is an element range, a loan of its own, and the binders' loans lie on the two payload fields below it. Value 34.
//~ OUTCOME value 34
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut};
enum Slot<K, V>: destruct { Full(K, V), Empty }
fn each_mut<K, V>(m: &mut Buf<Slot<K, V>>[_], f: fn(&K, &mut V) -> Unit) -> Unit {
    for i in 0usize..m.len {
        if i < m.len {
            let s = buf_mut<Slot<K, V>>(m, i);
            match &mut *s { Full(k, v) => f(&*k, v), Empty => () }
        } else { () }
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<Slot<Int, Int>>[_] = buf_with_capacity<Slot<Int, Int>>[al](3usize);
    buf_push<Slot<Int, Int>>[al](&mut b, Full<Int, Int>(1, 2));
    buf_push<Slot<Int, Int>>[al](&mut b, Empty<Int, Int>());
    buf_push<Slot<Int, Int>>[al](&mut b, Full<Int, Int>(3, 4));
    each_mut<Int, Int>(&mut b, |k: &Int, v: &mut Int| -> Unit { *v = *v *% 5 +% *k; });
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
