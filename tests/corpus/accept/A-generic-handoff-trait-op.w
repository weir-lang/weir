// corpus.md §5.V A-generic-handoff-trait-op ✅ R-Spawn clause 15: a generic caller hands a helper that performs a trait op on its `V` the table, a `K` and a `V` (decision 910; formerly R-Spawn, research/stdlib.md G3)
// The probe `spikes/stdlib/gaps/generic_handoff.weir`, run. `place` performs `eq` on `&V`, so it writes the storage behind its `V`; `k` reaches that storage only after the call, where the call's own write-back says `place` may have stored into what `k` borrows. What `place` is handed is what each argument reaches as it is handed on: `k` reaches the storage behind `K` alone. Value 2.
//~ OUTCOME value 2
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::replace_at as buf_replace};
effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
handler EqInt for Eq<Int> { tail eq(x: &Int, o: &Int) { *x == *o } }
enum S<K, V>: destruct { F(K, V), E }
fn place<K, V>[e: Eq<V>](s: &mut Buf<S<K, V>>[_], k: K, v: V) -> Unit {
    let b = e.eq(&v, &v);
    let x = F<K, V>(k, v);
    if 0usize < s.len { let o = buf_replace<S<K, V>>(s, 0usize, x); destroy o; } else { let o = x; destroy o; }
}
fn call<K, V>[e: Eq<V>](s: &mut Buf<S<K, V>>[_], k: K, v: V) -> Unit { place<K, V>[e](s, k, v) }
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<S<Int, Int>>[_] = buf_with_capacity<S<Int, Int>>[al](1usize);
    buf_push<S<Int, Int>>[al](&mut b, E<Int, Int>());
    with h = EqInt { call<Int, Int>[h](&mut b, 1, 2) };
    let p = if 0usize < b.len { buf_replace<S<Int, Int>>(&mut b, 0usize, E<Int, Int>()) } else { E<Int, Int>() };
    let r = match p { F(k, v) => v, E => 0 };
    destroy[fr] b;
    r
}
