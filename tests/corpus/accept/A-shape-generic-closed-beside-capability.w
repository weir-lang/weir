// corpus.md §5.T A-shape-generic-closed-beside-capability ✅ R-ShapeStable clause 12: a capability parameter whose effect arguments name neither type parameter leaves both closed, so the position write keeps the item `&T`
// `next` takes `[k: Peek<Int>]`: only a capability naming `T` or `U` could lend a part of one, so both stay closed and, as in A-shape-generic-two-closed-params, writing `Option<U>` keeps `v: &T` (clauses 11, 12; decision 10132).
//~ OUTCOME value 12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct List<T>: destruct { vals: Buf<T> }
effect Peek<A> { tail op peek(x: &A) -> Int; }
handler PeekInt for Peek<Int> shared { tail peek(x: &Int) { *x } }
canon Peek<Int> = PeekInt;
struct Iter<T, U: forget copy>: forget { list: &List<T>, at: Option<U>, i: usize }
fn next<T: owned, U: forget copy owned>[k: Peek<Int>](it: &mut Iter<T, U>, u: U) -> Option<&T> {
    let l = it.list;
    let z = 0;
    let w = k.peek(&z);
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<T>(&l.vals, i);
        it.at = Some<U>(u);
        it.i = i +% 1usize +% wrap<Int, usize>(w);
        return Some<&T>(v)
    } else { () };
    None<&T>()
}
fn main[a: Alloc, f: Free]() -> Int {
    let l = List<Int> { vals: buf_new<Int>[a]() };
    buf_push<Int>[a](&mut l.vals, 5);
    buf_push<Int>[a](&mut l.vals, 7);
    let it = Iter<Int, Int> { list: &l, at: None<Int>(), i: 0usize };
    let t = 0;
    loop {
        match with h = canon Peek<Int> { next<Int, Int>[h](&mut it, 1) } {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}
