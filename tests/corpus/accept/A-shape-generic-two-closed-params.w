// corpus.md §5.T A-shape-generic-two-closed-params ✅ R-ShapeStable clause 12: two closed type parameters are two types, so a function writing its `Option<U>` position keeps its item `&T`
// `T` and `U` are both `owned` and named by no capability: `next`'s code borrows no `T` out of a `U`, so although `main` instantiates both with `Int`, the item `v: &T` can borrow into none of the shapes of the written `Option<U>` place and the write keeps it (clauses 10, 11; decision 10130).
//~ OUTCOME value 12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct List<T>: destruct { vals: Buf<T> }
struct Iter<T, U: forget copy>: forget { list: &List<T>, at: Option<U>, i: usize }
fn next<T: owned, U: forget copy owned>(it: &mut Iter<T, U>, u: U) -> Option<&T> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<T>(&l.vals, i);
        it.at = Some<U>(u);
        it.i = i +% 1usize;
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
        match next<Int, Int>(&mut it, 1) {
            Some(x) => { t = t +% *x },
            None => { break },
        }
    };
    destroy[f] l;
    t
}
