// corpus.md §5.W.1 R-fact-generic-callback-passed-on ❌ R-EntryFact, R-Spawn: a field of storage holding no shape dies where a callback is passed on to code that hands it values of a type parameter
// `visit` writes regions `_` and `type T` (its callback writes what it is handed), so passing `f` on writes behind handles: `p.len`, a field of a `V` that holds no shape and may lie in region storage, is forgotten and `get(p, i)` is R-EntryFact (decision 830). Run unchecked, the callback writes `0` through the `Ref` it is handed and `get` is entered with `v.len` = 0.
//~ ERROR R-EntryFact @20
//~ ERROR R-Spawn @29
//~ UNCHECKED violation fact
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct V: forget {
    len: usize,
}
fn get(v: &V, i: usize) -> usize requires i < v.len { i }
fn visit<T>(v: &Buf<T>[_], f: fn(&T) -> Unit) -> Unit {
    for __i in 0usize..v.len {
        let x = buf_ref<T>(v, __i);
        f(x)
    }
}
fn walk<T>(p: &V, v: &Buf<T>[_], f: fn(&T) -> Unit, i: usize) -> usize {
    if i < p.len {
        visit<T>(v, f);
        get(p, i)
    } else { 0usize }
}
fn main[Alloc: Alloc]() -> usize {
    let a = arena[Alloc]();
    with a {
        let r = alloc_ref(a, V { len: 4usize });
        let v: Buf<Ref[a] V>[a] = buf_with_capacity<Ref[a] V>[a.alloc](0usize);
        buf_push<Ref[a] V>[a.alloc](&mut v, r);
        let n = walk<Ref[a] V>(&*r, &v, |h: &Ref[a] V| -> Unit {
            (**h).len = 0usize;
        }, 2usize);
        let w: Buf<Ref[a] V>[a] = v;
        let __t1 = n;
        destroy w;
        __t1
    }
}
