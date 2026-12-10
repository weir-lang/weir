// corpus.md §5.W.1 R-fact-generic-callback-ref ❌ R-EntryFact, R-Spawn: a field of storage holding no shape, read through a borrow, dies where a callback is handed a value of a type parameter
// `V` holds no shape, so `p` may point into region storage that a handle among the `T` values reaches: `f(x)` forgets `p.len` and `get(p, i)` is R-EntryFact (decision 830). The call is R-Spawn too: `walk` writes regions `type T`, which `&*r` reaches as region `a`. Run unchecked, the callback writes `0` through its copy of the `Ref` and `get` is entered with `v.len` = 0.
//~ ERROR R-EntryFact @13
//~ ERROR R-Spawn @20
//~ UNCHECKED violation fact
struct V: forget {
    len: usize,
}
fn get(v: &V, i: usize) -> usize requires i < v.len { i }
fn walk<T>(p: &V, x: &T, f: fn(&T) -> Unit, i: usize) -> usize {
    if i < p.len {
        f(x);
        get(p, i)
    } else { 0usize }
}
fn main[Alloc: Alloc]() -> usize {
    let a = arena[Alloc]();
    with a {
        let r = alloc_ref(a, V { len: 4usize });
        walk<Ref[a] V>(&*r, &r, |h: &Ref[a] V| -> Unit {
            (**h).len = 0usize;
        }, 2usize)
    }
}
