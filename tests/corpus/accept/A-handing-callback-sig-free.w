// corpus.md §5.V A-handing-callback-sig-free ✅ value 5: a region-polymorphic callback's signature names the callee's `q` free beside its own `s`: `find` sees the callback's write to `a` as its `q`, which `x` also names, so it is not distinct from `x`
// Decision 7289, R-handing-callback-sig-bound's neighbour. `ref_regions_in` drops only the regions the callback binds; `Ref[q] Node` names `q`, whose storage `find`'s call of `eq` writes (R-Unseen clause 2), and both parameters name it (R-Spawn clause 15).
//~ OUTCOME value 5
struct Node: forget copy { v: Int }
fn find<K, q: region>(k: &K, x: Ref[q] Node, eq: for<s: region> fn(&K, Ref[s] Node, Ref[q] Node) -> Bool) -> Bool {
    eq(k, x, x)
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let k = 3;
    let b = find<Int>(&k, r, for<s: region> |p: &Int, o: Ref[s] Node, z: Ref[a] Node| -> Bool { r.v = 5; true });
    r.v
}
