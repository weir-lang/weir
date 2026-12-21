// corpus.md §5.O.3 R-owner-swap-field ❌ R-Escape, W-Type: R-owner-replace-field with `swap`: the pool a struct's handles live in is swapped for another with a live node in the same slot
// `swap` writes each place it is handed as a store does, so it may not overwrite an owner either: the swapped-out pool, destroyed, held `first`'s node, which would read 999 natively; the interpreter reports the stale handle (region-liveness monitor).
//~ ERROR W-Type @24
//~ ERROR R-Escape @26
//~ ERROR R-Escape @27
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn put(c: &mut Cache, k: Int) -> Int {
    let g = gen_new((*c).nodes, Node { key: k, hits: 0 });
    (*c).head = Some<Gen[_] Node>(g);
    k
}
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    put(&mut c, 3);
    let p = pool[al]();
    let h = gen_new(p, Node { key: 999, hits: 0 });
    let old = p;
    swap(&mut c.nodes, &mut old);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
