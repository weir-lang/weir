// corpus.md §5.O.3 R-owner-generic-replace ❌ R-Escape, W-Type

// R-owner-replace-field through a generic callee: `rep`'s body sees an abstract `T`, but its footprint writes `*x` whole, so the call `rep<Pool>(&mut c.nodes, p)` overwrites an owner place (region-liveness monitor).
//~ ERROR W-Type @25
//~ ERROR R-Escape @27
//~ ERROR R-Escape @28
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
fn rep<T>(x: &mut T, v: T) -> T { replace(x, v) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    put(&mut c, 3);
    let p = pool[al]();
    let h = gen_new(p, Node { key: 999, hits: 0 });
    let old = rep<Pool>(&mut c.nodes, p);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
