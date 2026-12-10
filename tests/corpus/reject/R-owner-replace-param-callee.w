// corpus.md §5.O.3 R-owner-replace-param-callee ❌ W-Type

// A callee given `&mut Pool` swaps a fresh pool in with `replace` and destroys the old one, which `c`'s handles live in. The callee's own `replace` is the write; the call reports nothing more (region-liveness monitor).
//~ ERROR W-Type @17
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
fn renew[al: Alloc](p: &mut Pool) -> Unit {
    let o = replace(p, pool[al]());
    destroy o
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    put(&mut c, 3);
    renew[al](&mut c.nodes);
    let r = first[pn](&mut c);
    destroy c;
    r
}
