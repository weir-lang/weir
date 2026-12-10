// corpus.md §5.O.3 R-owner-replace-field ❌ R-Escape, W-Type

// `replace(&mut c.nodes, p)` swaps the pool a struct's handles live in for another with a live node in the same slot: `first` would read 999 natively and the interpreter reports the stale handle. `replace` writes the place it is handed as a store does, so it may not overwrite an owner either (region-liveness monitor).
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
    let old = replace(&mut c.nodes, p);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
//| struct Node: forget copy { key: Int, hits: Int }
//| struct Cache { nodes: Pool<Node>, head: Option<Gen<Node> in home> }
//|
//| fn put(c: &mut Cache, k: Int) -> Int with Panic {
//|     let g = c.nodes.gen_new(Node { key: k, hits: 0 });
//|     c.head = Some(g);
//|     k
//| }
//|
//| fn first(c: &mut Cache) -> Int with Panic {
//|     match c.head {
//|         Some(g) => g.key,
//|         None => 0,
//|     }
//| }
//|
//| fn main() -> Int with Alloc, Panic {
//|     let c = Cache { nodes: pool(), head: None };
//|     put(&mut c, 3);
//|     let q = pool();
//|     let h = q.gen_new(Node { key: 999, hits: 0 });
//|     let old = replace(&mut c.nodes, q);
//|     destroy old;
//|     let r = first(&mut c);
//|     destroy c;
//|     r
//| }
