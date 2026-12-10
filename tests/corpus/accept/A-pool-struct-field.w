// corpus.md §5.D.1 A-pool-struct-field ✅ R-Home: a struct's pool field owns its home, so `Cache[q]` names the pool's region and a callee given `&mut Cache` allocates through `(*c).nodes` and stores the handle in `(*c).head` (value 9)
//~ OUTCOME value 9
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn put[pn: Panic](c: &mut Cache, k: Int) -> Int {
    let g = gen_new((*c).nodes, Node { key: k, hits: 0 });
    (*[pn] g).hits = k +% 1;
    (*c).head = Some<Gen[_] Node>(g);
    (*[pn] g).hits
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 1, hits: 0 });
    (*[pn] g).hits = 5;
    let h = (*[pn] g).hits;
    destroy p;
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let n = put[pn](&mut c, 3);
    destroy c;
    h +% n
}
