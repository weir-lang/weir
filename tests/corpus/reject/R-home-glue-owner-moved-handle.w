// corpus.md §5.D.1 R-home-glue-owner-moved-handle ❌ R-Escape

// In drop glue, the pool field binds `home` and `let p = self.nodes` hands it to `p`: after `destroy p`, `self.head`'s `Gen[home]` handle has no live pool (region-liveness monitor).
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> } drop[pn: Panic] {
    let p = self.nodes;
    destroy p;
    match self.head { Some(g) => { let v = (*[pn] g).key; () }, None => () }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 3, next: None<Gen[q] Node> });
    c.head = Some<Gen[q] Node>(g);
    destroy[pn] c;
    0
}
