// corpus.md §5.D.1 R-home-finally-owner-moved-handle ❌ R-Escape

// In `finally`, the pool field binds the instance's region `_` and `let p = self.nodes` hands it to `p`: after `destroy p`, `self.head`'s `Gen[_]` handle has no live pool (region-liveness monitor).
//~ ERROR R-Escape @16
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
effect Cache { tail op put(k: Int) -> Unit; }
handler PoolCache[pn: Panic](mut head: Option<Gen[_] Node>, nodes: Pool) for Cache {
    tail put(k: Int) {
        let g = gen_new(self.nodes, Node { key: k, next: self.head });
        self.head = Some<Gen[_] Node>(g)
    }
    finally {
        let p = self.nodes;
        destroy p;
        match self.head { Some(g) => { let v = (*[pn] g).key; () }, None => () }
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    with c = PoolCache[pn](None<Gen[q] Node>, q) {
        c.put(1);
        0
    }
}
