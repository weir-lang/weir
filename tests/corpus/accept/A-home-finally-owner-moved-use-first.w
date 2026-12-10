// corpus.md §5.D.1 A-home-finally-owner-moved-use-first ✅ R-Home: `finally` moves the pool field out (`let p = self.nodes`), which hands the instance's region `_` to `p`, reads a node through a `Gen[_]` handle and then destroys `p` (value 1)
//~ OUTCOME value 1
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
effect Cache { tail op put(k: Int) -> Unit; }
handler PoolCache[pn: Panic](mut head: Option<Gen[_] Node>, nodes: Pool) for Cache {
    tail put(k: Int) {
        let g = gen_new(self.nodes, Node { key: k, next: self.head });
        self.head = Some<Gen[_] Node>(g)
    }
    finally {
        let p = self.nodes;
        let v = match self.head { Some(g) => (*[pn] g).key, None => 0 };
        destroy p
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    with c = PoolCache[pn](None<Gen[q] Node>, q) {
        c.put(20);
        1
    }
}
