// corpus.md §5.D.1 A-pool-handler-field ✅ R-Home: a handler's pool field owns the instance's region `_`: its clauses allocate through `self.nodes` and keep `Gen[_]` handles in its state (value 22)
//~ OUTCOME value 22
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
effect Cache { tail op put(k: Int) -> Unit; tail op count() -> Int; tail op first() -> Int; }
handler PoolCache[pn: Panic](mut head: Option<Gen[_] Node>, nodes: Pool, mut n: Int) for Cache {
    tail put(k: Int) {
        let g = gen_new(self.nodes, Node { key: k, next: self.head });
        self.head = Some<Gen[_] Node>(g);
        self.n = self.n +% 1
    }
    tail count() { self.n }
    tail first() {
        match self.head { Some(g) => (*[pn] g).key, None => 0 }
    }
    finally { let p = self.nodes; destroy p }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    with c = PoolCache[pn](None<Gen[q] Node>, q, 0) {
        c.put(1);
        c.put(20);
        c.count() +% c.first()
    }
}
