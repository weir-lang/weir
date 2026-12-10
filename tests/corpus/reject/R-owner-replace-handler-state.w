// corpus.md §5.O.3 R-owner-replace-handler-state ❌ R-Store, W-Type

// A clause swaps the pool field that owns the instance's region `_` (`replace(&mut self.nodes, q)`) and destroys the old pool, which `self.head`'s handle lives in (region-liveness monitor). The pool a clause parameter hands in may also depend on an instance of the perform site, so the store into the state is R-Store too (decision 664).
//~ ERROR R-Store @14
//~ ERROR W-Type @14
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
effect Cache { tail op put(k: Int) -> Unit; tail op swap(q: Pool) -> Unit; tail op first() -> Int; }
handler PoolCache[pn: Panic](mut head: Option<Gen[_] Node>, mut nodes: Pool) for Cache {
    tail put(k: Int) {
        let g = gen_new(self.nodes, Node { key: k, next: self.head });
        self.head = Some<Gen[_] Node>(g)
    }
    tail swap(q: Pool) { let o = replace(&mut self.nodes, q); destroy o }
    tail first() {
        match self.head { Some(g) => (*[pn] g).key, None => 0 }
    }
    finally { let p = self.nodes; destroy p }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    with c = PoolCache[pn](None<Gen[q] Node>, q) {
        c.put(1);
        c.swap(pool[al]());
        c.first()
    }
}
