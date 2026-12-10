// corpus.md §5.D.1 R-pool-handler-field-escape ❌ R-Escape
// A handle into the region a handler's pool field owns leaves its `with`, whose `finally` destroys the pool (`UNCHECKED violation region-liveness`).
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
effect Cache { tail op put(k: Int) -> Gen[_] Node; }
handler PoolCache(nodes: Pool) for Cache {
    tail put(k: Int) { gen_new(self.nodes, Node { key: k, hits: 0 }) }
    finally { let p = self.nodes; destroy p }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let g = with c = PoolCache(pool[al]()) { c.put(3) };
    (*[pn] g).key
}
