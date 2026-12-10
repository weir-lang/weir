// corpus.md §5.D.1 R-pool-handler-field-cap-region ❌ R-Home, R-UnusedCap
// A handler with a pool field whose `Alloc` capability fixes the instance's `_` to `heap`: the pool field owns `_`, so nothing else may fix it.
//~ ERROR R-Home @12
//~ ERROR R-UnusedCap @7
struct Node: forget copy { key: Int }
effect Cache { tail op put(k: Int) -> Unit; }
handler PoolCache[a: Alloc](nodes: Pool) for Cache {
    tail put(k: Int) { let g = gen_new(self.nodes, Node { key: k }); () }
    finally { let p = self.nodes; destroy p }
}
fn main[al: Alloc]() -> Unit {
    with c = PoolCache[al](pool[al]()) { c.put(3) }
}
