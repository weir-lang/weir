// corpus.md §5.K.48 A-sharedstate-pool-node-write ✅ R-SharedState: a clause writing a pool node `*[pn] self.g` writes region storage the handle names, not field `g`, which need not be `mut` (value 42)
// (kills `src/check/handlers.rs:90:37: replace match guard !caps.is_empty() with false in self_root_field`, `src/check/handlers.rs:90:37: delete ! in self_root_field`) `self_root_field` stops at a pool dereference `*[pn] …`: the node is storage of the region the handle names, so R-SharedState needs no `mut` on `g`.
//~ OUTCOME value 42
struct Node: forget copy { key: Int }
effect E { tail op set(k: Int) -> Unit; tail op get() -> Int; }
handler H[pn: Panic](g: Gen[_] Node, nodes: Pool) for E {
    tail set(k: Int) { (*[pn] self.g).key = k; }
    tail get() { (*[pn] self.g).key }
    finally { let p = self.nodes; destroy p }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 1 });
    with h = H[pn](g, q) { h.set(41); h.get() +% 1 }
}
