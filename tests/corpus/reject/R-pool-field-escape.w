// corpus.md §5.D.1 R-pool-field-escape ❌ R-Escape
// A handle into a struct's pool region read after the struct, and with it the pool, is destroyed (`UNCHECKED violation region-liveness`).
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 4, hits: 0 });
    destroy c;
    (*[pn] g).key
}
