// corpus.md §5.D.1 R-gen-node-borrow ❌ W-Type
// `&(*[pn] g).hits` borrows into a node, which `gen_free` may end under the borrow: a node field is read or written in place, never borrowed.
//~ ERROR W-Type @8
struct Node: forget copy { key: Int, hits: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 1, hits: 0 });
    let r = &(*[pn] g).hits;
    let x = *r;
    destroy p;
    x
}
