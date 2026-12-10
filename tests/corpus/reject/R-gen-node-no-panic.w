// corpus.md §5.D.1 R-gen-node-no-panic ❌ R-GenCheck
// A node field written through a freed handle with no `Panic` capability: `*g` may find its node freed, so it names one (`UNCHECKED violation generation` at the store).
//~ ERROR R-GenCheck @10
//~ UNCHECKED violation generation
struct Node: forget copy { key: Int, hits: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 1, hits: 0 });
    let _ = gen_free[pn](p, g);
    (*g).hits = 3;
    destroy p;
    0
}
