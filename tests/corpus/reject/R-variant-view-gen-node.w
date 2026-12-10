// corpus.md §5.W.17 R-variant-view-gen-node ❌ W-Type: a variant view of a `Gen` node borrows into the node, as `match &(*[pn] g)` does
// `match &(*[pn] g) { [v] => … }` is a by-borrow `match` of the node (W-FieldLoop clause 6), and nothing borrows into a `Gen` node, which `gen_free` may end under the borrow (R-GenCheck clause 6): the view now owes what `match &(*[pn] g) { A(_) => … }` owes (decision 11010). Static only: with no binder the view holds nothing, and with one R-ShapeStable already refused it (a node is reached through a non-unique path).
//~ ERROR W-Type @10
enum E: forget copy { A(Int), B(Int) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, B(7));
    let n = 0;
    comptime for v in variants<E>() {
        match &(*[pn] g) {
            [v] => n = n +% 1,
            _ => (),
        }
    };
    destroy p;
    n
}
