// corpus.md §5.D.1 R-gen-node-move ❌ W-Move
// Moving a box out of a node in place would leave the node holding a moved box: a node's non-`copy` contents leave it only with `gen_free` or `gen_set`.
//~ ERROR W-Move @9
struct B: forget { x: Int }
struct Node: destruct { key: Int, val: Box[heap] B }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 1, val: new[al] B { x: 2 } });
    let b = (*[pn] g).val;
    destroy b;
    destroy p;
    0
}
