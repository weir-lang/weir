// corpus.md §5.D.1 A-gen-node-write-whole ✅ R-GenCheck: `*[pn] g = v` writes a whole pool node in place (decision 639), and the node keeps its storage; the assigned-over node needs no destruction
// Found by the mutation fuzzer (`write-insert > write-insert` on A-gen-node-borrow-type-none): the interpreter ended `ill-formed` on the write. Value 7.
//~ OUTCOME value 7
struct Node: forget copy { r: Option<&Int>, v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { r: None<&Int>, v: 1 });
    *[pn] g = Node { r: None<&Int>, v: 7 };
    let v = (*[pn] g).v;
    destroy p;
    v
}
