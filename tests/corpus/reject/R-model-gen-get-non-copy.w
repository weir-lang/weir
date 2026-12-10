// corpus.md §5.K.197 R-model-gen-get-non-copy ❌ W-Move: `gen_get` copies a node out, and `Node` is not `copy`; unchecked, the object-liveness monitor fires at the read, in Kernel W (`genGetDo`) as in the interpreter
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
struct Node: forget { key: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 3 });
    let n = gen_get[pn](g);
    destroy p;
    n.key
}
