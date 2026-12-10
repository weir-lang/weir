// corpus.md §5.D.1 A-gen-node-in-place ✅ R-GenCheck: `(*[pn] g).f` reads and writes a field of a node that is not `copy` in place, under the generation check, through a box it holds too (value 42)
//~ OUTCOME value 42
struct B: forget { x: Int }
struct Node: destruct { key: Int, val: Box[heap] B, hits: Int }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 1, val: new[al] B { x: 40 }, hits: 0 });
    (*[pn] g).hits = 2;
    let h = (*[pn] g).hits;
    let k = (*[pn] g).key;
    (*(*[pn] g).val).x = 39;
    let v = (*(*[pn] g).val).x;
    destroy p;
    v +% h +% k
}
