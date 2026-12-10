// corpus.md §5.K.47 A-gen-node-borrow-type-none ✅ R-Escape: storing a value of a borrow-carrying type that borrows nothing (`None<&Int>`) into a pool node's field stores no borrow
// (kills `src/check/expr.rs:1964:51: replace && with ||` in `Checker<'p>::check_assign`) Value 1.
//~ OUTCOME value 1
struct Node: forget copy { r: Option<&Int>, v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { r: None<&Int>, v: 1 });
    (*[pn] g).r = None<&Int>;
    let v = (*[pn] g).v;
    destroy p;
    v
}
