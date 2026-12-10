// corpus.md §5.K.47 R-gen-node-borrow-store ❌ R-Store: a borrow stored into a pool node's field, of a region a parameter names, leaves local storage
// (kills `src/check/expr.rs:1964:31: delete !` in `Checker<'p>::check_assign`) Static only.
//~ ERROR R-Store @6
struct Node: forget copy { r: &Int }
fn set<r: region>[pn: Panic](g: Gen[r] Node, x: &Int) -> Unit {
    (*[pn] g).r = x;
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let y = 1;
    let p = pool[al]();
    let g = gen_new(p, Node { r: &y });
    let z = 2;
    set[pn](g, &z);
    destroy p;
    1
}
