// corpus.md §5.L.4 R-rc-store-through-borrow ❌ R-Store, R-Spawn: a callee stores a borrow parameter into an `Rc` cell it is handed behind `&`
// `c.b = x` lands in the cell, which every clone reaches: a borrow stored outside local storage (decision 658).
//~ ERROR R-Store @7
//~ ERROR R-Spawn @10
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { b: &Int }
fn put(c: &Rc[_] S, x: &Int) -> Unit { c.b = x }
fn main[al: Alloc]() -> Int {
    let a = 1; let c = rc[al](S { b: &a });
    { let y = 2; put(&c, &y) };
    let v = *c.b;
    destroy c;
    v
}
