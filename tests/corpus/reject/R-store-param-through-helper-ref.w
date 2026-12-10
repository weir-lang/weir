// corpus.md §5.L.4 R-store-param-through-helper-ref ❌ R-Store

// As R-store-param-through-helper through `store(q, &z)` with `q: &mut &Int` (borrow-liveness monitor).
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn store(dst: &mut &Int, src: &Int) -> Unit { *dst = src; }
fn h5(q: &mut &Int) -> Int {
    let z = 2;
    store(q, &z);
    5
}
fn main() -> Int {
    let a = 1;
    let r = &a;
    let v = h5(&mut r);
    *r
}
