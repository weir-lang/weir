// corpus.md §5.K.184 R-store-write-back-param-stored ❌ R-Escape: the boundary of A-store-write-back-opaque-param, a callee whose signature stores its `T` into the `&mut` argument still records the store
// Decision 1840: `put<T>(c: &mut Cell<T>, x: T)` sees `x` only at its own `T`, so `x` holds nothing the call stores, but `c` reaches storage of `T` through an `&mut`, so it gains what `x` hands: `&x` of a local whose block ends before `*c.v` reads it (borrow-liveness monitor).
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct Cell<T: forget>: forget { v: T }
fn put<T: forget>(c: &mut Cell<T>, x: T) -> Unit { let old = replace(&mut c.v, x); forget old }
fn main() -> Int {
    let y = 1;
    let c = Cell<&Int> { v: &y };
    { let x = 5; put<&Int>(&mut c, &x) };
    *c.v
}
//| struct Cell<T> { v: T }
//| fn put<T>(c: &mut Cell<T>, x: T) { let old = replace(&mut c.v, x); }
//| fn main() -> Int {
//|     let y = 1;
//|     let c = Cell { v: &y };
//|     { let x = 5; put(&mut c, &x) };
//|     *c.v
//| }
