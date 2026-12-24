// corpus.md §5.K.184 R-store-referent-type-generic ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, a generic slot instantiated at the borrow
// `G<&Bool>` holds a borrow only as the call instantiates it.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct G<T: forget>: forget { v: T, n: Int }
fn put<T: forget>(g: &mut G<T>, v: T) -> Unit { let old = replace(&mut (*g).v, v); forget old }
fn go(g: &mut G<&Bool>) -> Unit {
    let b = false;
    put<&Bool>(g, &b);
}
fn main() -> Int {
    let z = true;
    let g = G<&Bool> { v: &z, n: 0 };
    go(&mut g);
    if *g.v { 1 } else { 0 }
}
