// corpus.md §5.D.1 R-home-closure-param-region ❌ W-Type: a closure's parameters bind no region of its type; its written `a` is the binder in scope where the closure is written
// The closure's type is resolved where it is written (core.md R-Home clause 12): `Ref[a]` names the outer owner `a`, and the body's `alloc_ref(*a, n)` is in the parameter's region. Before decision 695 the type was checked against the outer `a` but resolved against the parameter, and the result was R-Escape ("names the region its parameter borrows").
//~ ERROR W-Type @6
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let f = |a: &Arena, n: Int| -> Ref[a] Int { alloc_ref(*a, n) };
    let b = arena[al]();
    let r = f(&b, 3);
    *r
}
