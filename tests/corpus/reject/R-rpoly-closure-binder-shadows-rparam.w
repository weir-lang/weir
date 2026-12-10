// corpus.md §5.D.1 R-rpoly-closure-binder-shadows-rparam ❌ W-Type
// Inside `fn g<r: region>`, a closure's `for<r: region>` binder is a new region: storing its argument into `w: Ref[r] P` (the parameter's region) is the one W-Type. Before decision 240 the closure's own type also failed to match `run`'s parameter (`for<r> fn(Ref[r#2] P)` against `for<r> fn(Ref[r] P)`): its binder list kept the spelling while its types used the identity.
//~ ERROR W-Type @15
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn run[al: Alloc](f: for<r: region> fn(Ref[r] P) -> Int) -> Int {
    let a1 = arena[al]();
    let x = alloc_ref(a1, P { x: 5 });
    let v = f(x);
    destroy a1;
    v
}
fn g<r: region>[al: Alloc](o: &mut Ref[r] P) -> Int {
    let w = *o;
    let v = run[al](for<r: region> |y: Ref[r] P| -> Int { w = y; 0 });
    *o = w;
    v
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let o = alloc_ref(s, P { x: 1 });
    let v = g[al](&mut o);
    o.x +% v
}
