// corpus.md §5.D.1 R-rpoly-closure-binder-shadows-owner ❌ W-Type
// The closure's `for<r: region>` binder shadows `main`'s owner `r`, so the written `Ref[r]` in its parameter and body is the binder, a new region: storing `y` into `o: Option<Ref[r] P>` (the owner's) mismatches. Before decision 240 a written `r` inside the closure meant the outer owner (owners were looked up before region binders), the store checked, and `o` read `run`'s arena after `run` destroyed it.
//~ ERROR W-Type @16
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn run[al: Alloc](f: for<r: region> fn(Ref[r] P) -> Int) -> Int {
    let a1 = arena[al]();
    let x = alloc_ref(a1, P { x: 5 });
    let v = f(x);
    destroy a1;
    v
}
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let o = Some<Ref[r] P>(alloc_ref(r, P { x: 1 }));
    let v = run[al](for<r: region> |y: Ref[r] P| -> Int { o = Some<Ref[r] P>(y); 0 });
    match o { Some(p) => p.x +% v, None => v }
}
