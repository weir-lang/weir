// corpus.md §5.D.1 R-rpoly-closure-binder-shadows-owner-nested ❌ W-Type
// A closure nested in a `for<r: region>` closure sees the binder, not the owner `r` it shadows: the binder is captured like any binding. Before decision 240 the inner store checked and `o` read `run`'s destroyed arena.
//~ ERROR W-Type @17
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
    let v = run[al](for<r: region> |y: Ref[r] P| -> Int {
        let g = || -> Int { o = Some<Ref[r] P>(y); 0 };
        g()
    });
    match o { Some(p) => p.x +% v, None => v }
}
