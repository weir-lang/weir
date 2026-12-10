// corpus.md §5.D.1 A-rpoly-closure-binder-shadows-rparam ✅ W-Type
// A `for<r: region>` closure inside `fn g<r: region>` matches `run`'s parameter `for<r: region> fn(Ref[r] P) -> Int`: the closure's type binds the identity its types use. Before decision 240 it was rejected (`found for<r: region> fn(Ref[r#2] P) -> Int`).
//~ OUTCOME value 6
struct P: forget { x: Int }
fn run[al: Alloc](f: for<r: region> fn(Ref[r] P) -> Int) -> Int {
    let a1 = arena[al]();
    let x = alloc_ref(a1, P { x: 5 });
    let v = f(x);
    destroy a1;
    v
}
fn g<r: region>[al: Alloc](o: Ref[r] P) -> Int {
    run[al](for<r: region> |y: Ref[r] P| -> Int { y.x }) +% o.x
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let o = alloc_ref(s, P { x: 1 });
    g[al](o)
}
