// corpus.md §5.D.1 A-rpoly-closure-binder-shadows-owner ✅ W-Type
// A `for<r: region>` closure whose binder shadows the owner `r` allocates with its capability and annotates the box `Box[r] P`: both name the binder. Before decision 240 the annotation meant the owner and the case was rejected (`expected Box[r] P, found Box[r#2] P`).
//~ OUTCOME value 3
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let c = for<r: region>[a: Alloc[r]] |n: Int| -> Int {
        let b: Box[r] P = new[a] P { x: n };
        let v = b.x;
        forget b;
        v
    };
    let t = arena[al]();
    let v = with t { c[t.alloc](3) };
    destroy t;
    v
}
