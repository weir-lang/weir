// corpus.md §5.W.18 R-dyn-binder-fixed-literal ❌ W-Type: A-dyn-region-binder's neighbour, its literal taking `&Box[heap] Pair` where the field's type binds the box's region: a box less general than its type is not one of it
// R-Dyn clause 6 (decision 9840): binders are compared up to their names, never instantiated by a literal, so the call through `c.f` with an arena's box cannot reach a body that assumed `heap`.
//~ ERROR W-Type @7
struct Pair: forget { a: Int, b: Int }
struct Cell: destruct { f: Box[home] dyn for<r: region> fn(&Box[r] Pair) -> Int }
fn main[al: Alloc]() -> Int {
    let c = Cell { f: dyn[al] |p: &Box[heap] Pair| -> Int { p.a +% p.b } };
    let ar = arena[al]();
    let x = with ar {
        let b = new[ar.alloc] Pair { a: 4, b: 3 };
        let g = &c.f;
        let n = g(&b);
        forget b;
        n
    };
    destroy ar;
    destroy c;
    x
}
