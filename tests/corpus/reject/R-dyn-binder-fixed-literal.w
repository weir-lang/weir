// corpus.md §5.W.18 R-dyn-binder-fixed-literal ❌ W-Type: A-dyn-region-binder's neighbour, its literal taking `&Slice[heap] Int` where the field's type binds the slice's region: a box less general than its type is not one of it
// R-Dyn clause 6 (decision 9840): binders are compared up to their names, never instantiated by a literal, so the call through `c.f` with an arena's slice cannot reach a body that assumed `heap`.
//~ ERROR W-Type @7
struct Cell: destruct { f: Box[home] dyn for<r: region> fn(&Slice[r] Int) -> Int }
struct Pair: forget { v: Array[2] Int }
fn main[al: Alloc]() -> Int {
    let c = Cell { f: dyn[al] |xs: &Slice[heap] Int| -> Int {
        if xs.len > 0usize { unsafe { ptr_read(ptr_offset(slice_ptr(xs), 0usize)) } } else { 0 }
    } };
    let a: Array[2] Int = [4, 3];
    let x = { let g = &c.f; g(array_view(&a)) };
    let ar = arena[al]();
    let y = with ar {
        let b = new[ar.alloc] Pair { v: [5, 6] };
        let g = &c.f;
        let n = g(array_view(&b.v));
        forget b;
        n
    };
    destroy ar;
    destroy c;
    x +% y
}
