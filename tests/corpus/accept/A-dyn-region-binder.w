// corpus.md §5.W.18 A-dyn-region-binder ✅ a `dyn` type binds regions, `Box[home] dyn for<r: region> fn(&Slice[r] Int) -> Int`: each call instantiates `r`, so one box field reads a slice of a local array and one of an arena's storage
// R-Dyn clause 6 (decision 9840): the literal `dyn[al] for<r: region> |xs: &Slice[r] Int| …` is checked with `r` its own region, as a closure literal's binders are, and the box's type is equal to the field's up to its binders' names. Surface `Box<dyn Fn(&[Int]) -> Int>` elaborates to this type.
//~ EVERY value 9
struct Cell: destruct { f: Box[home] dyn for<r: region> fn(&Slice[r] Int) -> Int }
struct Pair: forget { v: Array[2] Int }
fn main[al: Alloc]() -> Int {
    let c = Cell { f: dyn[al] for<r: region> |xs: &Slice[r] Int| -> Int {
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
