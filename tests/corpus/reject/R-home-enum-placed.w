// corpus.md §5.T R-home-enum-placed ❌ R-Home
//~ ERROR R-Home @10
//~ UNCHECKED violation region-liveness
struct P: forget copy { x: Int }
enum Link: forget copy { To(Ref[home] P), Nil }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 4 });
    let k = alloc_ref(b, To(p));
    destroy a;
    match *k { To(r) => r.x, Nil => 0 }
}
