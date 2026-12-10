// corpus.md §5.D.1 R-region-param-alloc-outside-activation ❌ R-Owner
// Passing `s.alloc` for `a: Alloc[r]` in `fn make<r: region>[a: Alloc[r]]()` outside `with s { … }` is rejected by R-Owner at the capability argument (ambient monitor).
//~ ERROR R-Owner @9
//~ UNCHECKED violation ambient
struct N: forget { x: Int }
fn make<r: region>[a: Alloc[r]]() -> Box[r] N { new[a] N { x: 1 } }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let b = make[s.alloc]();
    let v = b.x;
    destroy b;
    v
}
