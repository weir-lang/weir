// corpus.md §5.D.1 R-identity-region-object-at-dyn-type ❌ W-Move, W-Type: a struct moved out of an arena's `Ref` and handed to `d(b: Box[heap] dyn fn() -> Int)`
// Decision 12877 (a mutant of the review's diff survived without it). Unchecked, the moved `P` is the arena's object itself, by value and not a box: `region-identity` meets a `dyn` type's region only on a boxed object, so it checks nothing here and the run ends (value 1).
//~ ERROR W-Move @11
//~ ERROR W-Type @12
//~ UNCHECKED outcome
struct P: forget { x: Int }
fn d(b: Box[heap] dyn fn() -> Int) -> Int { forget b; 1 }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = alloc_ref(t, P { x: 1 });
    let s = *r;
    let n = d(s);
    destroy t;
    n
}
