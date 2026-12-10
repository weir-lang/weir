// corpus.md §5.D.1 R-identity-generic-array-arg ❌ W-Type: `f<T>(xs: Array[1] T)` instantiated `f<Box[heap] P>` and given an array of an arena box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `f`'s entry: `Array[1] T` names a region through its argument.
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn f<T: forget>(xs: Array[1] T) -> Int { forget xs; 1 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { let xs: Array[1] Box[a] P = [new[a.alloc] P { x: 1 }]; f<Box[heap] P>(xs) };
    destroy a;
    n
}
