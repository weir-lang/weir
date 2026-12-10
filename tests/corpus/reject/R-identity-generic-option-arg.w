// corpus.md §5.D.1 R-identity-generic-option-arg ❌ W-Type: `f<T>(o: Option<T>)` instantiated `f<Box[heap] P>` and given an `Option` of an arena box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `f`'s entry: `Option<T>` names a region through its argument, which is written in the caller as `Box[heap] P`.
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn f<T: forget>(o: Option<T>) -> Int { forget o; 1 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { let o = Some<Box[a] P>(new[a.alloc] P { x: 1 }); f<Box[heap] P>(o) };
    destroy a;
    n
}
