// corpus.md §5.D.1 R-identity-closure-binder-shadows ❌ W-Type: a closure's own `for<r: region>` shadows its writer's `r`, and its `let x: Box[r] P` is a heap box
// Decision 12877 (a mutant of the review's diff survived without it). The closure's `r` is its own binder, fixed by nothing it is given, so `region-identity` checks nothing at the `let` (value 2); read as the writer's `r`, the arena `g`'s `b` fixed, it would fire there.
//~ ERROR W-Type @7
//~ UNCHECKED outcome
struct P: forget { x: Int }
fn g<r: region>[al: Alloc](b: Box[r] P) -> Int {
    let f = for<r: region> || -> Int { let x: Box[r] P = new[al] P { x: 2 }; let n = x.x; forget x; n };
    let n = f();
    forget b;
    n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { g[al](new[a.alloc] P { x: 1 }) };
    destroy a;
    n
}
