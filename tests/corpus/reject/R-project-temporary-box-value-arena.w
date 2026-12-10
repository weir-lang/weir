// corpus.md §5.K.203 R-project-temporary-box-value-arena ❌ W-ExplicitDrop clause 4: a field projected out of an arena box `new[c] (e)` makes of a call's result drops the box without `destroy`, so the arena is released with the box live (decisions 6630, 6631)
// `new[ar.alloc] (mk())` boxes a struct value that is no box itself: the box is the interpreter's cell, and the struct inside it unboxed. The projection drops the cell, which the explicit-drop monitor reports there; it reads the cell as a box whether or not the struct inside is one, or the unchecked run goes on to release the arena with the box live (region-liveness), which is what decision 6631's mutant (`cell && boxed`) did.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct G: forget { x: Int }
fn mk() -> G { G { x: 7 } }
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    let y = with ar { (new[ar.alloc] (mk())).x };
    destroy ar;
    y
}
