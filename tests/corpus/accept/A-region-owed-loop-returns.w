// corpus.md §5.O.3 A-region-owed-loop-returns ✅ R-region-destroy-before-endless-loop's neighbour: `b: Box[a] P` is still owed where the iteration loops back, but `a` is live there, and the `loop` is left by a `return` that destroys both
// Decision 3667. The dying-path check at a `loop` no `break` leaves finds no region released on the back edge. Value 3.
//~ OUTCOME value 3
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let i = 0;
    loop {
        if i == 3 { destroy b; destroy a; return i } else { () };
        i = i +% 1
    }
}
