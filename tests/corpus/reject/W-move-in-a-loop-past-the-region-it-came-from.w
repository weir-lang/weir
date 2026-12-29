// corpus.md §5.K.208 W-move-in-a-loop-past-the-region-it-came-from ❌ W-Move, W-Exit: `w` was moved out of the block that ends its arena, and a loop moves it again at its second turn
// Found by breaking the self-hosted check: with a mutant of `judged` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR W-Move @13
//~ ERROR W-Exit @14
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let f = || -> Unit {
        let a = arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        for zz in 0..2 { alloc_ref(t, w); };
    loop { }; break; };
    f();
    pr.abort()
}
