// corpus.md §5.O.3 A-region-released-loop-returns ✅ R-region-destroy-before-endless-loop's neighbour: `destroy b` before `destroy a`, then a `loop` no `break` leaves, left by a `return`
// Decision 3667. Nothing owed names `a` where the loop's path would die. Value 3.
//~ OUTCOME value 3
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    destroy b;
    destroy a;
    let i = 0;
    loop {
        if i == 3 { return i } else { () };
        i = i +% 1
    }
}
