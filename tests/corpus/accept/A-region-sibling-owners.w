// corpus.md §5.O.3 A-region-sibling-owners ✅ R-Escape

// Two sibling blocks each bind `let a = arena()` and use it inside; the first stores into a tracked owner it releases before its block ends (value 3, trace `w`).
//~ OUTCOME value 3
//~ TRACE w
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[al: Alloc]() -> Int {
    let x = {
        let a = arena[al]();
        let t = tracked_arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
        destroy t;
        1
    };
    let y = {
        let a = arena[al]();
        let r = alloc_ref(a, P { x: 2 });
        r.x
    };
    x +% y
}
