// corpus.md §5.K.15 A-region-owner-rewritten-never-branch ✅ The `if` branch destroys `w`, releases region `a` and ends at `a = pr.abort()`, so only the other branch reaches the join, owning `w` and `a` (decision 693; W-ExplicitDrop and W-Move before it). Value 1.
//~ OUTCOME value 1
//~ TRACE w
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
    if false { destroy w; eat(a); a = pr.abort(); } else { () };
    destroy w; destroy a; 1
}
