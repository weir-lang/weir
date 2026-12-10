// corpus.md §5.K.15 R-region-owner-rewritten-never-used ❌ R-Escape
// As R-region-owner-rewritten-never with `destroy w; destroy a` after the write instead of a halt (decision 693): no later halt checks the path, so it is rejected where `pr.abort()` ends it
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
    eat(a); a = pr.abort(); destroy w; destroy a; 1
}
