// corpus.md §5.K.15 A-region-owner-rewritten-never-nothing-owed ✅ As R-region-owner-rewritten-never-used with `w` destroyed before `eat(a)`: nothing owed names region `a` where `a = pr.abort()` ends the path (decision 693)
//~ OUTCOME halt "abort"
//~ TRACE w
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
    destroy w; eat(a); a = pr.abort(); 1
}
