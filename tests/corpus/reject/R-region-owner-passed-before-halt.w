// corpus.md §5.K.15 R-region-owner-passed-before-halt ❌ R-Escape
// As R-region-destroy-before-halt with `a` handed to `eat`, which destroys it (hole H18)
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    {
        let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        eat(a); pr.abort()
    };
    1
}
