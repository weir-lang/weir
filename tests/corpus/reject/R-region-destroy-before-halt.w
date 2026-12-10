// corpus.md §5.K.15 R-region-destroy-before-halt ❌ R-Escape
// `destroy a` releases region `a` while `w` owns a box in it; the path then halts, so no later use or block end checks `w` (hole H18)
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    {
        let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        destroy a; pr.abort()
    };
    1
}
