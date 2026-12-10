// corpus.md §5.O.3 R-forget-struct-box-assign ❌ W-ExplicitDrop

// As R-forget-struct-box-dropped, with `w = …` assigned over a `w` that still owns its box. Region-liveness monitor. Assigning over a `forget` struct that owns a box drops the old box implicitly.
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
    w = with a { W { b: new[a.alloc] P { x: 2 } } };
    forget w;
    1
}
