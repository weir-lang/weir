// corpus.md §5.O.3 A-forget-struct-box-destroy ✅ W-ExplicitDrop

// `destroy w` of the `forget` struct of R-forget-struct-box-dropped destroys its fields, freeing the box before `a` is released (value 1). `destroy w` of a `forget` struct with no glue destroys its fields: the box is freed before `a` is released.
//~ OUTCOME value 1
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
    destroy w;
    1
}
