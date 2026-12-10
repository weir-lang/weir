// corpus.md §5.L.2 A-forget-nested-box ✅ R-Forget

// `forget w` leaks the box `w` owns too, so releasing the arena finds no live allocation.
//~ OUTCOME value 1
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
    forget w;
    1
}
//| let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } }; forget w;
