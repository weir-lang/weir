// corpus.md §5.K.5 A-region-shadowed-owner ✅ R-Home

// The shadowing owner does not disturb the outer region. A shadowing owner does not disturb the outer region: `l` still reads `a`.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    { let a = arena[al](); let m = alloc_ref(a, P { x: 2 }); m.x; () };
    l.x
}
//| { let a = arena(); let m = alloc_ref(a, P { x: 2 }); m.x; () }; l.x
