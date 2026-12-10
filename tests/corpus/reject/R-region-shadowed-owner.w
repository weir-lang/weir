// corpus.md §5.K.5 R-region-shadowed-owner ❌ R-Home

// A shadowing `let a = arena()` is a new region; `l.to = other` stores into the wrong home (region-liveness monitor).
//~ ERROR R-Home @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct Link: forget { to: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let first = alloc_ref(a, P { x: 1 });
    let l = alloc_ref(a, Link { to: first });
    { let a = arena[al](); let other = alloc_ref(a, P { x: 2 }); l.to = other; () };
    l.to.x
}
//| { let a = arena(); let other = alloc_ref(a, P { x: 2 }); l.to = other; () }; l.to.x
