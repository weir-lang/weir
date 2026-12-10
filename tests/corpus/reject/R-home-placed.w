// corpus.md §5.K.3 R-home-placed ❌ R-Home

// a literal placed in `b` has home `b`, but its `Ref[home]` field points into `a` (monitor: region-liveness).
//~ ERROR R-Home @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct Link: forget { to: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    let k = alloc_ref(b, Link { to: l });
    destroy a;
    k.to.x
}
//| struct Link: forget { to: Ref[home] P }
//| let l = alloc_ref(a, P { x: 1 }); let k = alloc_ref(b, Link { to: l }); destroy a; k.to.x
