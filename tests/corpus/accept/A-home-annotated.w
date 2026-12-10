// corpus.md §5.K.5 A-home-annotated ✅ R-Home

// A homed type is written `L[a]`. A homed struct type names its home: `L[a]`.
//~ OUTCOME value 4
struct P: forget { x: Int }
struct L: forget { to: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l: L[a] = L { to: alloc_ref(a, P { x: 4 }) };
    let m = l;
    m.to.x
}
//| let l: L[a] = L { to: alloc_ref(a, P { x: 4 }) }; let m = l; m.to.x
