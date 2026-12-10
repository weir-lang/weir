// corpus.md §5.K.5 R-home-unplaced-free ❌ R-DropRow

// `H { b: new[alloc] … }` is `H[_]`, so destroying it frees in `_`, and `main` has no `free⟨_⟩`. `H`'s home is the ambient region `_`; destroying it frees `h.b` there, and `free⟨_⟩` is not in `drop_it`'s Δ. (An `Alloc` serving the region would supply it: `Alloc : Free`, decision 637.)
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
struct H: forget { b: Box[home] P }
fn main[alloc: Alloc]() -> Int { drop_it(H { b: new[alloc] P { x: 5 } }) }
fn drop_it(h: H[_]) -> Int {
    let n = h.b.x;
    destroy h;
    n
}
//| fn main[alloc: Alloc]() -> Int { let h = H { b: new[alloc] P { x: 5 } }; let n = h.b.x; destroy h; n }
