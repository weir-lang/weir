// corpus.md §5.K.7 R-region-ambient-struct-field ❌ W-Name

// `struct H { r: Ref[_] Int }`: a struct field cannot name the ambient region (region-liveness monitor). A struct field names only `home` or `heap`; `_` is a function signature's ambient region.
//~ ERROR W-Name @6
//~ UNCHECKED violation region-liveness
struct H: forget { r: Ref[_] Int }
fn mk(p: Ref[_] Int) -> H { H { r: p } }
fn main[al: Alloc]() -> Int {
    let h = { let a = arena[al](); let p = alloc_ref(a, 7); mk(p) };
    *h.r
}
