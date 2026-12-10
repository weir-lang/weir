// corpus.md §5.K.7 R-owner-moved-name ❌ R-Owner

// `let b = a; alloc_ref(a, 5)`: the region is live in `b`, but `a` no longer owns it (object-liveness monitor).
//~ ERROR R-Owner @9
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = a;
    let p = alloc_ref(a, 5);
    *p
}
