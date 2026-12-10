// corpus.md §5.L.13 R-loc-region-result-sig ❌ R-Escape

// A result type naming a region its parameter owns is reported at the return type. A result type naming a region its parameter owns is reported at the return type, which here sits on its own line.
//~ ERROR R-Escape @6
fn mk(a: Arena)
    -> Ref[a] Int
{
    alloc_ref(a, 7)
}
fn main[al: Alloc]() -> Int {
    let r = mk(arena[al]());
    *r
}
