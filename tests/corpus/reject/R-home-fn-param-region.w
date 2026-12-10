// corpus.md §5.K.6 R-home-fn-param-region ❌ R-Home

// A closure parameter typed `L[a]` pairs the ambient region with `a`, but `l` fixes it to `b`; the closure stores `l` into `keep`, which outlives `b` (region-liveness monitor).
//~ ERROR R-Home @14
//~ UNCHECKED violation region-identity
struct L: forget { to: Ref[home] Int }
fn apply(l: L, f: fn(L) -> Int) -> Int { f(l) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let keep = L { to: alloc_ref(a, 0) };
    let r = {
        let b = arena[al]();
        let l = L { to: alloc_ref(b, 3) };
        apply(l, |m: L[a]| -> Int { keep = m; 0 })
    };
    *keep.to +% r
}
//| fn apply(l: L, f: fn(L) -> Int) -> Int { f(l) }
//| apply(l, |m: L[a]| -> Int { keep = m; 0 })
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
