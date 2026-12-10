// corpus.md §5.K.6 A-home-named-param ✅ R-Home

// Only `_` positions instantiate the ambient region: `sum(a: &Arena, l: L[a], m: L)` takes `l` in `a` and `m` in `b`.
//~ OUTCOME value 3
struct L: forget { to: Ref[home] Int }
fn sum(a: &Arena, l: L[a], m: L) -> Int { *l.to +% *m.to }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 1) };
    let m = L { to: alloc_ref(b, 2) };
    sum(&a, l, m)
}
