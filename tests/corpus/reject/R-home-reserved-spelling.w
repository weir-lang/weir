// corpus.md §5.K.6 R-home-reserved-spelling ❌ R-Home

// An owner spelled `_` is a fresh region, not the caller's ambient one; storing into `m: L[a]` from it breaks R-Home (region-liveness monitor). An owner spelled `_` is a fresh region, not the caller's ambient one; `m`'s home stays `a`.
//~ ERROR R-Home @9
//~ UNCHECKED violation region-liveness
struct L: forget { to: Ref[home] Int }
fn f[al: Alloc](l: &mut L) -> Unit {
    let _ = arena[al]();
    l.to = alloc_ref(_, 5);
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let m: L[a] = L { to: alloc_ref(a, 1) };
    with a { f[a.alloc](&mut m) };
    *m.to
}
//| fn f[al: Alloc](l: &mut L) -> Unit { let _ = arena(); l.to = alloc_ref(_, 5); }
