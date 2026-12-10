// corpus.md §5.K.6 R-home-owner-param-region ❌ R-Home

// `put` receives the owner `b`, but `l` lives in `a`; the cell `put` stores into `l.to` dangles once `b` (moved back out as `c`) is destroyed (region-liveness monitor). `put`
// stores into `l`'s home a cell of the arena it is given, which `l: L[a]` says is the same region; `b` is not `l`'s region `a`, so `l.to` would dangle once `c` (`b`) is destroyed.
//~ ERROR R-Home @13
//~ UNCHECKED violation region-liveness
struct L: forget { to: Ref[home] Int }
fn put(a: Arena, l: &mut L[a]) -> Arena { l.to = alloc_ref(a, 5); a }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 1) };
    let c = put(b, &mut l);
    destroy c;
    *l.to
}
//| fn put(a: Arena, l: &mut L[a]) -> Arena { l.to = alloc_ref(a, 5); a }
//| let c = put(b, &mut l); destroy c; *l.to
