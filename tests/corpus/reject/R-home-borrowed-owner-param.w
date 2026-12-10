// corpus.md §5.K.6 R-home-borrowed-owner-param ❌ R-Home

// `get(&b, l)` against `get(a: &Arena, l: L[a])` with `l` in `a`; an owner argument that
// is not an owner local (`eat(arena(), m)`) names a fresh region, which `m` is not in.
//~ ERROR R-Home @15
//~ ERROR R-Home @16
struct L: forget { to: Ref[home] Int }
fn get(a: &Arena, l: L[a]) -> Int { *l.to }
fn eat(a: Arena, l: L[a]) -> Int { destroy a; 0 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 1) };
    let m = L { to: alloc_ref(a, 2) };
    let x = get(&b, l);
    x +% eat(arena[al](), m)
}
//~ UNCHECKED violation region-identity
