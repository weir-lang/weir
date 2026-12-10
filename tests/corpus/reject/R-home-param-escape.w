// corpus.md §5.K.6 R-home-param-escape ❌ R-Escape

// `id(l: L) -> L` returns its argument's home, here `a`, so the result cannot outlive `a` (region-liveness monitor). `id` returns its argument's home region, which is `a`; `l` outlives `a`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct L: forget { to: Ref[home] Int }
fn id(l: L) -> L { l }
fn main[al: Alloc]() -> Int {
    let l = { let a = arena[al](); let x = alloc_ref(a, 5); id(L { to: x }) };
    *l.to
}
//| let l = { let a = arena(); let x = alloc_ref(a, 5); id(L { to: x }) };
