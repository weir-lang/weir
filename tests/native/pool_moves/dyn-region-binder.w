// A `dyn` literal binding a region per call (`for<s: region>`), called on handles of two pools:
// each call passes its argument's pool in the binder's position, which the literal's instance
// reads its handle through (decision 15356; lowering registered no pool there, "unknown pool
// region `s`").
struct N: forget copy { v: Int }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let k = gen_new(q, N { v: 20 });
    let b = dyn[al] for<s: region>[pk: Panic] |h: Gen[s] N| -> Int { gen_get[pk](h).v };
    let x = b[pn](g) +% b[pn](k);
    let more = gen_new(q, N { v: 300 });
    let y = b[pn](more) +% b[pn](k);
    destroy b; destroy p; destroy q; x +% y
}
