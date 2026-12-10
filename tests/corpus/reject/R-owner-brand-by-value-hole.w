// corpus.md §5.K.55 R-owner-brand-by-value-hole ❌ R-Escape: an owner moved into a generic by-value parameter fills no brand hole, so its handles do not follow the result
// `second<Pool>(a, pool[al]())` moves `a` into `x: T` at its top, which fills no hole (W-Type clause 17): `T = Pool`, so the result is a fresh pool and `g`'s region `a` has ended. Unchecked, `second` destroys `a` (region-liveness monitor). (kills `src/check/calls.rs:316:62: replace match guard own with true in filled`)
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
fn second<T: destruct>(x: T, y: T) -> T { destroy x; y }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let g = gen_new(a, Node { key: 3, hits: 0 });
    let b = second<Pool>(a, pool[al]());
    let r = (*[pn] g).key;
    destroy b;
    r
}
