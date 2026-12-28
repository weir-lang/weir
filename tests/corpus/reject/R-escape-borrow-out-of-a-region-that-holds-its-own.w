// corpus.md §5.K R-escape-borrow-out-of-a-region-that-holds-its-own ❌ R-Escape: `(*w.r).q` was made a borrow of `*w.s`, which lies in the region that `w` owns, so `b` is one of it past `destroy w`
//~ ERROR R-Escape @15
//~ UNCHECKED violation region-liveness
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, s: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int {
    let z = 7;
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 2, q: &z });
    let s = alloc_ref(a, P { x: 5, q: &z });
    let w: WA[a] = WA { r: r, s: s, a: a };
    (*w.r).q = &(*w.s).x;
    let b = (*w.r).q;
    destroy w;
    *b
}
