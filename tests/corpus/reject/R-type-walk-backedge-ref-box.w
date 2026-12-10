// corpus.md §5.S.2 R-type-walk-backedge-ref-box ❌ W-Type: R-type-walk-backedge-ref-arg two declarations around the cycle, the `&mut` in the second, pointing at a box the callee replaces: `p`, made through `w` into the old box, is read after it is destroyed (hole 7283)
// `X` reaches `Y`'s `&mut` behind `w` only through `Y.back`'s `Ref` to `X`, where it is read-only (W-Type clause 15): W-Type rejects `wr`'s copy of it for `replace`, the one report. Until decision 8030 handing `w` on was a writer of the box `n` holds as well, ending `p`'s loan `&(*w).y.back` (R-Loan clause 15), so `*p` was R-Loan too. Unchecked, object-liveness: the old box is freed when `p` reads it.
//~ ERROR W-Type @8
//~ UNCHECKED violation object-liveness
struct X: forget { y: Y, v: Int }
struct Y: forget { back: Option<Ref[home] X>, m: &mut Box[heap] Int }
fn wr(h: &X, b: Box[heap] Int) -> Box[heap] Int {
    match &(*h).y.back { Some(q) => replace((*q).y.m, b), None => b }
}
fn main[a: Alloc, f: Free]() -> Int {
    let zero = 0;
    let n = new[a] (1);
    let k = new[a] (2);
    let ar = arena[a]();
    let x0 = alloc_ref(ar, X { y: Y { back: None<Ref[ar] X>, m: &mut n }, v: 0 });
    let x1 = X { y: Y { back: Some<Ref[ar] X>(x0), m: &mut k }, v: 0 };
    let w = &x1;
    let p = match &(*w).y.back { Some(q) => &**(*q).y.m, None => &zero };
    let o = wr(w, new[a] (5));
    destroy[f] o;
    let t = *p;
    destroy[f] n;
    destroy[f] k;
    t
}
