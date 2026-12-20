// corpus.md §5.L.4 R-store-lock-precision-pair-field-other-arena ❌ R-Escape: a local pair holds `Ref`s into an arena declared inside the block and one declared before it; the callback locked through `&(*w.a).m` stores a borrow of a block local, which the other handle's mutex is taken to hold too
// A precision cost (decision 15318): the store lands in every holder `&(*w.a).m` reaches (R-Store clause 14), and the pair's origins carry both handles' holders, saying no field; the mutex past `w.b` is not the one locked, and no monitor fires (value 0 unchecked).
//~ ERROR R-Escape @14
struct H: forget { m: Mutex[Option<&Int>] }
struct Two<A, B>: forget copy { a: A, b: B }
fn main[al: Alloc, lk: Lock]() -> Int {
    let t2 = arena[al]();
    let q = alloc_ref(t2, H { m: mutex<Option<&Int>>(None<&Int>()) });
    {
        let x = 5;
        let t = arena[al]();
        let o = alloc_ref(t, H { m: mutex<Option<&Int>>(None<&Int>()) });
        let w = Two<Ref[t] H, Ref[t2] H> { a: o, b: q };
        lk.with_lock(&(*w.a).m, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(&x); });
    };
    lk.with_lock(&(*q).m, |p: &mut Option<&Int>| -> Int {
        match *p {
            Some(r) => *r,
            None => 0,
        }
    })
}
