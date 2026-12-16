// corpus.md §5.L.4 A-store-lock-pair-field-other-arena ✅ value 0: a local pair holds `Ref`s into an arena declared inside the block and one declared before it; the callback locked through `&(*w.a).m` stores a borrow of a block local
// Written `&p`, the payload lies where an assignment to `p` would land (`store_cell`): in the inner arena alone, which the borrowed local outlives; the other handle the pair holds is no place it lies (R-Store clause 3; decision 12634).
//~ OUTCOME value 0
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
