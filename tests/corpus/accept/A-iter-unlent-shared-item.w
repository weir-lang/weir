// corpus.md §5.W.17 A-iter-unlent-shared-item ✅ R-HandOut clause 7: an unlent `next` hands out a borrow of what its receiver holds through a shared borrow, a field of the pair the cursor's `&Two` points to, read out of `*__self` (decision 6930)
// A value read through a clause parameter's referent holds what the referent holds, not the referent, so the item borrows `p` through the cursor's loan and never the cursor: two items live together, and one outlives `it` and its `with`. Pulls give `a` (3), then `b` (4); value 4.
//~ OUTCOME value 4
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) {
        let t = __self.t;
        let i = __self.i;
        __self.i = 1;
        if i == 0 { Some<&Int>(&(*t).a) } else { Some<&Int>(&(*t).b) }
    }
}
canon Iter<Refs, &Int> = Iter__Refs;
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = with h = canon Iter<Refs, &Int> {
        let it = Refs { t: &p, i: 0 };
        let x = h.next(&mut it);
        let y = h.next(&mut it);
        match x {
            Some(r) => match y { Some(s) => if *r < *s { y } else { x }, None => x },
            None => y,
        }
    };
    match q { Some(r) => *r, None => 0 }
}
