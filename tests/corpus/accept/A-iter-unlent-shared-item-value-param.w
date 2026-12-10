// corpus.md §5.W.17 A-iter-unlent-shared-item-value-param ✅ R-HandOut clause 7: an unlent op with a value parameter beside its one borrow-carrying receiver, `nth(__self: &mut Self_, n: Int)`, hands out what the receiver's referent holds through a shared borrow, read out of `*__self`: a value parameter holding no `&mut` leaves the clause's reads precise (decision 6934, mutation triage of 6930)
// `n` is 1, so the item borrows `p.b` through the cursor's loan and outlives `it` and its `with`; value 4.
//~ OUTCOME value 4
effect Nth<Self_, T> { tail op nth(__self: &mut Self_, n: Int) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler Nth__Refs for Nth<Refs, &Int> {
    tail nth(__self: &mut Refs, n: Int) { let t = __self.t; if n == 0 { Some<&Int>(&(*t).a) } else { Some<&Int>(&(*t).b) } }
}
canon Nth<Refs, &Int> = Nth__Refs;
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let x = with h = canon Nth<Refs, &Int> {
        let it = Refs { t: &p, i: 0 };
        h.nth(&mut it, 1)
    };
    match x { Some(r) => *r, None => 0 }
}
