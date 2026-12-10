// corpus.md §5.W.17 R-iter-unlent-state-item ❌ R-HandOut: a stateful handler of a trait effect whose unlent `next` hands out a borrow of its state, which ends with its `with`; only what a referent holds through shared borrows may be handed out (decision 6930)
// The perform site takes the unlent result to borrow neither the state nor the frame, so `q` leaves the `with`. Unchecked, `*r` reads the ended state.
//~ ERROR R-HandOut @13
//~ UNCHECKED violation object-liveness
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let t = __self.t; Some<&Int>(&(*t).a) }
}
canon Iter<Refs, &Int> = Iter__Refs;
handler IterS(n: Int) for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { Some<&Int>(&self.n) }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = with h = IterS(5) {
        let it = Refs { t: &p, i: 0 };
        h.next(&mut it)
    };
    match q { Some(r) => *r, None => 0 }
}
