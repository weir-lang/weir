// corpus.md §5.W.17 R-iter-unlent-shared-item-written ❌ R-Loan: an item read out of what the cursor's shared borrow points to holds that borrow's loan of `p`, which the write to `p.a` ends, so its use after the write is R-Loan (decision 6930)
// The perform hands back what `*it` holds (R-HandOut clause 7), the shared loan `&p`. Unchecked, `*r` reads `p` after the write it froze.
//~ ERROR R-Loan @21
//~ UNCHECKED violation frozen-referent
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) {
        let t = __self.t;
        Some<&Int>(&(*t).a)
    }
}
canon Iter<Refs, &Int> = Iter__Refs;
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    with h = canon Iter<Refs, &Int> {
        let it = Refs { t: &p, i: 0 };
        let x = h.next(&mut it);
        p.a = 9;
        match x { Some(r) => *r, None => 0 }
    }
}
