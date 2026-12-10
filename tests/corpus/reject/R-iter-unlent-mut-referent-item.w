// corpus.md §5.W.17 R-iter-unlent-mut-referent-item ❌ R-HandOut, R-Loan: an unlent `next` hands out a shared borrow of what its receiver holds through an `&mut`, decision 4412's lending case: a later pull writes through that `&mut` while the item lives (decision 6930)
// `holds_shared_only` fails: `MRefs` holds `t: &mut Two`, so the item read out of `*t` is the frame, refused at the clause; here the second pull also ends the item's loan at the perform. Unchecked, `*r` reads `p.a` after the second pull wrote it.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @23
//~ UNCHECKED violation frozen-referent
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct MRefs: forget { t: &mut Two, i: Int }
handler Iter__MRefs for Iter<MRefs, &Int> {
    tail next(__self: &mut MRefs) {
        let t = __self.t;
        (*t).a = 9;
        Some<&Int>(&(*t).a)
    }
}
canon Iter<MRefs, &Int> = Iter__MRefs;
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    with h = canon Iter<MRefs, &Int> {
        let it = MRefs { t: &mut p, i: 0 };
        let x = h.next(&mut it);
        let y = h.next(&mut it);
        match x { Some(r) => *r, None => 0 }
    }
}
