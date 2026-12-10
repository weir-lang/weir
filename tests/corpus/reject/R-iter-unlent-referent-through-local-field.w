// corpus.md §5.W.17 R-iter-unlent-referent-through-local-field ❌ R-HandOut clause 7: an unlent `next` stores `&*__self` in a local struct, reads it back out of the struct's field and hands out `&(*c).i`, a borrow of the cursor itself; a read out of a local's field is no read through the parameter's referent, so it keeps the referent (decision 6934, mutation triage of 6930)
// Only a read through the root's borrow holds what the referent holds (`read_origins`); `w.b` copies the borrow `&*__self` whole. Accepted, the item would outlive the cursor `it` and its `with`. Unchecked, `*r` reads `it` after its scope (borrow-liveness).
//~ ERROR R-HandOut @10
//~ UNCHECKED violation borrow-liveness
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
struct W: forget { b: &Refs }
handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let w = W { b: &*__self }; let c = w.b; Some<&Int>(&(*c).i) }
}
canon Iter<Refs, &Int> = Iter__Refs;
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let x = with h = canon Iter<Refs, &Int> {
        let it = Refs { t: &p, i: 7 };
        h.next(&mut it)
    };
    match x { Some(r) => *r, None => 0 }
}
