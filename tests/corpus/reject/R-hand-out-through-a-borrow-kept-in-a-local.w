// corpus.md §5.K.208 R-hand-out-through-a-borrow-kept-in-a-local ❌ R-HandOut, R-Canon: `next` answers a borrow of what its receiver holds, read through a local that holds the receiver; the `canon` asked is of `&mut Int`, and only `&Int` is declared
// Found by breaking the self-hosted check: with a mutant of `Lending::reborrowed` (excl.weir) it told otherwise, and no other case showed it.
//~ ERROR R-HandOut @11
//~ ERROR R-Canon @16
//~ UNCHECKED ill-formed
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
    let x = with h = canon Iter<Refs, &mut Int> {
        let it = Refs { t: &p, i: 7 };
        h.next(&mut it)
    };
    match x { Some(r) => *r, None => 0 }
}
