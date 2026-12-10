// corpus.md §5.W.17 R-iter-unlent-referent-through-call ❌ R-HandOut: an unlent `next` hands out `pick(__self)`, a call result that may borrow the receiver itself; only a value read out of the referent holds what it holds, so the call result reaches the referent (decision 6930)
// `first` relies on the declaration and destroys `j` with the item live. Unchecked, `*q` reads `j`'s storage after its scope ended.
//~ ERROR R-HandOut @10
//~ UNCHECKED violation borrow-liveness
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: destruct { t: &Two, i: Int } drop { event("drop") }
fn pick(r: &mut Refs) -> &Int { &(*r).i }
handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { Some<&Int>(pick(__self)) }
}
canon Iter<Refs, &Int> = Iter__Refs;
fn first<I, T>[it: Iter<I, T> row {diverge}](i: I) -> Option<T> {
    let j = i;
    let r = it.next(&mut j);
    destroy j;
    r
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let r = with it = canon Iter<Refs, &Int> { first<Refs, &Int>[it](Refs { t: &p, i: 7 }) };
    match r { Some(q) => *q, None => 0 }
}
