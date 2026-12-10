// corpus.md §5.W.17 A-canon-decl-drops-alloc ✅ R-Canon: a canonical declaration's parameter bounded `drops {Alloc}`, as its handler's `drops {al}` is, is held by the `Free` the installation's `Alloc` gives that bound, so a handler whose clause destroys a `T` is declared and installed at `Box[_] P` (decision 10105)
// A declaration's `drops` atoms name effects (R-Canon clause 12): `Alloc` is held by a pool capability of that effect, or by the `Free` an `Alloc` supplied for a `drops` bound is read as (R-TypeBound clause 7). Was R-DropRow at the declaration: its atom was looked up as a capability of a unit, which a declaration has none of. A surface trait impl destroying elements under `impl<T: drops {Alloc}>` elaborates to this shape.
//~ OUTCOME value 1
effect Keep<Self_> { fallible op keep(x: Self_, y: Self_) -> Self_ row {Alloc}; }
struct Hold<T>: destruct { v: T }
struct P: forget { x: Int }
handler KeepFirst<T: drops {al}>[al: Alloc] for Keep<Hold<T>> {
    fallible keep(x: Hold<T>, y: Hold<T>) { destroy y; x }
}
canon<T: drops {Alloc}> Keep<Hold<T>> = KeepFirst<T>;
fn main[al: Alloc]() -> Int {
    let a = Hold<Box[_] P> { v: new[al] P { x: 1 } };
    let b = Hold<Box[_] P> { v: new[al] P { x: 2 } };
    let k = with h = canon Keep<Hold<Box[_] P>>[al] { h.keep(a, b) };
    let x = (*k.v).x;
    destroy k;
    x
}
