// corpus.md §5.K.168 R-canon-param-free-region-generic ❌ R-DropRow: R-canon-param-free-region installed through `f<T: canon(Consume)>[fr: Free]`: the call resolves `Consume<P<Box[heap] V>>` in `f`'s `_`, the arena `fr` serves
// Decision 5210 (R-Canon clause 11): `f`'s installation supplies capabilities serving its `_` (decision 4565), here `a`, so the pool `U`'s instance meets is the row's `Free` serving `a`. Unchecked, the ambient monitor, as R-canon-param-free-region.
//~ ERROR R-DropRow @17
//~ UNCHECKED violation ambient
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
fn f<T: canon(Consume)>[fr: Free](t: T) -> Int {
    with h = canon Consume<T>[fr] { h.consume(t) };
    1
}
fn main[al: Alloc]() -> Int {
    let p = P<Box[heap] V> { u: new[al] V { x: 5 } };
    let a = arena[al]();
    let n = with a { f<P<Box[heap] V>>[a.free](p) };
    destroy a;
    n
}
