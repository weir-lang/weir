// corpus.md §5.K.168 A-canon-param-free-heap-hand ✅ R-Canon, R-DropRow: A-canon-param-free-heap's instance written by hand, `canon Consume<P<Box[heap] V>>`: a region-bound handler binds each region the declaration writes to the installation's, so the declaration's pool serves the heap the box is in, and the verdict is the generic declaration's (decision 5210, the hand-instantiation law of decision 5072; R-DropRow at the declaration from decision 2701)
// R-Canon clause 8: `DropIt`'s `fr` serves a region, so resolution binds the `heap` the declaration writes to the region the installation's `Free` serves, here the heap; clause 11 checks the declaration's pool serving it.
//~ OUTCOME value 1
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
canon Consume<P<Box[heap] V>> = DropIt<P<Box[heap] V>>;
fn main[al: Alloc, fr: Free]() -> Int {
    let p = P<Box[heap] V> { u: new[al] V { x: 5 } };
    with h = canon Consume<P<Box[heap] V>>[fr] { h.consume(p) };
    1
}
